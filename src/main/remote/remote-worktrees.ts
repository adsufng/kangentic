/**
 * A task's git worktree on an SSH host (#913). The repository of a remote project is on the host, so the
 * worktree is made there, with the host's own git, by one short `sh` script the helper runs. Nothing about
 * it touches this computer's git: this computer holds an empty stand-in folder for the worktree at the same
 * path under the project's shell folder (`<shell>/.kangentic/worktrees/<n>`), which is what the task row
 * records. `isUnderLocalRoot` and `localPathToHost` then map it to the host's folder, so every place that
 * turns a task's folder into the agent's working directory works as it does for a local task, and a check
 * that the folder exists finds it.
 *
 * What it does on the host, in order: check the folder is the top of a plain repository with a commit,
 * fetch the base branch (best effort, never prompting), pick the start point the way a local task does
 * (`origin/<base>` when the fetch landed it, else the local branch, else the remote one), check which task
 * owns the path, and run `git worktree add` for a free path. A branch the task already has is attached and kept
 * when the worktree is removed, as a local Done move keeps it.
 *
 * Not done on a host: the sparse checkout that leaves `.claude/commands/` out, the node_modules link, the
 * files copied from the project root, and the Post-Worktree Script. The last is shell text for this
 * computer, so it never runs here (`WorktreeManager.runWorktreeInitScript`).
 *
 * Main only: it reports a removal it refuses through `remote-report.ts`, which reaches Sentry.
 */

import * as fs from 'node:fs/promises';
import { localPathToHost, type SshCliPlace } from '../agent/shared/cli-target';
import { computeAutoBranchName, slugify } from '../../shared/utils/slugify';
import { storedWorktreeChoice, taskUsesWorktree } from '../../shared/git/worktree-choice';
import { isSafeBranchName } from '../git/push-command';
import { taskWorktreeFolderFor, taskWorktreePathFor } from '../git/task-worktree-folder';
import type { RemoteWorktreeBackend, RemoteWorktreeResolver, RemoteWorktreeTask, WorktreeOwner } from '../git/remote-worktree';
import type { EnsureWorktreeResult } from '../git/worktree-manager';
import type { HostCommandRequest, HostCommandResult } from './protocol/messages';
import { remoteHostReporter } from './remote-report';
import { RefusalError } from '../../shared/error-reporting/refusal';

const CREATE_TIMEOUT_MS = 240_000;
const REMOVE_TIMEOUT_MS = 60_000;
const LINE_PREFIX = 'KG:';

/** Prints a reason as one `KG:error:` line and stops, for the two scripts that change a worktree. */
const FAIL_FUNCTION = `fail() { printf 'KG:error:%s\\n' "$(printf '%s' "$1" | tr '\\n\\r' '  ')"; exit 3; }`;

/**
 * Serialize the check and its use across installations on the Linux host. Lock the repository's git
 * directory itself so a killed helper leaves no lock file. A missing marker is only evidence of an
 * older checkout if git can read this repository's linked worktree and the task's branch matches.
 */
const OWNERSHIP = `
lock_repo() {
  [ -n "$task" ] || fail "The task that owns $worktree is unknown."
  admin=$(git rev-parse --absolute-git-dir 2>/dev/null) || fail "Git could not read $repo on this host."
  exec 9<"$admin"
  flock -w 45 9 || fail "Could not lock the worktrees of $repo on this host."
}
mark_task() {
  marker=$(git -C "$worktree" rev-parse --git-path kangentic-task) || fail "Git could not locate the task marker for $worktree."
  (set -C; printf '%s\\n' "$task" > "$marker") || fail "Could not mark $worktree for this task."
}
check_owner() {
  [ ! -L "$worktree" ] && [ -f "$worktree/.git" ] &&
    [ "$(git -C "$worktree" rev-parse --show-toplevel 2>/dev/null)" = "$(cd "$worktree" && pwd -P)" ] &&
    [ "$(git -C "$worktree" rev-parse --git-common-dir 2>/dev/null)" -ef "$admin" ] ||
    fail "$worktree is not a worktree git can read for $repo on this host."
  marker=$(git -C "$worktree" rev-parse --git-path kangentic-task) || fail "Git could not locate the task marker for $worktree."
  if [ -e "$marker" ] || [ -L "$marker" ]; then
    [ -f "$marker" ] && [ ! -L "$marker" ] && owner=$(cat "$marker") && [ -n "$owner" ] || fail "Could not read the task marker for $worktree."
    [ "$owner" = "$task" ]
  else
    current=$(git -C "$worktree" symbolic-ref -q HEAD 2>/dev/null)
    [ -n "$branch" ] && [ "$current" = "refs/heads/$branch" ] || fail "The unmarked worktree $worktree is not on this task's branch. It was left alone."
    mark_task
  fi
}
`;

/** Arguments are repo, worktree, branch, task id, folder policy, explicit base flag and base candidates. */
const CREATE_SCRIPT = `
${FAIL_FUNCTION}
${OWNERSHIP}
repo=$1; worktree=$2; branch=$3; task=$4; policy=$5; explicit=$6; shift 6
first=$1
cd "$repo" 2>/dev/null || fail "The folder $repo does not exist on this host."
[ "$(git rev-parse --is-inside-work-tree 2>/dev/null)" = true ] || { echo KG:skip:not-a-repo; exit 0; }
[ -z "$(git rev-parse --show-prefix 2>/dev/null)" ] || { echo KG:skip:not-a-repo; exit 0; }
[ "$(git rev-parse --git-dir 2>/dev/null)" = "$(git rev-parse --git-common-dir 2>/dev/null)" ] || { echo KG:skip:nested-worktree; exit 0; }
git rev-parse --verify --quiet HEAD >/dev/null 2>&1 || { echo KG:skip:no-commits; exit 0; }
fetched=0
if git remote get-url origin >/dev/null 2>&1; then
  GIT_TERMINAL_PROMPT=0 git fetch --quiet origin -- "$first" >/dev/null 2>&1 && fetched=1
fi
resolves() { git rev-parse --verify --quiet "$1^{commit}" >/dev/null 2>&1; }
start=; basename=
for candidate in "$@"; do
  if [ "$candidate" = "$first" ] && [ "$fetched" = 1 ] && resolves "refs/remotes/origin/$candidate"; then start="origin/$candidate"; basename=$candidate; break; fi
  if resolves "refs/heads/$candidate"; then start=$candidate; basename=$candidate; break; fi
  if resolves "refs/remotes/origin/$candidate"; then start="origin/$candidate"; basename=$candidate; break; fi
done
if [ -z "$start" ]; then
  [ "$explicit" = 1 ] && fail "The base branch $first does not exist in the repository on this host."
  start=HEAD; basename=$(git symbolic-ref --short -q HEAD 2>/dev/null)
fi
lock_repo
if [ -e "$worktree" ] || [ -L "$worktree" ]; then
  if check_owner; then
    echo KG:kept
    echo "KG:branch:$(git -C "$worktree" symbolic-ref --short -q HEAD 2>/dev/null)"
    exit 0
  fi
  [ "$policy" = first ] || fail "The worktree $worktree belongs to another task. It was left alone."
  preferred=$worktree; suffix=2
  while [ -e "$worktree" ] || [ -L "$worktree" ]; do
    worktree="$preferred-$suffix"; suffix=$((suffix + 1))
  done
fi
branch_exists=0
git rev-parse --verify --quiet "refs/heads/$branch" >/dev/null 2>&1 && branch_exists=1
mkdir -p "\${worktree%/*}" || fail "Could not make the folder for $worktree on this host."
git worktree prune >/dev/null 2>&1
if [ "$branch_exists" = 1 ]; then
  out=$(git worktree add "$worktree" "$branch" 2>&1) || fail "$out"
  cut=0
else
  out=$(git worktree add -b "$branch" "$worktree" "$start" 2>&1) || fail "$out"
  cut=1
fi
mark_task
echo "KG:folder:\${worktree##*/}"
echo KG:created
echo "KG:branch:$branch"
if [ "$cut" = 1 ]; then echo "KG:base:$basename"; echo "KG:sha:$(git rev-parse "$branch" 2>/dev/null)"; fi
`.trim();

/** Check ownership under the same lock as the read or removal. Only a confirmed mismatch is harmless. */
const EXISTING_SCRIPT = `
${FAIL_FUNCTION}
${OWNERSHIP}
repo=$1; worktree=$2; branch=$3; task=$4; action=$5
cd "$repo" 2>/dev/null || fail "The folder $repo does not exist on this host."
lock_repo
if [ ! -e "$worktree" ] && [ ! -L "$worktree" ]; then
  [ "$action" = remove ] || fail "The worktree $worktree is not on this host."
  echo KG:removed; exit 0
fi
if ! check_owner; then
  [ "$action" != head ] || fail "The worktree $worktree belongs to another task. It was left alone."
  echo KG:foreign; exit 0
fi
if [ "$action" = remove ]; then
  git worktree remove --force "$worktree" || fail "Could not remove $worktree."
  echo KG:removed; exit 0
fi
cd "$worktree" 2>/dev/null || fail "The worktree $worktree is not on this host."
echo "KG:branch:$(git symbolic-ref --short -q HEAD 2>/dev/null)"
if [ "$action" = head ]; then
  sha=$(git rev-parse --verify HEAD 2>/dev/null) || fail "Git could not read $worktree on this host."
  echo "KG:sha:$sha"; exit 0
fi
changes=$(git status --porcelain 2>/dev/null) || fail "Git could not read $worktree on this host."
if [ -z "$changes" ]; then count=0; else count=$(printf '%s\\n' "$changes" | wc -l | tr -d ' '); fi
echo "KG:uncommitted:$count"
`.trim();

export interface HostWorktreeDeps {
  /** The project's folder on the host. */
  hostRepoPath: string;
  /** The project's shell folder on this computer, where the stand-ins live. */
  shellFolder: string;
  runCommand(request: HostCommandRequest): Promise<HostCommandResult>;
  pathPresence(paths: string[]): Promise<Array<'present' | 'absent'>>;
  log?: (line: string) => void;
}

interface ScriptOutput {
  lines: string[];
  error: string | null;
}

function runScriptRequest(script: string, args: string[], cwd: string, timeoutMs: number): HostCommandRequest {
  return { file: 'sh', args: ['-c', script, 'kangentic-worktree', ...args], cwd, timeoutMs };
}

function readScriptOutput(result: HostCommandResult): ScriptOutput {
  if (result.error) return { lines: [], error: result.error };
  if (result.timedOut) return { lines: [], error: 'Git on the host took too long, so the worktree was not made.' };
  const lines = result.stdout.split('\n').map((line) => line.trim()).filter((line) => line.startsWith(LINE_PREFIX)).map((line) => line.slice(LINE_PREFIX.length));
  const failure = lines.find((line) => line.startsWith('error:'));
  if (failure) return { lines, error: failure.slice('error:'.length) };
  if (result.code !== 0) return { lines, error: result.stderr.trim() || `The host's shell exited with ${String(result.code)}.` };
  return { lines, error: null };
}

/** What a `key:value` line of a script's output holds, empty when there is no such line. */
function lineValue(lines: string[], key: string): string {
  return lines.find((line) => line.startsWith(`${key}:`))?.slice(key.length + 1).trim() ?? '';
}

/** A name that starts with a dash would reach the host's git as an option. Refused before anything runs. */
function assertSafeBranches(names: readonly string[]): void {
  for (const name of names) {
    if (!isSafeBranchName(name)) throw new RefusalError(`Could not make the worktree on the host: "${name}" is not a usable branch name.`);
  }
}

/**
 * The host path of a worktree stand-in, only when it is exactly one folder below the project's worktrees
 * folder on the host. The removal script deletes it, so nothing else may reach it.
 */
export function hostWorktreePathFor(localWorktreePath: string, shellFolder: string, hostRepoPath: string): string {
  const roots: SshCliPlace['roots'] = [{ local: shellFolder, host: hostRepoPath }];
  const hostPath = localPathToHost(localWorktreePath, roots);
  const prefix = `${hostRepoPath.replace(/\/+$/, '')}/.kangentic/worktrees/`;
  const rest = hostPath.startsWith(prefix) ? hostPath.slice(prefix.length) : '';
  if (rest === '' || rest.includes('/') || rest === '.' || rest === '..') {
    throw new Error(`Refusing to touch ${hostPath} on the host: it is not a worktree folder of this project.`);
  }
  return hostPath;
}

/** Base branch candidates in the order a task is cut from them. A base the task names is the only one. */
function baseCandidates(task: RemoteWorktreeTask, defaultBaseBranch: string): { candidates: string[]; explicit: boolean } {
  const named = task.base_branch?.trim();
  if (named) return { candidates: [named], explicit: true };
  const ordered = [defaultBaseBranch.trim() || 'main', 'main', 'master'];
  return { candidates: [...new Set(ordered)], explicit: false };
}

export class HostWorktrees implements RemoteWorktreeBackend {
  constructor(private readonly deps: HostWorktreeDeps) {}

  async ensureWorktree(
    task: RemoteWorktreeTask,
    gitConfig: { worktreesEnabled: boolean; defaultBaseBranch: string },
    options?: { onProgress?: (phase: string) => void; signal?: AbortSignal },
  ): Promise<EnsureWorktreeResult> {
    if (!taskUsesWorktree(gitConfig.worktreesEnabled, storedWorktreeChoice(task.use_worktree))) return { skipped: true, reason: 'disabled' };

    const preferredPath = task.worktree_path || taskWorktreePathFor(task, this.deps.shellFolder);
    const hostPath = hostWorktreePathFor(preferredPath, this.deps.shellFolder, this.deps.hostRepoPath);
    const first = !task.worktree_path && !task.worktree_folder;
    if (task.worktree_path) {
      const [git] = await this.deps.pathPresence([`${hostPath}/.git`]);
      if (git === 'present') {
        await this.readOwnedHead(preferredPath, task);
        return { skipped: true, reason: 'reused' };
      }
    }

    options?.onProgress?.('creating-worktree');
    options?.signal?.throwIfAborted();
    const branchName = task.branch_name ?? computeAutoBranchName(slugify(task.title) || 'task', task.id.slice(0, 8));
    const { candidates, explicit } = baseCandidates(task, gitConfig.defaultBaseBranch);
    assertSafeBranches([branchName, ...candidates]);
    const result = await this.deps.runCommand(runScriptRequest(
      CREATE_SCRIPT,
      [this.deps.hostRepoPath, hostPath, branchName, task.id, first ? 'first' : 'pinned', explicit ? '1' : '0', ...candidates],
      this.deps.hostRepoPath,
      CREATE_TIMEOUT_MS,
    ));
    const output = readScriptOutput(result);
    const preferred = taskWorktreeFolderFor(task);
    const worktreeFolder = lineValue(output.lines, 'folder') || preferred;
    if (worktreeFolder !== preferred && (!first || !/^\d+-\d+$/.test(worktreeFolder) || !worktreeFolder.startsWith(`${preferred}-`))) {
      throw new Error('The host returned an unexpected worktree folder.');
    }
    const localPath = worktreeFolder === preferred ? preferredPath : taskWorktreePathFor({ ...task, worktree_folder: worktreeFolder }, this.deps.shellFolder);
    if (options?.signal?.aborted) {
      // Only roll back a checkout this call created, at the path the host actually chose.
      if (output.lines.includes('created')) await this.removeWorktree(localPath, { owner: task });
      options.signal.throwIfAborted();
    }
    if (output.error) throw new RefusalError(`Could not make the worktree on the host: ${output.error}`);

    const skip = output.lines.find((line) => line.startsWith('skip:'));
    if (skip) {
      const reason = skip.slice('skip:'.length);
      if (reason === 'not-a-repo' || reason === 'nested-worktree' || reason === 'no-commits') return { skipped: true, reason };
      throw new Error(`The host's git answered with an unknown reason: ${reason}`);
    }
    if (!output.lines.includes('created') && !output.lines.includes('kept')) {
      throw new Error('The host did not say the worktree was made, so it was not recorded.');
    }

    // The stand-in follows the folder the host chose. recordWorktree pins it for future sessions.
    await fs.mkdir(localPath, { recursive: true });
    return {
      worktreePath: localPath,
      branchName: lineValue(output.lines, 'branch') || branchName,
      worktreeFolder,
      baseBranch: lineValue(output.lines, 'base') || null,
      forkPointSha: lineValue(output.lines, 'sha') || null,
    };
  }

  private async existing(hostPath: string, owner: WorktreeOwner, action: 'head' | 'pending' | 'remove'): Promise<ScriptOutput> {
    const args = [this.deps.hostRepoPath, hostPath, owner.branch_name ?? '', owner.id, action];
    const result = await this.deps.runCommand(runScriptRequest(EXISTING_SCRIPT, args, this.deps.hostRepoPath, REMOVE_TIMEOUT_MS));
    return readScriptOutput(result);
  }

  async readOwnedHead(worktreePath: string, owner: WorktreeOwner): Promise<{ branch: string | null; sha: string }> {
    const hostPath = hostWorktreePathFor(worktreePath, this.deps.shellFolder, this.deps.hostRepoPath);
    const output = await this.existing(hostPath, owner, 'head');
    if (output.error) throw new RefusalError(output.error);
    const sha = lineValue(output.lines, 'sha');
    if (!sha) throw new Error('The host did not confirm the worktree belongs to this task.');
    return { branch: lineValue(output.lines, 'branch') || null, sha };
  }

  async pendingChanges(worktreePath: string, owner: WorktreeOwner): Promise<{ uncommittedFileCount: number; currentBranch: string | null }> {
    const hostPath = hostWorktreePathFor(worktreePath, this.deps.shellFolder, this.deps.hostRepoPath);
    const output = await this.existing(hostPath, owner, 'pending');
    if (output.error) throw new RefusalError(output.error);
    if (output.lines.includes('foreign')) return { uncommittedFileCount: 0, currentBranch: null };
    const uncommitted = lineValue(output.lines, 'uncommitted');
    // A count that cannot be read is an error, never zero: zero says the tree is clean (and `Number('')` is 0).
    if (!/^\d+$/.test(uncommitted)) throw new Error('The host did not say how many files are changed.');
    return { uncommittedFileCount: Number(uncommitted), currentBranch: lineValue(output.lines, 'branch') || null };
  }

  async removeWorktree(worktreePath: string, options?: { owner?: WorktreeOwner }): Promise<boolean> {
    let hostPath: string;
    try {
      hostPath = hostWorktreePathFor(worktreePath, this.deps.shellFolder, this.deps.hostRepoPath);
    } catch (error) {
      // A removal was asked for a path that is no worktree folder of this project. Nothing is
      // removed, so the task's worktree stays on the host and only a log line says why.
      remoteHostReporter.report(error, { tags: { stage: 'worktree_path' } });
      this.deps.log?.(`[WORKTREE] ${error instanceof Error ? error.message : String(error)}`);
      return false;
    }
    if (!options?.owner?.id) return false;
    try {
      const output = await this.existing(hostPath, options.owner, 'remove');
      // A confirmed mismatch retires this installation's stand-in and path without retrying.
      if (output.error || !(output.lines.includes('removed') || output.lines.includes('foreign'))) {
        this.deps.log?.(`[WORKTREE] could not remove ${hostPath} on the host: ${output.error ?? 'the host did not confirm it'}`);
        return false;
      }
    } catch (error) {
      // report-ok: a host out of reach leaves the worktree where it is. The caller gets false, so
      // the task keeps its path to retry with.
      this.deps.log?.(`[WORKTREE] could not reach the host to remove ${hostPath}: ${error instanceof Error ? error.message : String(error)}`);
      return false;
    }
    // report-ok: the host's worktree is already removed. A stand-in folder that will not delete
    // stays on this computer, and a later worktree at the same path is made over it.
    await fs.rm(worktreePath, { recursive: true, force: true, maxRetries: 3, retryDelay: 200 }).catch(() => undefined);
    return true;
  }
}

export interface RemoteWorktreeResolverDeps {
  /** The host and folder a project's shell folder stands for, or null when the path is not a remote project's. */
  remoteOfProjectPath(projectPath: string): { hostId: string; path: string } | null;
  runCommand(hostId: string, request: HostCommandRequest): Promise<HostCommandResult>;
  pathPresence(hostId: string, paths: string[]): Promise<Array<'present' | 'absent'>>;
  log?: (line: string) => void;
}

export function createRemoteWorktreeResolver(deps: RemoteWorktreeResolverDeps): RemoteWorktreeResolver {
  return (projectPath) => {
    const remote = deps.remoteOfProjectPath(projectPath);
    if (!remote) return null;
    return new HostWorktrees({
      hostRepoPath: remote.path,
      shellFolder: projectPath,
      runCommand: (request) => deps.runCommand(remote.hostId, request),
      pathPresence: (paths) => deps.pathPresence(remote.hostId, paths),
      ...(deps.log ? { log: deps.log } : {}),
    });
  };
}
