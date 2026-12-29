# Checking the Palomar branch

The project pins Lean and Mathlib 4.37.1. From this branch with elan available, run

```sh
lake exe cache get
lake build Challenge
lake build Narayana
```

The Challenge contains two intentional placeholders. It has no local imports.
The solution is the root module `Narayana`. The two target declarations are
`Narayana.in_full` and `Narayana.exceptional_coefficients`. For a smaller trial,
`lake build Narayana.Statement Narayana.Plateau Narayana.Reflect` checks the
general reduction without evaluating the 107 rows. For the full proof, the
rows are compiled in two chains, from 1 to 94 and from 107 down to 95. The
private imports between rows enforce scheduling only. Each mathematical
certificate is proved by kernel computation and the proved joining lemmas.

For an independent comparison, use a **fresh checkout on Linux** with
bubblewrap, the pinned toolchain and external Mathlib cache. Start with no
pre-existing project build products. Run `lake comparator --config comparator.json`.
[Palomar's full preflight](.github/workflows/palomar.yml) also checks the
metadata and replays the export with independent kernels. The workflow requests
only read access and does not register a result.

本分支使用 Lean 4.37.1。上面的三条命令依次准备外部缓存、构建待比对命题和构建完整证明。
在 Linux 上从干净的检出目录运行 Comparator。正式登记由提交人另行确认。

## Historical release instructions

The remainder of this file, the Python release scripts, `SHA256SUMS`,
`checks/`, and the `evidence/` records refer to the
[original 4.24.0 snapshot](https://github.com/2752792453s-star/q-narayana-unimodality/tree/v0.1.0).
Use that tag for the original byte-level checks. The historical Lean scripts
on this branch have module headers to meet the registry source policy.

## Reproduce the 4.24.0 release

[中文步骤](#中文复核步骤) · [Statement](https://github.com/2752792453s-star/q-narayana-unimodality/blob/v0.1.0/Narayana.lean#L35) · [Recorded run](evidence/rebuild.log) · [Scope](PROVENANCE.md)

Run commands in the repository root. Use Python 3.10 or later, Git and the [Lean toolchain manager](https://lean-lang.org/install/). The Lean scripts and numerical checks need only the Python standard library. On Windows, `py -3` can replace `python`.

## 1. Inspect the release

```sh
python check_release.py
```

Expect `SNAPSHOT_OK`. This matches the files against `SHA256SUMS`, checks the input and object digests in the archived records, recounts the finite domain and compares the embedded Lean sources with the original files. The manifest excludes itself. It detects accidental changes, and provides no authentication of the publisher. This step performs no kernel check.

## 2. Compile and audit every proof

```sh
lake exe cache get
python verify.py --plan
python verify.py --jobs 2
```

- `lean-toolchain` selects Lean 4.24.0. [The lockfile](lake-manifest.json) pins Mathlib [v4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) and eight dependencies. The cache command retrieves external build artifacts and needs network access on a clean installation. A normal reproduction does not require `lake update`.
- `--plan` is optional. It checks the import graph and explicitly stops before proof checking. For this snapshot the entry point reaches 234 local modules, including all 107 rows.
- The last command makes a fresh directory under `.verify`, copies the inputs, excludes stale local objects, compiles each module and imports the resulting objects in a separate process. It audits local theorem entries, checks the designated root declarations and rejects project axioms. Look for a zero exit status, the two lines below and a new `success.json`. A plan-only run never produces that record.

```text
AUDIT_OK 234 8033 [propext, Classical.choice, Quot.sound]
SUCCESS: 234 modules, 8033 theorems. Record: ...
```

The count is the sum of theorem entries across modules, including private and generated declarations. It includes seven identical repeats. The [trace](evidence/Trace.log) instead starts at `Narayana.in_full` and counts distinct reachable names. The two counts answer different questions.

**Resources.** Allow hours on a typical personal machine. Each worker runs one Lean process with `-j 1`. The largest rows used roughly 3.7 GiB per process in the [recorded first run](evidence/first/rows.csv). Use `--jobs 1` if memory is tight. A single row may run for several minutes without finishing. Avoid launching all row modules at once.

## 3. Inspect or replay a successful build

Use the directory named in the final success line, in place of `.verify/run-EXAMPLE`. The first command checks the imported build again, checks the finite counts, and traces dependencies from `Narayana.in_full`. The second also submits local proof terms to the Lean kernel again.

```sh
python recheck.py .verify/run-EXAMPLE
python recheck.py .verify/run-EXAMPLE --replay
```

The scripts write logs under a new `extra-*` directory inside that run. Expect `CHECKS_OK` and, for the second command, `REPLAY_OK`. The full replay reports progress each minute. Large rows dominate the cost. The replay starts by importing the external libraries and then processes the local modules in dependency order. It verifies equality of repeated theorem declarations, skips only compiler-generated non-proof `_unsafe_rec` helpers, and checks the per-module totals.

The recorded replay took about 108 minutes on the original machine. It used the same Lean kernel as the initial build. Neither workflow independently reverified all of Mathlib. The release includes source and logs, with no compiled project objects. Build your own before running `recheck.py`.

## 4. Optional arithmetic cross-checks

```sh
python reproduction/audit_center.py
python reproduction/audit_wings.py
python reproduction/audit_integer.py
python reproduction/audit_integer.py --full --jobs 4
```

The first two scripts check rational bounds and table coverage given the analytic lemmas. The third checks the Gaussian rectangles, the low coefficients and the range counts. The last also recomputes the finite differences by truncated arithmetic. It should find the single equality at $(m,a,b,j)=(3,1,1,5)$, where $j$ denotes the upper degree of a step. These scripts are supplementary. The formal theorem does not read their output. See [recorded outputs](reproduction/logs/).

## Details of the original build

The archived verification ran on Windows with an existing external package cache and `--direct`. That option expects a matching `lean` on the path and preconfigured `LEAN_PATH` and `LEAN_SRC_PATH`. A normal Lake installation should use the commands above. If using `--direct`, use it consistently with both scripts.

The publication lockfile was added after the recorded builds, using the Mathlib archive commit and the dependency revisions in [environment.json](evidence/environment.json). The original [success record](evidence/success.json) hashes the inputs present at that time. A new build also hashes the lockfile. Never mix files from different build directories. Object hashes from another operating system or environment may differ. The relevant test is successful compilation and audit.

The [supplement](evidence/supplement/) preserves historical native calculations at an earlier cutoff for comparison. These are outside the formal proof. The [proof trace](checks/Trace.lean) also checks that the old conditional argument with the Qin hypothesis does not enter the final theorem.

---

## 中文复核步骤

从仓库根目录执行。需要 Git、Python 3.10 或更高版本和 [Lean 工具链](https://lean-lang.org/install/)。Windows 下可将 `python` 换成 `py -3`。

```sh
python check_release.py
lake exe cache get
python verify.py --plan
python verify.py --jobs 2
```

1. `SNAPSHOT_OK` 表示发布文件、历史记录、计数和网页内嵌源码相符。这一步不运行 Lean。
2. Lake 获取外部库缓存。项目固定 Lean 4.24.0、Mathlib v4.24.0 和八项间接依赖。首次运行一般需要联网。
3. `--plan` 只查导入关系，可省略。这里应看到 234 个项目模块和 107 个分片。
4. 最后一条从头编译并审计。成功时退出码为 0，并打印 `AUDIT_OK 234 8033 [propext, Classical.choice, Quot.sound]`、`SUCCESS` 和新生成的 `success.json` 路径。大分片单进程实测约需 3.7 GiB 内存，几分钟没结束一行是正常现象。内存有限时改用 `--jobs 1`。

如需复核已完成的构建，把下面的 `.verify/run-EXAMPLE` 换成最后一行给出的 `success.json` 所在目录。

```sh
python recheck.py .verify/run-EXAMPLE
python recheck.py .verify/run-EXAMPLE --replay
```

第一条复查公理、参数覆盖和依赖链。第二条还把本项目的证明项重新交给同一版 Lean 内核，原机约用 108 分钟，每分钟报告一次进度。以 `CHECKS_OK` 和回放的 `REPLAY_OK` 为准。仓库只提供历史记录和源文件，完整重编后才能运行这两个命令。

第 4 节的三个 Python 程序只用标准库。前两个核对解析估计所用的常数，第三个核对小矩形、低次项和计数。加 `--full` 后用另一种整数算法重算全部有限差分。原稿的旧计算、这些脚本和历史日志都没有作为主定理的前提。

[论文重排说明](manuscript/README.md) · [贡献与验证范围](PROVENANCE.md)
