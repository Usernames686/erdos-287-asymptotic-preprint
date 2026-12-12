# Erdős 287 · 有限前缀重建说明

2026 年 12 月 12 日 · 独立研究附件 · macOS arm64

[原定理](src/Anchor2008.lean)　[论文端点](src/PrefixEndpoint.lean)　[构建记录](BUILD.json)　[输入记录](inputs-verification.json)　[依赖版本](UPSTREAM.lock.json)

## 核验目标

设 $M_0=3001(7\cdot2681322425\cdot2^{3309}+1)$。对每个自然数 $M<M_0$，目标 `Erdos287.PrefixEndpoint.before_first` 给出 `SixRung.GapAt M`。其[定义](src/SixRung.lean)对长度至少为 2、首项大于 1、严格递增、末项为 $M$ 且倒数和为 1 的自然数列，断言最大相邻差至少是 3。单项数列在上述首项限制下不可能满足倒数和条件。

[端点重述](src/PrefixEndpoint.lean)用 `rfl` 核对 $M_0$ 与 `3001 * IntegralWindow2110.q` 的定义相等，然后应用 `Anchor2008.through_3001q`。最后一个纳入的整数是 $M_0-1$。本附件没有形式化主稿以 $M_0$ 起始的表 4 区间、解析上界或密度稿。它没有收入两篇此前的 Zenodo 归档。

## 重建

使用 Apple 芯片的 Mac、Python 3.12、支持 `--retry-all-errors` 的 curl、tar 和 zstd。若系统没有 zstd，可在所用 Python 环境安装 `zstandard`。需要连接 GitHub 与 Mathlib 的缓存服务。本次工作目录占用约 6 GB，宜额外预留解压空间。以下命令从本目录运行，保留 `build` 供后续检查。

```sh
python3.12 -B check_replay.py --check-receipts
build="$(mktemp -d)"
python3.12 -B inputs/verify_finite_coverage.py --workers 2 --report "$build/inputs.json"
diff -u inputs-verification.json "$build/inputs.json"
python3.12 -B src/rebuild_anchor_2008.py "$build" --workers 3
python3.12 -B check_replay.py --build-dir "$build" --output "$build/BUILD.json"
```

第一条仅核对本地输入、端点与包内两份定理日志的散列和公理记录，不运行 Lean。第二个 Python 命令用整数算术重算上游数据，包含 2,503 对不同的 Lucas 素性见证及 24 对试除见证。它覆盖上游记录中 $4$ 至约 $3.20939228\times10^{958}$ 的范围。只有最后两个命令会分别构建并检查完整的 Lean 结果。

- 主脚本下载匹配的 Lean 4.27.0、上游项目和 Mathlib，恢复所需的库缓存，在 `anchor-build` 中编译项目模块。内存紧张时可设 `--workers 1`。`--ladder-only` 只构建两组分段证明。
- 若中断，可将 `--resume` 加在原构建命令后。它会复用现有的 `.olean`，只适用于同一套源码、输入和工具链生成的可信目录。独立复核请从空目录开始。
- 本轮从空的项目构建目录起步，使用匹配的库缓存。排查中补齐了 `ecpp_s2110.json`，将并发数从 6 降至 3，分阶段生成并合并各项证明，最后用 `--resume` 重新编译两个目标。这里记录的是本轮重建过程，未另做一次从下载开始的全流程单命令测试。
- `check_replay.py --build-dir` 遍历目标的项目依赖，校对 52 个上游 Git 对象、生成源码散列、编译产物和两份定理日志。它是构建后的检查脚本。复查数学证明需要实际运行 Lean。

## 依赖与来源

上游为 [Reza Ramji 的项目](https://github.com/Zed-Rez/erdos-287-lean/tree/2b2ecb1022cc3bfe249d9733003d3488f2d3027f)。上游作者说明使用了 AI 辅助证明。数据摘录和改编保留[上游 Apache 2.0 许可](LICENSE-upstream)，文件标识见[清单](inputs/data/upstream_manifest.json)。本地新增的有限延伸和端点重述，以及本次采用的生成方式，均与上游原始版本分开记录。

| 组成 | 本次处理 |
|---|---|
| 工具链 | Lean 4.27.0，提交 `db93fe1608548721853390a10cd40580fe7d22ae`。Mathlib 提交 `a3a10db0e9d66acbebf76c5e6a135066525ac900`。其余版本及本轮下载散列见锁定文件。 |
| 上游起点 | 导入 `P287.Main2` 至 858988211239796718174213。取上游 12 份 Wide 数据的 339 行改由本地 `Rung.check` 逐行核验，免去重复编译长证明。保留上游源文件原貌。 |
| 第一组 | 339 行、表内 1,897 行、按端点重建的 216 行，共 2,452 行。307 个分块和一个合并文件，见[生成记录](receipts/public-retest.log)。 |
| 第二组 | 35 + 61 + 14 行，合计 110 行。14 个分块和一个合并文件，见[生成记录](receipts/early-retest.log)。两组的 `checkRows` 都使用 `decide +kernel`。 |
| 椭圆曲线素性证书 | 115 行，分 20 批由内核核验，见[ECPP 输出](receipts/ecpp.log)。其余局部延伸由 `src` 中的 Lean 文件给出。 |

[原定理日志](receipts/Anchor2008.log)和[端点日志](receipts/PrefixEndpoint.log)记录 `#print axioms` 的输出。两项主目标应只列出 `propext`、`Classical.choice`、`Quot.sound`。另核对生成的 308 份及 15 份源码的集合散列，算法见 `src/rebuild_anchor_2008.py` 中的 `verify_generated`。各 `.olean` 的散列仅作本机构建记录，跨目录、跨系统重建时以源码、目标定理与公理输出为准。

本轮共检查 407 个项目模块。模块日志中有 13,860 条 Lean 代码检查提示，其中上游 13,857 条，主要是自动生成的证明中未执行或无效果的策略。本地 `ExceptionalEndpoint` 有 3 条策略写法提示。两项目标均已编译通过，计数见 [BUILD.json](BUILD.json)。[最后一次合并的输出](receipts/finallean.log)只记录续跑阶段。

本次未分发编译器、Mathlib 缓存或编译产物。当前下载及重建脚本针对 Apple 芯片的 Mac 配置，其他平台尚未测试。
