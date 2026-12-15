# 加权超图匹配的 Lean 4 证明与复核指南

本指南对应 **The Füredi–Kahn–Seymour conjecture on weighted hypergraph matchings** 的预印本 v1。配套 PDF 文件为 `FKS-Preprint-v1-integrated.pdf`，其 SHA-256 为 `3d863f76f3c75f410b72b76a16ce06af2f638e05ec53e19ffc19411e9b8e80f5`。

## 本次机器验证

本次使用 Lean 4.19.0 和 Mathlib v4.19.0。核对先前重建的 40 个模块源码和编译产物的哈希后，复用了这些产物，并编译新增的 `SectionTen.lean`。内核重新检查了全部 41 个模块的 415 项声明，其中定理声明 343 项，含自动生成的辅助定理。审计覆盖 5 个主要结果、13 项中间结论和第 10 节的 11 项结果。重放时排除 21 个编译器生成的公理声明和 93 个不安全或部分定义的编译辅助项，没有排除任何定理声明。

## 先读结论

打开 [FKS.lean](FKS.lean)。最前面的两个定理以相同的命题陈述给出两条推导。读者只要认识有限集、求和与实数，就能核对这两份陈述。文件中的 `Checks` 是一个关于多项式的命题，`LemmaTwo.lean` 中的小写 `checks` 是它的证明。最终定理没有把该命题留作外部假设。

- `FKS.fks` 通过平方距离最小化得到精确边际。
- `FKS.radial_fks` 按第 3 至 4 节的支撑权重路线证明同一结论，并逐条加回单点边。
- `FKS.weighted_fks` 对每个可行分数匹配给出一个达到加权下界的整数匹配。
- `FKS.maximum_fks` 证明两边最优解都存在，并比较各自的最优值。
- `FKS.additive_gap` 证明第 10 节的加性界。两边使用相同权重，在每个权重至多为 1 时，分数最优值减去整数最优值至多为顶点数的 4/21。

### 如何逐项读主定理

`E` 和 `V` 分别是有限的边标签和顶点类型。`B e` 是边的顶点集，允许不同标签对应相同的非空顶点集。没有限制顶点数和最大边长，也没有要求所有边等大。类型上的 `DecidableEq` 用于判断元素相等，对有限标签可以选取。

1. `hk` 要求每条边非空。`hx` 要求分数值非负。`cap` 要求每个顶点所负担的分数值之和至多为 1。
2. `p` 的定义域是所有边子集。`0 ≤ p M` 和 `∑ M, p M = 1` 表示概率分布。
3. 每个概率为正的集合中，不同边的顶点集必须不相交。零概率的非匹配不影响分布。
4. 固定任意一条边，把所有包含它的集合的概率相加，结果恰好等于 `x e / (k - 1 + 1/k)`，其中 `k` 是该边大小。分母中的除法在实数中计算。
5. 加权版将边的权重乘以这个分母后取期望，分母恰好约掉。因此至少有一个匹配达到所需下界。Lean 的加权版还允许实数权重。第 10 节加性版只用到权重上界。

## 论文与形式证明对照

| 原稿 | 文件和主要结论 | 检查内容 |
|---|---|---|
| 第 1 节 | Statement、FKS、Optima | 概率总和、匹配支撑、逐边精确等式、两边最大值 |
| 式 (1) | LemmaOne 中的 `FKS.lemma_one` | 邻域 `W` 对整个超图求和。只在外层限制相交边族 |
| 式 (2) | Curve、Reduction、Paper 中的 `G_attains` | 证明上确界能在允许端点取到。负阈值先截到零 |
| 式 (3) | Bridge、Reduction、LemmaTwo | 覆盖所有正实数权重比。比值为 1 时单独用连续性 |
| 式 (4) | Dual、Radial 中的 `supporting` | 最小缩放系数、匹配分布和正概率匹配的最优性 |
| 式 (5) | Exchange、Layer、Threshold | 单边及双边交换、阈值分层、相交族的概率上界 |
| 式 (6) | Gain、Aggregate、Radial 中的 `equation_six` | 两个方向的求和、对角项、零权重情形及矛盾 |
| 第 4 节单点边 | Insert、Reinsert | 空闲顶点上的插入以及在有限集上逐条插入 |
| 式 (7)、(8) | Family、Star、Eight、Clique | 点容量、二元边的星形结构、高负荷点和无二元边情况 |
| 式 (9)、(10) | Moment 中的 `cauchy_vertex` 和 Scalar 中的 `point_bound` | 单点 Cauchy–Schwarz 不等式及其标量推论 |
| 式 (11) | Minimum 中的 `eleven` | 紧集上的最小化、质量转移和支撑中的最小边长 |
| 式 (12) | GapDef、Bridge、Cert0 至 Cert4、Piece0 至 Piece4 | 清分母等式、正因子、分区和 75 个多项式的非负性 |
| 第 10 节 | Additive 中的 `factor_bound`、`size_sum` | 逐项估计、顶点容量求和和加性误差界 |
| 第 10 节 Fano 构造 | SectionTen 中的 `minimal_triples`、`fano_copies`、`sharp_real`、`three_copies`、`floor_gap` | 极小非面、任意份数的两个最优值、实数界取等和取整界 |
| 第 10 节单纯复形 | SectionTen 中的 `level_exact`、`partition_exact`、`from_opt`、`complex_bound` | 倒数阈值、划分数及其与匹配最优值的关系 |
| 第 10 节等号条件 | SectionTen 中的 `sharp_complex`、`orders` | 21 个顶点的实例，以及归一化比值取等的阶数 |

上表省略扩展名 `.lean`。新增模块的命名空间为 `SectionTen`，其余证明使用 `FKS`。对正整数 n，存在归一化差距达到 4/21 的复形当且仅当 n 为 21 的倍数。取整上界在其他阶数也可能达到，例如 n = 7。

### 形式证明中的改写

两条路线共享相交族估计、两边长比较、局部交换，以及用于证明凸集分离的平方距离引理。它们适合交叉核对推导，不能当作两套独立的数学审稿。

- 第一条路线在所有匹配分布上最小化目标边际与实际边际之差的平方和。从单边删除得到差向量非负，利用加权交换证明差向量的每个坐标为零。单点边另用顶点容量处理。
- 第二条路线把支撑法向量归一化到任意匹配的权重和不超过 1。用 `realize_iff_dual` 得到最小缩放系数及其分布。对零权重单独分支，不会除以零。原稿依靠最小反例得到法向量各分量为正，这个推论也在 Paper 的 `normal_pos` 中单独核验。单点边通过对偶判据证明加回后仍存在实现目标边际的分布。
- 阈值证明在所有有限个断点之间取中点，用区间长度算出精确的加权和，等价地完成原稿所需的积分估计。没有用随机抽样。
- 第 10 节直接证明关键多项式的非负性。所用恒等式为 `4k(k²-k+1)-21(k-1)² = (k-3)(4k²-13k+7)`。边长 1、2 单独核对。
- 第 9 节 Python 程序的运行统计另见 [Arithmetic.log](Arithmetic.log)。Lean 自己在非负实参数上进行恒等式变换与符号证明，不读取 Python 输出。代码的逐行语义、统计数字、文献回顾及首发权不属于 Lean 所证明的定理。

## 如何运行

源码包没有附带运行环境和编译文件。另一台机器安装 elan、Git 和 PowerShell 7 后，在全新解压的文件夹运行以下命令。首次获取依赖需要网络。使用 Lean 4.19.0 与 Mathlib v4.19.0。

```powershell
lake update
lake exe cache get
lake env pwsh -NoProfile -File ./Verify.ps1 -Rebuild -Replay
```

也可使用标准 Lake 流程。计算机内存有限时优先采用上面的串行脚本。

```text
lake update
lake exe cache get
lake build FKS
lake env lean -s65536 Audit.lean
lake env lean -s65536 --run ReplayFKS.lean
```

使用新环境复核时应从空目录开始，保留依赖版本，并核对下列日志。多项式展开耗时最长，特别是 Cert3 和 Cert4。部分文件会给出战术书写风格或未使用变量的提示。

## 如何核对验证结果

- [Audit.log](Audit.log) 列出 29 项声明的公理依赖。`propext`、`Classical.choice`、`Quot.sound` 分别涉及命题外延、经典选择和商类型。检查时特别注意没有 `sorryAx`、新增的数学公理或原生求值信任项。
- [KernelReplay.log](KernelReplay.log) 来自 [ReplayFKS.lean](ReplayFKS.lean)。它只预载 Scalar 的外部依赖，依次读取本项目各模块的证明项，使用 Lean 自带的 `Environment.replay` 送回内核。它不把编译器生成的 `_spec_` 运行时声明当作公理加入环境。对同名定理需同时核对类型、层级参数和证明项是否一致，才会复用已核验的声明。辅助声明数包括自动生成的定理，不能解释为新的数学成果数量。复查仍使用同一个 Lean 内核。
- [Certificates.log](Certificates.log) 逐项记录 5 组各 15 个多项式证书的公理依赖。下标第一位是边长区域，第二位是比例区间，最后两位是两个端点编号。较低的比例区间排除反向端点编号为 1 的情况。
- [SHA256SUMS.txt](SHA256SUMS.txt) 可用于比对源码包中的文件。复核时应同时检查定理陈述是否与论文一致。对形式命题的核验不包含对英文稿每句话的背书，也不判断发表优先权。
