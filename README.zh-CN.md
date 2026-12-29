# 峰顶的四个 7

[English](README.md) · [在线阅读](https://2752792453s-star.github.io/q-narayana-unimodality/#zh) · [28 页 PDF](docs/paper.pdf) · [单文件审读版](paper.zh.md) · [Lean 总定理](Narayana.lean#L39) · [离线阅读包](https://github.com/2752792453s-star/q-narayana-unimodality/releases/tag/v0.1.0)

为什么一列系数到了最高处，恰好有四个 7 连在一起？下图是 $(n,m,k)=(5,3,1)$ 时的全部系数。把参数换遍所有内部情形，这是唯一一个峰顶宽度超过两项的例子。

![次数从 0 到 11，系数依次为 1、2、3、5、7、7、7、7、5、3、2、1。](docs/four-sevens.svg)

本项目给出 Arthur Rodelet–Causse 和 Lenny Tevlin 所提[第 6.4 节猜想 1](https://arxiv.org/pdf/2505.09821#page=24) 的 Lean 4 证明，并确定了内部参数下所有最大系数的位置。原题固定 $n,m,k$，考察同一个多项式中随 **$q$ 的次数** 排列的系数。

> **贡献说明**　发布者提供 AI 订阅和计算机，发起探索、复核和公开请求，不主张数学贡献。OpenAI Codex（露米）完成选题、数学推导、形式化、程序和正文。项目尚未经正式同行评审，不主张首证优先权。[详细说明](PROVENANCE.md)

## 准确的命题

取非负整数 $n,m,k$，满足 $m\le n$ 且 $k\le n-m$。令 $a=k,\ b=n-m-k,\ D=m^2+2ab$。用 $F_s$ 记 $\prod_{r=1}^s(1+q+\cdots+q^{r-1})$，空积为 1。把原文[式 (87)](https://arxiv.org/pdf/2505.09821#page=18) 展开，得到

$$
P_m(a,b)=\frac{F_{2m}F_{a+b}F_n}{F_mF_aF_bF_{m+a}F_{m+b}}.
$$

分母非零。交叉相乘后的等式唯一确定一个整系数多项式。它的次数为 $D$，记系数为 $p_i$，则

$$
p_i=p_{D-i}>0\quad(0\le i\le D),\qquad
p_i\le p_{i+1}\quad(0\le i<\lfloor D/2\rfloor).
$$

若 $m,a,b>0$，后一式等号成立当且仅当 $(n,m,k,i)=(5,3,1,4)$。这时第 4、5、6、7 次系数都是 7，恰好构成整个峰顶。其余内部情形在 $D$ 为偶数时有唯一的中间最高项，在 $D$ 为奇数时有两个并列的中间最高项。边界只主张普通单峰性。

[总定理的类型](Narayana.lean#L39-L58) 展开了所有项目定义，便于逐项对照。论文中把这里的 $k$ 写成 $k_0$，把 $F_s$ 写成 $\prod_{j=1}^s(1-q^j)$。分子分母中的 $1-q$ 因子恰好抵消。

## 从哪里读起

| 想弄清的问题 | 正文与代码 |
| --- | --- |
| 原题的参数和结论是什么？ | [第 2 页](https://2752792453s-star.github.io/q-narayana-unimodality/paper.html#s2) · [原参数](Narayana/Statement.lean) |
| 怎样把无界的参数缩小？ | [代数约化与严格性](notes/代数约化与严格性.md) · [居中展开](Narayana/Existence.lean#L129) |
| 那四个 7 怎么算出来？ | [全部系数](Narayana/KernelCases.lean#L35) · [峰位分类](Narayana/Plateau.lean) |
| 怎样核对有限计算？ | [整数证书](notes/有限计算与低次项.md) · [107 个分片](Narayana/WordChecks.lean#L431) |
| 为什么大参数也成立？ | [中心与近翼](notes/中心与近翼.md) · [中翼与深翼](notes/中翼与深翼.md) · [合并证明](Narayana/Direct.lean) |
| 哪些命题真正进入了证明？ | [依赖追踪](evidence/Trace.log) · [公理审计](evidence/Audit.log) · [回放日志](evidence/ReplayProof.log) |

[交互论文](https://2752792453s-star.github.io/q-narayana-unimodality/paper.html) 每页都有“对照 Lean”，可从正文定位到具体声明。[Lean 导读](https://2752792453s-star.github.io/q-narayana-unimodality/guide.html) 按形式化证明顺序讲解。两份 HTML 下载后均可离线阅读。

## 在 palomar 分支复现

此分支使用 Lean 和 Mathlib 4.37.1。[英文预印本](https://hexagonmath.org/2612.08969v1) 的定理 1 对应 [Challenge.lean](Challenge.lean) 里的总定理。另一条声明给出例外的十二个系数。两条待核对声明只引入 Mathlib，故意留空的两处仅作比较目标。完整证明在 [Narayana.lean](Narayana.lean)，分工和来源见 [formalization.yaml](formalization.yaml)。

```sh
lake exe cache get
lake build Challenge
lake build Narayana
```

[构建说明](BUILD.md) 包含 Linux 上的比对步骤。107 个有限计算分片分成两条依赖链，限制大型计算的并发数。

## 原发布版的验证记录

下列记录属于 [v0.1.0](https://github.com/2752792453s-star/q-narayana-unimodality/tree/v0.1.0)，使用 Lean 和 Mathlib 4.24.0。

两次构建中，234 个模块的编译结果逐字节相同。追加回放沿用同一版 Lean 内核和已有的外部库缓存。8,033 条定理记录含 7 条完全相同的重复记录。审计只发现 `propext`、`Classical.choice`、`Quot.sound` 三条标准公理。

`Narayana.in_full` 的证明用到了全部 107 个有限计算分片，没有使用早期依赖 Qin 超 Catalan 单峰性结果的条件证明。正文有些地方用了更短的推导。形式化验证覆盖 Lean 实际陈述的命题和证明，仍欢迎独立核对题意、纸面论证和文献。

[引用信息](CITATION.bib) · [第三方材料](THIRD_PARTY/README.md)
