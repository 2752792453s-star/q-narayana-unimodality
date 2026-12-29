# Unimodality of the *q*-*m*-Narayana polynomials

[中文说明](README.zh-CN.md) · [Interactive article](https://2752792453s-star.github.io/q-narayana-unimodality/) · [PDF in Chinese](docs/paper.pdf) · [Lean theorem](Narayana.lean#L39) · [Reproduction](BUILD.md) · [Offline edition](https://github.com/2752792453s-star/q-narayana-unimodality/releases/tag/v0.1.0)

**Why are there four sevens at the summit?** For $(n,m,k)=(5,3,1)$ the coefficients reach their maximum at four consecutive degrees. Among all interior parameters, this is the only case with a peak wider than two terms.

![The exceptional polynomial has coefficients 1, 2, 3, 5, 7, 7, 7, 7, 5, 3, 2, 1. The four sevens occur at degrees 4 through 7.](docs/four-sevens.svg)

This repository gives a Lean 4 proof of [Conjecture 1 in Section 6.4](https://arxiv.org/pdf/2505.09821#page=24) of Arthur Rodelet–Causse and Lenny Tevlin, together with the exact peak positions for interior parameters. The conjecture concerns the coefficients **in $q$ for each fixed triple**.

> **Provenance.** OpenAI Codex (Lumi) generated the mathematical argument, formalization, programs and exposition. The publisher supplied the subscription and computer and claims no mathematical contribution. No peer review or priority claim is implied. [Full disclosure](PROVENANCE.md)

## The theorem

Let $n,m,k$ be nonnegative integers with $m\le n$ and $k\le n-m$. Set $a=k$, $b=n-m-k$ and $D=m^2+2ab$. Write $F_s=\prod_{r=1}^{s}(1+q+\cdots+q^{r-1})$, with $F_0=1$. The polynomial in [equation (87)](https://arxiv.org/pdf/2505.09821#page=18) is

$$
P_m(a,b)=\frac{F_{2m}F_{a+b}F_n}{F_mF_aF_bF_{m+a}F_{m+b}}.
$$

The denominator is nonzero. A unique polynomial in $\mathbb Z[q]$ satisfies the cross-multiplied identity. It has degree $D$ and its coefficients $p_i$ satisfy

$$
p_i=p_{D-i}>0\quad(0\le i\le D),\qquad
p_i\le p_{i+1}\quad(0\le i<\lfloor D/2\rfloor).
$$

When $m,a,b>0$, equality in the second relation occurs **exactly** at $(n,m,k,i)=(5,3,1,4)$. The maximum then occurs at degrees $4,5,6,7$ and has value $7$. In all other interior cases the maximum occurs exactly at the central degree or the two central degrees. Boundary parameters are covered by ordinary unimodality.

The [full Lean statement](Narayana.lean#L39-L58) expands all project definitions. Its variable `k` is the original parameter, written $k_0$ in the article. The article uses products of $1-q^j$ in place of $F_s$ above. The powers of $1-q$ cancel.

## Verify the Palomar branch

This branch ports the [original development](https://github.com/2752792453s-star/q-narayana-unimodality/tree/v0.1.0)
to Lean and Mathlib 4.37.1. The [English manuscript](https://hexagonmath.org/2612.08969v1)
states the result in Theorem 1. [Challenge.lean](Challenge.lean) gives both targets
using only Mathlib. [Narayana.lean](Narayana.lean) contains their proofs. The
[comparison](comparator.json) checks the general theorem and the complete
coefficient list for the exceptional parameters. The two deliberate holes in
the Challenge are absent from the proof and its imports. See the
[formalization record](formalization.yaml) for sources and the role of AI.

From this branch with the pinned toolchain, run

```sh
lake exe cache get
lake build Challenge
lake build Narayana
```

A complete build is expensive. The finite checks form two dependency chains
to limit concurrent large computations. See [BUILD.md](BUILD.md) for the
separate Linux comparison and a smaller build target.

| Question | Entry point |
| --- | --- |
| Does the formal statement correspond to the conjecture? | [Original parameters](Narayana/Statement.lean) · [Expanded theorem](Narayana.lean#L39) |
| What forces the strict increase? | [Centered expansion](Narayana/Existence.lean#L129) · [Induction](Narayana/Strict.lean#L49) |
| Where do the four sevens come from? | [Explicit coefficients](Narayana/KernelCases.lean#L35) · [Peak positions](Narayana/Plateau.lean) |
| How are the infinitely many cases covered? | [Large parameters and final reduction](Narayana/Direct.lean#L23) · [Finite rows](Narayana/WordChecks.lean#L431) |
| What was checked in the original release? | [Axioms](evidence/Audit.log) · [Dependencies](evidence/Trace.log) · [Replay](evidence/ReplayProof.log) |

## Historical checks and scope

The [4.24.0 release](https://github.com/2752792453s-star/q-narayana-unimodality/tree/v0.1.0) contains the original records. Two builds of that release produced byte-identical objects for all 234 local modules. A further replay used the same Lean 4.24.0 kernel and the existing external library cache. The audit reports 8,033 theorem entries, including seven identical repeats, and only `propext`, `Classical.choice` and `Quot.sound`. The trace from `Narayana.in_full` includes all 107 finite row proofs. It excludes the earlier conditional route through Qin's super Catalan unimodality result.

The [proof outline](PROOF.md) explains the reduction and the switch at $m=108$. The [single-file Chinese review copy](paper.zh.md) includes the equations, all tables, the root theorem and the Python checks. The [interactive paper](https://2752792453s-star.github.io/q-narayana-unimodality/paper.html) and [Lean reading guide](https://2752792453s-star.github.io/q-narayana-unimodality/guide.html) also work offline after download. The manuscript and the Lean development use some different arguments. The kernel checks the formal proof.

For a citation without attributing the proof to the publisher, see [CITATION.bib](CITATION.bib). Please include a theorem name, section or build log when reporting an issue. [Third-party notices](THIRD_PARTY/README.md)
