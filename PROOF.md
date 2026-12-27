# A route through the proof

[Statement](Narayana.lean#L35) · [Chinese manuscript](docs/paper.pdf) · [Build instructions](BUILD.md)

The variable $k$ of the [original conjecture](https://arxiv.org/pdf/2505.09821#page=24) is called $a$ here. Put $b=n-m-a$, let $D=m^2+2ab$, and use $j$ for a degree. We want the coefficient $\Delta_j=[q^j]\, (1-q)P_m(a,b)$ to be nonnegative up to $\lfloor D/2\rfloor$. For $m,a,b>0$ we prove strict positivity there with one exception.

This is a reading guide. The article and Lean use different intermediate proofs for some identities. The links follow the formal development.

## 1. Center the summands

Two finite expansions for the Narayana and super Catalan polynomials give integrality and nonnegative coefficients by induction. Reciprocity of the factorial products then gives symmetry. No unimodality property of the super Catalan polynomials is needed.

Write $G_{r,s}$ for the Gaussian polynomial of an $r$ by $s$ rectangle. Exchange $a,b$ so that $a\ge b$. When $a=m+c$, the [centered expansion](Narayana/Existence.lean#L125) reads

$$
P_m(a,b)=\sum_{i=0}^{\min(b,c)} q^{i(m+i)}G_{2a,b-i}\,P_m(i,c-i).
$$

Each summand has the same center because $2i(m+i)+2a(b-i)+m^2+2i(c-i)=D$. The smaller polynomial on the right has parameter sum $c$, strictly below $a+b$ for $m>0$. Induction therefore works simultaneously for all degrees on the left half.

## 2. Pass strict inequalities through products

A nonnegative symmetric unimodal polynomial of degree $N$ is a sum of nonnegative multiples of centered intervals $q^i(1+\cdots+q^{N-2i})$. Multiplying two intervals gives a direct criterion for a positive first difference. For the Gaussian factors the proof establishes [unimodality](Narayana/Gaussian.lean#L90) and [strictness from step two in large rectangles](Narayana/PakPanova.lean#L29).

The [strictness induction](Narayana/Strict.lean#L45) finds a contributing layer in the first or last summand of the expansion. It reduces the interior case to $1\le b\le a\le\max(63,m-1)$. The boundaries $m=0$ and $ab=0$ reduce to a square of a Gaussian polynomial and a single Gaussian polynomial, respectively.

## 3. Small parameters and low degrees

- For $1\le m\le107$, the [107 row proofs](Narayana/WordChecks.lean#L427) establish the required finite inequalities by kernel reduction. A sufficiently large power of two separates polynomial coefficients into digits of a natural number. The digit bound follows from evaluating the nonnegative polynomial at 1. The [coverage calculation](checks/Coverage.lean) counts 289,500 triples and 1,206,078,026 adjacent steps. The [exceptional row](Narayana/KernelCases.lean#L31) has its own proof.
- For $m\ge108$, the remaining triangle has $a<m$. A [single low-degree certificate](Narayana/SmallProduct.lean#L51) controls degrees 0 through 1,764 for the entire infinite family. The auxiliary series has one zero at degree 1. The factor $G_{a,b}$ supplies the missing term because both sides of the rectangle are positive.

The scripts in [reproduction](reproduction/) give additional numerical checks. The Lean proof has no input from their logs.

## 4. Remaining degrees

For $m\ge108$ and $1765\le j\le D/2$, extract $\Delta_j$ by integrating the centered generating function along a complex path. The real part of the starting point $u$ is chosen to cancel the first-order phase. The small-$u$ case requires care because the useful contribution can shrink as the degree approaches the middle.

| Range of $u$ | Method | Normalized lower bound | Article |
| --- | --- | --- | --- |
| $0<u<0.86$ | Deform the path and retain the factor $u$ before normalizing | $>0.08$ | pp. 9–15 |
| $0.86\le u\le2$ | Estimate paired factors on the same circle | $\ge0.03$ | pp. 16–20 |
| $2\le u\le6.5$ | Group repeated lattice points into twelve equal blocks | $\ge0.055$ | pp. 21–25 |
| $u\ge6.5$ | Rescale by $M=m/u$ and bound the remote factors geometrically | $\ge0.195$ | pp. 21–25 |

The normalizations are positive and differ across cases. Endpoints can overlap. Each line alone suffices in its range. The [case split](Narayana/Direct.lean#L19) combines these estimates with the low-degree result and the finite rows. [The final theorem](Narayana.lean#L35) translates the result back to the parameters of equation (87).

## 5. Read off the peaks

The exceptional left differences, including the constant coefficient, are $(1,1,1,2,2,0)$. Taking partial sums gives $(1,2,3,5,7,7)$. The degree is 11, so reflection makes degrees 4 through 7 a plateau. In every other interior case strict left differences and reflection force precisely the [central maximum or pair of maxima](Narayana/Plateau.lean).

## References

1. A. Rodelet–Causse and L. Tevlin, [*q-Super Catalan Numbers: Combinatorial Identities, Generating Functions, and Narayana Refinements*](https://arxiv.org/abs/2505.09821). See equation (87), Proposition 16 and Conjecture 1 in Section 6.4 of the preprint.
2. A. Schilling and S. O. Warnaar, [*A Generalization of the q-Saalschütz Sum and the Burge Transform*](https://arxiv.org/abs/math/9909044). See equation (1.3). The manuscript derives the needed specialization on page 4.
3. I. Pak and G. Panova, [*Strict Unimodality of q-Binomial Coefficients*](https://arxiv.org/abs/1306.5085). The required large-rectangle result is proved within the project.
