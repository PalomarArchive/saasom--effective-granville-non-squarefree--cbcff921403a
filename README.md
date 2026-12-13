# Sharp Granville bounds for binary forms with repeated factors

**Sigurd Høystad** · Lean 4.35.0 · [Apache-2.0](LICENSE)

Multiplicities can make the degree of a binary form arbitrarily large without changing the primes in its nonzero values. The exact lower growth exponent of the radical is determined by the degree $r$ of the reduced support.

For every fixed nonzero integral binary form $F$ with its reduced support supplied, put $H=\log\max(|a|,|q|)$ and $N=\log\operatorname{rad}|F(a,q)|$. Then

$$
\liminf_{\substack{H\to\infty,\ \gcd(a,q)=1\\ F(a,q)\ne 0}}
\frac{N}{H}=\max(0,r-2).
$$

For instance, $F=12X^5Y^7(X-Y)^3$ has degree 15 and reduced support $XY(X-Y)$ of degree 3. Its exponent is **1**. For any nonzero constant or any product supported on at most two projective points, the exponent is **0**.

## Statements

The [specification](NonSquarefreeChallenge.lean) and [proofs](NonSquarefreeSolution.lean) use the namespace `EffectiveNonSquarefreeGranville`. The arguments $f,D$ represent $F=\sum_i f_iX^iY^{D-i}$ with $f\ne 0$ and $\deg f\le D$. The same convention applies to $s,r$ and $S$. The predicate `IsReducedSupport` requires a primitive $s$ separable over $\mathbb Q$, with $s\mid f$ and $f\mid s^k$ in $\mathbb Q[X]$ for some natural $k$. Thus the affine supports coincide. The gap $r-\deg s$ is zero or one and is zero exactly when $D=\deg f$. This counts the point at infinity once whenever $Y$ divides $F$. The theorems take this relation as input. They do not implement an algorithm to extract $S$.

| Declaration | Conclusion |
|---|---|
| `effective_non_squarefree_granville_lower` | For $r\ge 3$, $0<\varepsilon\le 1$ and every coprime pair at which $F$ is nonzero, $(r-2-\varepsilon)H<N+r h(S)R(r,\lceil1/\varepsilon\rceil)$. |
| `granville_zero_lower` | $N\ge 0$, also for support degrees at most two. |
| `non_squarefree_granville_sharp_upper` | For every $\varepsilon>0$ and every real $M$ there is a coprime pair with $F\ne0$, $H>M$ and $N<(\max(0,r-2)+\varepsilon)H$. |
| `exact_liminf_support_exponent` | The least upper bound of the real numbers eventually bounded above by $N/H$ is $\max(0,r-2)$. |

All logs are natural. The radical is the product of the distinct prime divisors of the absolute value. Lean's empty product gives 1 at both 0 and 1. Only the nonnegativity lemma allows the zero value. Here $h(S)=1+\log\sum_i|s_i|$ and $R$ is the explicit, noncomputable `granvilleCutoff` in the specification. The liminf uses eventual bounds above arbitrary real height thresholds, so points at height zero do not affect it.

## How the proof works

[Integral transfer](NonSquarefree/Basic.lean) uses Gauss's lemma and scaling of polynomial roots to obtain $S(a,q)\mid F(a,q)$ even at $q=0$. Conversely $F(a,q)$ divides the content times a power of $S(a,q)$. In particular, the nonzero loci agree and the radical increases by at most a factor of the absolute content. The lower estimate now follows from the [pinned squarefree theorem](https://github.com/saasom/effective-granville-ridout-roth/tree/c9639a711c8d4546fa6b61c793086f47a74edbe7) with the height and degree of $S$.

For sharpness, write $B=\max(|a|,|q|)$. The construction proves a stronger fixed-form estimate $\operatorname{rad}|S(a,q)|\le C B^{\max(0,r-2)}$ at unbounded primitive heights. [Geometry](NonSquarefree/Geometry.lean) bounds the heights of primitive zeros using the finite rational root set. If $m\mid z|S(a,q)|$ with $z>0$, then
$\operatorname{rad}|S(a,q)|\,m\le\operatorname{rad}(m)\,z|S(a,q)|$.
It therefore suffices to find moduli of bounded radical with $B^{\min(r,2)}z\le C' m$.

* [Rational directions](NonSquarefree/Split.lean). Choose independent integer vectors $U,V$ on two zero lines. Form $W U+T V$ with $T=2^n$ and $W$ the largest power of 3 at most $T$. This is the adjugate construction in terms of its columns. The gcd $c$ divides the absolute determinant, so primitive heights are unbounded. Both $T$ and $W$ divide the unreduced value. Use $m=TW$ and $z=c^r$. In degree one only $U$ needs to be a zero and $m=T$ suffices. In degree zero both directions are free and $m=1$.
* [No rational root on a factor](NonSquarefree/Lift.lean). For a positive-degree integral factor $g$ without rational roots, clear a rational Bézout identity between $g$ and its derivative to obtain a nonzero integer $D'$. Put $c_0=g(0)\ne0$. The quotient $g(c_0 D't)/c_0$ is integral and congruent to 1 modulo $D'$. For some integer $t$ it is neither 1 nor $-1$, since otherwise $g^2$ would be constant on an infinite set. Any prime $p$ dividing this quotient gives a simple root. A Taylor correction lifts it to every power of $p$.
* [Short vectors](NonSquarefree/Lattice.lean). Set $T=p^n$. For a lift $b$ modulo $T^2$, pigeonhole $x-by$ on the integer square $[0,T]^2$. A nonzero difference $(ca,cq)$ has $cB\le T$. The linear congruence implies $T^2\mid c G(a,q)$, where $G$ is the homogenization of $g$ in its own degree. Since $G(a,q)\ne0$ and $c\le T$, its absolute value is at least $T$. Thus $B$ grows without bound. Take $m=T^2$ and $z=c$. Working with finite lifts suffices throughout.
* [Exhaustion](NonSquarefree/Cases.lean). If an affine rational zero is the only projective rational zero and $r\ge2$, remove its linear factor over the rationals. Separability ensures it cannot recur. Clearing denominators and taking the primitive part yields the required rootless factor. If no affine rational zero exists, use $s$ itself whenever it has positive degree.

The upper construction uses no Diophantine approximation theorem. For the liminf, any slope below $r-2$ when $r\ge3$ leaves room for a positive error and the fixed additive term at sufficiently large heights. At smaller degrees, nonnegativity suffices. The constructed pairs exclude every strictly larger eventual lower bound.

## Verification

With the pinned dependencies available, run the following in the repository root.

```sh
lake --wfail build
lake build NonSquarefreeChallenge
lake env lean -DautoImplicit=false -DwarningAsError=true NonSquarefreeCompare.lean
lake env lean -DautoImplicit=false -DwarningAsError=true --stdin <<'LEAN'
import NonSquarefreeAudit
open EffectiveNonSquarefreeGranville
run_meta do
  Audit.checkProject
  Audit.sweep #[``non_squarefree_granville_sharp_upper]
  Audit.sweep Audit.endpoints
LEAN
```

Only the challenge has placeholders. The [comparison](NonSquarefreeCompare.lean) reads the compiled fixture as data and compares types and definitions in the kernel. The [audit](NonSquarefreeAudit.lean) checks the proof dependencies against `propext`, `Classical.choice` and `Quot.sound`. Its separate upper-bound traversal rejects dependencies on the flagship libraries. The [Comparator configuration](comparator.json) lists the four endpoints.

## Background and attribution

[Granville (1998)](https://doi.org/10.1155/S1073792898000592) provides context for radicals and polynomial values. [Roth (1955)](https://doi.org/10.1112/S0025579300000644) gives the classical approximation background. The new question addressed here is sharpness across all support types when arbitrary repeated factors and content are allowed. Historical priority is unknown.

The squarefree proof dependency uses OpenAI's integer probe obstruction and Witt-ring methods. [Metadata](formalization.yaml) identifies the pinned sources, including [V] and [W], and records AI assistance. The challenge definitions and the comparison and audit utilities adapt the Apache-2.0 GranvilleRidout files to the new namespace, support predicate, four endpoints and independent upper-bound check.
