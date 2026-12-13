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

## Effective abc from the squarefree bound

For positive integers $x+y=z$ with $\gcd(x,y)=1$, take $F(X,Y)=XY(X-Y)$ and the coprime pair $(x,z)$. Then $F(x,z)=-xyz$, so $H=\log z$ and $N=\log\operatorname{rad}(xyz)$. The pinned squarefree theorem [`EffectiveGranville.effective_granville_additive`](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/Solution.lean#L23-L31) already applies at every height. The affine polynomial $F(X,1)=X^2-X$ is primitive and separable, with coefficient height $1+\log 2$. Homogenizing to degree three adds the simple factor $Y$. For any $\delta>0$, set $\varepsilon=\delta/(1+\delta)$ and $m=\lceil 1/\varepsilon\rceil$. The estimate gives

$$
(1-\varepsilon)\log z < \log\operatorname{rad}(xyz)+3(1+\log 2)R(3,m).
$$

Multiplying by $1+\delta$ and exponentiating yields effective abc with an explicit constant,

$$
z < K_\delta\operatorname{rad}(xyz)^{1+\delta},
\qquad K_\delta=\exp\!\big(3(1+\delta)(1+\log 2)R(3,m)\big).
$$

The [companion Lean proof](https://github.com/saasom/effective-abc-via-granville/blob/3f6735b113c8607edf393e0f58c1f436029c5121/ABCSolution.lean#L74-L110) uses $(z,x)$ and states the conclusion with $\le$.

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

[Granville (1998)](https://doi.org/10.1155/S1073792898000592) provides context for radicals and polynomial values. [Roth (1955)](https://doi.org/10.1112/S0025579300000644) gives the classical approximation background.

[Theorem A of OpenAI’s *The abc conjecture*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L128-L137) gives effective abc with a different explicit bound. [Theorem B](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L183-L197) treats moving squarefree forms over number fields. The pinned squarefree development gives an explicit error over $\mathbb Q$. Its proof uses Witt-ring methods and the integer probe obstruction from `openai/math` at `0a7d702ba7`, without invoking OpenAI’s [specialized Lean abc inequality](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L55-L60).

Here we transfer the squarefree lower bound to arbitrary multiplicities and nonzero content with the same cutoff for the reduced projective support. Separately, `non_squarefree_granville_sharp_upper` constructs pairs of unbounded height with no proof dependencies on OAI, EffectiveGranville or EffectiveRoth. Combining the two directions, using nonnegativity for $r\le 2$, gives the exact $\liminf N/H=\max(0,r-2)$.

The challenge definitions and the comparison and audit utilities adapt the Apache-2.0 GranvilleRidout files to the new namespace, support predicate, four endpoints and independent upper-bound check. [Metadata](formalization.yaml) records the sources and assistance from Gemini Neon and GPT-6.3 Astra under Sigurd Høystad’s direction.
