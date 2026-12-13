module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.NumberTheory.Padics.PadicNorm
public import Mathlib.FieldTheory.Separable

/-! Radical growth for binary forms with arbitrary content and multiplicities. -/

@[expose] public section
noncomputable section
namespace EffectiveNonSquarefreeGranville
open Real

/-- Sum of the absolute values of the integer coefficients, taken in ℝ. -/
def coeffNorm (f : Polynomial ℤ) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|
/-- One plus log of the coefficient norm (Real.log 0 = 0). -/
def height (f : Polynomial ℤ) : ℝ := 1 + log (coeffNorm f)

namespace Bounds

/-- 10⁴ times m, where the theorems take m = ⌈1/ε⌉₊. -/
def E (m : ℕ) : ℕ := 10^4 * m
/-- Power of two with exponent 10¹⁰ times the degree times E. -/
def s (d m : ℕ) : ℕ := 2^(10^10 * d * E m)
/-- Apply the base-two exponential twice to the square of s. -/
def L (d m : ℕ) : ℕ := 2^(2^(s d m ^ 2))
/-- The 200th power of L. -/
def S (d m : ℕ) : ℕ := L d m ^ 200
/-- Power of two with exponent the ceiling of twice the triple exponential of S. -/
def k (d m : ℕ) : ℕ := 2^⌈2 * exp (exp (exp (S d m)))⌉₊
/-- The square of k. -/
def Q (d m : ℕ) : ℕ := k d m ^ 2
/-- The square of Q times the ceiling of the natural exponential of k. -/
def n (d m : ℕ) : ℕ := Q d m ^ 2 * ⌈exp (k d m)⌉₊

end Bounds

/-- The height multiplier, given by the double natural exponential of Bounds.n. -/
def granvilleCutoff (d m : ℕ) : ℝ := exp (exp (Bounds.n d m))

/-- For d ≥ natDegree f, evaluate the degree-d homogenization at (a,q), with Y = q. -/
def homEval (f : Polynomial ℤ) (d : ℕ) (a q : ℤ) : ℤ :=
  ∑ i ∈ f.support, f.coeff i * a^i * q^(d-i)

/-- Log of the larger absolute coordinate, projective height for coprime pairs. -/
def H (a q : ℤ) : ℝ := log (max |(a:ℝ)| |(q:ℝ)|)

/-- Product of distinct prime divisors for n > 0. Empty product 1 at 1 and 0. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The integral degree-D form is nonzero. Its reduced degree-r support is
primitive and separable on the affine chart with exactly the same factors
over ℚ. The possible factor at infinity occurs once iff it occurs in the form. -/
def IsReducedSupport (f : Polynomial ℤ) (D : ℕ) (s : Polynomial ℤ) (r : ℕ) : Prop :=
  f ≠ 0 ∧ f.natDegree ≤ D ∧ s.IsPrimitive ∧ (s.map (Int.castRingHom ℚ)).Separable ∧
  s.natDegree ≤ r ∧ r ≤ s.natDegree + 1 ∧ (r = s.natDegree ↔ D = f.natDegree) ∧
  s.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ) ∧
  ∃ k : ℕ, f.map (Int.castRingHom ℚ) ∣ (s.map (Int.castRingHom ℚ)) ^ k

/-- Effective additive lower bound in terms of the reduced support. -/
public theorem effective_non_squarefree_granville_lower
    (f : Polynomial ℤ) (D : ℕ) (s : Polynomial ℤ) (r : ℕ) (hs : IsReducedSupport f D s r)
    (hr : 3 ≤ r) (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1)
    (a q : ℤ) (hc : IsCoprime a q) (hv : homEval f D a q ≠ 0) :
    (r - 2 - ε : ℝ) * H a q <
      log (rad (homEval f D a q).natAbs) + r * height s * granvilleCutoff r ⌈1 / ε⌉₊ := by sorry

/-- The zero slope lower bound, sufficient in degrees of support at most two. -/
public theorem granville_zero_lower (f : Polynomial ℤ) (D : ℕ) (a q : ℤ) :
    0 ≤ log (rad (homEval f D a q).natAbs) := by sorry

/-- Every larger slope fails at arbitrarily high primitive nonzeros. -/
public theorem non_squarefree_granville_sharp_upper
    (f : Polynomial ℤ) (D : ℕ) (s : Polynomial ℤ) (r : ℕ) (hs : IsReducedSupport f D s r)
    (ε : ℝ) (he : 0 < ε) (M : ℝ) :
    ∃ a q : ℤ, IsCoprime a q ∧ homEval f D a q ≠ 0 ∧ M < H a q ∧
      log (rad (homEval f D a q).natAbs) < (max (r : ℝ) 2 - 2 + ε) * H a q := by sorry

/-- The liminf, expressed as the least upper bound of eventual lower bounds. -/
public theorem exact_liminf_support_exponent
    (f : Polynomial ℤ) (D : ℕ) (s : Polynomial ℤ) (r : ℕ) (hs : IsReducedSupport f D s r) :
    IsLUB {t : ℝ | ∃ M : ℝ, ∀ a q : ℤ, IsCoprime a q → homEval f D a q ≠ 0 →
      M < H a q → t ≤ log (rad (homEval f D a q).natAbs) / H a q} (max (r : ℝ) 2 - 2) := by sorry

end EffectiveNonSquarefreeGranville
