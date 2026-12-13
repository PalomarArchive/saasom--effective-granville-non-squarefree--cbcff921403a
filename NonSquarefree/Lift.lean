module
public import NonSquarefree.Basic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Int.Basic

/-! An elementary Schur argument avoiding the Bézout constant, followed
by one-digit Hensel lifting. Everything here takes place in ℤ or ℚ. -/

namespace EffectiveNonSquarefreeGranville
open Polynomial

public theorem clear (p : ℚ[X]) :
    ∃ (u : ℤ[X]) (b : ℤ), b ≠ 0 ∧ u.map (Int.castRingHom ℚ) = C (b : ℚ) * p := by
  obtain ⟨b,hb,h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  rw [← IsScalarTower.algebraMap_smul ℚ b p, smul_eq_C_mul] at h
  exact ⟨_,b,nonZeroDivisors.ne_zero hb,h⟩

variable {g : ℤ[X]}

private theorem bezout (hs : (g.map (Int.castRingHom ℚ)).Separable) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ x m : ℤ, m ∣ g.eval x → m ∣ g.derivative.eval x → m ∣ D := by
  obtain ⟨a,b,hab⟩ := hs
  obtain ⟨u,c,hc,hu⟩ := clear a
  obtain ⟨v,d,hd,hv⟩ := clear b
  have he : C d * u * g + C c * v * g.derivative = C (c*d) := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hu, Polynomial.map_mul,
      Polynomial.map_mul, hv, ← derivative_map, map_C, map_C, map_C]
    simp only [Int.coe_castRingHom, _root_.map_mul]
    linear_combination (C (c:ℚ) * C (d:ℚ)) * hab
  refine ⟨c*d,mul_ne_zero hc hd,fun x m hx hy => ?_⟩
  have hh := congrArg (eval x) he
  rw [eval_add, eval_mul, eval_mul (p := C c * v), eval_C] at hh
  rw [← hh]
  exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)

private theorem schur (hg : 0 < g.natDegree) (h0 : g.eval 0 ≠ 0) {D : ℤ} (hd : D ≠ 0) :
    ∃ (p : ℕ) (x : ℤ), p.Prime ∧ ¬(p:ℤ) ∣ D ∧ (p:ℤ) ∣ g.eval x := by
  let c := g.eval 0
  have hn : ∃ t : ℤ, g.eval (c*D*t) ^ 2 ≠ c ^ 2 := by
    by_contra! h
    have hi : Function.Injective (fun t : ℤ => c*D*t) :=
      fun _ _ he => mul_left_cancel₀ (mul_ne_zero h0 hd) he
    have he : g^2 = C (c^2) := by
      apply eq_of_infinite_eval_eq
      apply (Set.infinite_range_of_injective hi).mono
      rintro _ ⟨t,rfl⟩
      simp only [Set.mem_ofPred_eq, eval_pow, eval_C, h]
    have hh := congrArg natDegree he
    rw [natDegree_pow, natDegree_C] at hh
    omega
  obtain ⟨t,ht⟩ := hn
  have h := sub_dvd_eval_sub (c*D*t) 0 g
  rw [sub_zero] at h
  obtain ⟨z,hz⟩ := h
  have he : g.eval (c*D*t) = c * (1 + D*t*z) := by
    rw [sub_eq_iff_eq_add.mp hz]; unfold c; ring
  have hu : (1+D*t*z).natAbs ≠ 1 := by
    intro hu
    apply ht
    rw [he, mul_pow]
    rcases Int.natAbs_eq_natAbs_iff.mp (show (1+D*t*z).natAbs = (1:ℤ).natAbs from hu) with h|h
    · rw [h]; ring
    · rw [h]; ring
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hu
  have hpd' := Int.natCast_dvd.mpr hpd
  refine ⟨p,c*D*t,hp,fun h => ?_,by rw [he]; exact dvd_mul_of_dvd_right hpd' _⟩
  have h1 : (p:ℤ) ∣ 1 := (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h t) z)).mp hpd'
  exact hp.not_dvd_one (Int.natCast_dvd.mp h1)

public theorem lifts (hg : 0 < g.natDegree) (h0 : g.eval 0 ≠ 0)
    (hs : (g.map (Int.castRingHom ℚ)).Separable) :
    ∃ p : ℕ, p.Prime ∧ ∀ n : ℕ, ∃ x : ℤ, (p:ℤ)^n ∣ g.eval x := by
  obtain ⟨D,hd,hb⟩ := bezout hs
  obtain ⟨p,x,hp,hnd,hx⟩ := schur hg h0 hd
  have hp' : Prime (p:ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa)
  refine ⟨p,hp,fun n => ?_⟩
  induction n with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
    by_cases hn : n = 0
    · exact ⟨x,by simpa [hn]⟩
    obtain ⟨y,hy⟩ := ih
    have hy' := dvd_trans (dvd_pow_self (p:ℤ) hn) hy
    have hcop := hp'.coprime_iff_not_dvd.mpr (fun h => hnd (hb y p hy' h))
    obtain ⟨a,b,hab⟩ := hcop
    obtain ⟨z,hz⟩ := hy
    let k := -(b*z)
    obtain ⟨w,hw⟩ := exists_mul_sq_add_linear_part_eq_eval_add g y ((p:ℤ)^n*k)
    refine ⟨y + (p:ℤ)^n*k, ?_⟩
    rw [← hw,hz,add_assoc]
    apply dvd_add
    · rw [mul_pow, ← pow_mul]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
    · refine ⟨a*z, ?_⟩
      rw [pow_succ]
      unfold k
      linear_combination -((p:ℤ)^n * z) * hab

end EffectiveNonSquarefreeGranville
