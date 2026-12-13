module
public import NonSquarefree.Defs
public import Mathlib.RingTheory.Polynomial.ScaleRoots
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Integral divisibility on both charts and elementary size estimates. -/

@[expose] public section
noncomputable section
namespace EffectiveNonSquarefreeGranville
open Polynomial
variable {f s : ℤ[X]} {D r : ℕ} {a q : ℤ}

theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

theorem rad_mul (m n : ℕ) : rad (m*n) ≤ rad m * rad n :=
  (Nat.le_mul_of_pos_left _ (rad_pos (m.gcd n))).trans_eq
    (Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul m n id)

theorem rad_le {m : ℕ} (hm : m ≠ 0) : rad m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

theorem rad_mono {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : rad m ≤ rad n :=
  Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn)
    fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_le

theorem rad_pow (m k : ℕ) : rad (m^k) ≤ rad m := by
  by_cases hk : k = 0
  · rw [hk, pow_zero, show rad 1 = 1 by simp [rad]]; exact rad_pos m
  · simp [rad, Nat.primeFactors_pow _ hk]

theorem rad_save {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) :
    rad n * m ≤ rad m * n := by
  obtain ⟨t, rfl⟩ := h
  have ht := right_ne_zero_of_mul hn
  calc
    _ ≤ (rad m * t) * m :=
      Nat.mul_le_mul_right _ ((rad_mul m t).trans (Nat.mul_le_mul_left _ (rad_le ht)))
    _ = _ := by ring

/-- Evaluation at the affine degree, including at q = 0. -/
def aff (f : ℤ[X]) (a q : ℤ) := eval a (f.scaleRoots q)

theorem hom_aff (hf : f.natDegree ≤ D) (a q : ℤ) :
    homEval f D a q = q^(D-f.natDegree) * aff f a q := by
  rw [homEval, aff, scaleRoots, eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := le_natDegree_of_mem_supp i hi
  rw [eval_monomial, show D-i = D-f.natDegree + (f.natDegree-i) by omega, pow_add]
  ring

theorem aff_mul (hf : f ≠ 0) (hs : s ≠ 0) (a q : ℤ) :
    aff (f*s) a q = aff f a q * aff s a q := by
  unfold aff
  rw [mul_scaleRoots' _ _ _ (mul_ne_zero (leadingCoeff_ne_zero.mpr hf)
    (leadingCoeff_ne_zero.mpr hs)), eval_mul]

theorem aff_dvd (h : s ∣ f) (hf : f ≠ 0) (a q : ℤ) : aff s a q ∣ aff f a q := by
  obtain ⟨g, rfl⟩ := h
  rw [aff_mul (left_ne_zero_of_mul hf) (right_ne_zero_of_mul hf)]
  exact dvd_mul_right _ _

theorem aff_pow (hs : s ≠ 0) (a q : ℤ) (k : ℕ) : aff (s^k) a q = (aff s a q)^k := by
  induction k with
  | zero => simp [aff]
  | succ k ih => rw [pow_succ, aff_mul (pow_ne_zero _ hs) hs, ih, pow_succ]

theorem lower_dvd (h : IsReducedSupport f D s r) (a q : ℤ) :
    homEval s r a q ∣ homEval f D a q := by
  obtain ⟨hf, hd, hp, _, hr, ht, he, hsf, _⟩ := h
  rw [hom_aff hd, hom_aff hr]
  exact mul_dvd_mul (pow_dvd_pow q (by omega))
    (aff_dvd ((IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hp).mpr hsf) hf a q)

theorem upper_rad (h : IsReducedSupport f D s r) (hv : homEval s r a q ≠ 0) :
    homEval f D a q ≠ 0 ∧ rad (homEval f D a q).natAbs ≤
      f.content.natAbs * rad (homEval s r a q).natAbs := by
  obtain ⟨hf, hd, hp, _, hr, _, he, _, k, hk⟩ := h
  have ht : f.primPart ∣ s^k := by
    apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ f.isPrimitive_primPart).mpr
    rw [Polynomial.map_pow]
    exact dvd_trans (Polynomial.map_dvd _ f.primPart_dvd) hk
  have ha := aff_dvd ht (pow_ne_zero k hp.ne_zero) a q
  rw [aff_pow hp.ne_zero] at ha
  have hc : f.content ≠ 0 := mt content_eq_zero_iff.mp hf
  have hf' : aff f a q = f.content * aff f.primPart a q := by
    conv => lhs; rw [f.eq_C_content_mul_primPart, aff_mul (C_ne_zero.mpr hc) f.primPart_ne_zero]
    unfold aff; rw [scaleRoots_C, eval_C]
  let m := k + D + 1
  have hu : homEval f D a q ∣ f.content * homEval s r a q ^ m := by
    rw [hom_aff hd, hom_aff hr, hf', mul_left_comm, mul_pow, ← pow_mul]
    apply mul_dvd_mul_left
    refine mul_dvd_mul (pow_dvd_pow q ?_) (ha.trans (pow_dvd_pow _ (by unfold m; omega)))
    by_cases h : r = s.natDegree
    · rw [he.mp h, Nat.sub_self]; exact Nat.zero_le _
    · exact le_trans (show D-f.natDegree ≤ m by unfold m; omega)
        (Nat.le_mul_of_pos_left m (by omega))
  have hn := mul_ne_zero hc (pow_ne_zero m hv)
  have hb := rad_mono (Int.natAbs_dvd_natAbs.mpr hu) (Int.natAbs_ne_zero.mpr hn)
  rw [Int.natAbs_mul, Int.natAbs_pow] at hb
  exact ⟨ne_zero_of_dvd_ne_zero hn hu, hb.trans ((rad_mul _ _).trans
    (Nat.mul_le_mul (rad_le (Int.natAbs_ne_zero.mpr hc)) (rad_pow _ _)))⟩

/-- Ordinary multiplicative height for a primitive pair. -/
def box (a q : ℤ) := max a.natAbs q.natAbs

/-- Integral coefficient norm. -/
def mass (s : ℤ[X]) : ℕ := ∑ i ∈ s.support, (s.coeff i).natAbs

theorem size (hd : s.natDegree ≤ r) (a q : ℤ) :
    (homEval s r a q).natAbs ≤ mass s * box a q ^ r := by
  unfold homEval mass
  rw [Finset.sum_mul]
  refine le_trans (Int.natAbs_sum_le _ _) (Finset.sum_le_sum ?_)
  intro i hi
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ box a q ^ i * box a q ^ (r-i) := Nat.mul_le_mul
      (Nat.pow_le_pow_left (le_max_left _ _) _) (Nat.pow_le_pow_left (le_max_right _ _) _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le ((le_natDegree_of_mem_supp i hi).trans hd)]

end EffectiveNonSquarefreeGranville
