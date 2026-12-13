module
public import NonSquarefree.Geometry
import Mathlib.Data.Nat.Log

/-! Two independent directions. In reduced degrees zero and one, unused
directions are arbitrary. Only the required zeros contribute divisors. -/

namespace EffectiveNonSquarefreeGranville
open Polynomial
variable {s : ℤ[X]} {r : ℕ}

private theorem power_save (n r v : ℕ)
    (ht : 1 ≤ r → 2^n ∣ v) (hw : 2 ≤ r → 3^(Nat.log 3 (2^n)) ∣ v) :
    ∃ N : ℕ, N ∣ v ∧ rad N ≤ 6 ∧ (2^n)^(min r 2) ≤ 3*N := by
  have hr := (rad_pow 2 n).trans (rad_le (by decide))
  by_cases h : 2 ≤ r
  · let j := Nat.log 3 (2^n)
    have hco := (show Nat.Coprime 2 3 by decide).pow n j
    have hlt : 2^n < 3^j * 3 := by
      rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by decide) _
    refine ⟨_, hco.mul_dvd_of_dvd_of_dvd (ht (by omega)) (hw h),
      (rad_mul _ _).trans (Nat.mul_le_mul hr ((rad_pow 3 j).trans (rad_le (by decide)))), ?_⟩
    rw [min_eq_right h, sq]
    exact (Nat.mul_le_mul_left _ hlt.le).trans_eq (by unfold j; ring)
  · by_cases h1 : 1 ≤ r
    · exact ⟨_,ht h1,hr.trans (by decide),by rw [show min r 2 = 1 by omega, pow_one]; omega⟩
    · exact ⟨1,one_dvd _,(rad_le (by decide)).trans (by decide),by
        rw [show min r 2 = 0 by omega, pow_zero]; decide⟩

private theorem gcd_bound {x y u v w t : ℤ} {T W c : ℕ}
    (hx : x = u*W + w*T) (hy : y = v*W + t*T)
    (hco : T.Coprime W) (hcx : (c:ℤ) ∣ x) (hcy : (c:ℤ) ∣ y) :
    c ∣ (u*t-v*w).natAbs := by
  have h₁ : (c:ℤ) ∣ (u*t-v*w)*T := by
    rw [show (u*t-v*w)*(T:ℤ) = u*y-v*x by rw [hx,hy]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hcy _) (dvd_mul_of_dvd_right hcx _)
  have h₂ : (c:ℤ) ∣ (u*t-v*w)*W := by
    rw [show (u*t-v*w)*(W:ℤ) = t*x-w*y by rw [hx,hy]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hcx _) (dvd_mul_of_dvd_right hcy _)
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at h₁ h₂
  simpa only [Nat.gcd_mul_left, hco.gcd_eq_one, mul_one] using Nat.dvd_gcd h₁ h₂

private theorem lin_bound {a b x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    a*x + b*y ≤ (a+b)*B := by
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hx) (Nat.mul_le_mul_left _ hy)

public theorem split_good (hs : s ≠ 0) (hd : s.natDegree ≤ r)
    (u v w t : ℤ) (hdet : u*t-v*w ≠ 0)
    (hu : 1 ≤ r → homEval s r u v = 0) (hw : 2 ≤ r → homEval s r w t = 0) : Good s r := by
  let d := (u*t-v*w).natAbs
  let K := (u.natAbs+w.natAbs)+(v.natAbs+t.natAbs)
  have hd' : 0 < d := Int.natAbs_pos.mpr hdet
  refine good_of_saving hs hd (max 6 (K^min r 2 * 3 * d^r)) (fun B => ?_)
  let n := K * (B*d)
  let T := 2^n
  let W := 3^(Nat.log 3 T)
  have ht : K * (B*d) < T := Nat.lt_two_pow_self
  have ht' : 0 < T := Nat.zero_lt_of_lt ht
  have hwt : W ≤ T := Nat.pow_log_le_self _ ht'.ne'
  let x : ℤ := u*W + w*T
  let y : ℤ := v*W + t*T
  have he : (u*t-v*w)*T = u*y-v*x := by unfold x y; ring
  have hsize : T ≤ K * box x y := by
    calc
      _ ≤ d*T := Nat.le_mul_of_pos_left _ hd'
      _ = (u*y-v*x).natAbs := by rw [← he, Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ _ := (Int.natAbs_sub_le _ _).trans (by
        rw [Int.natAbs_mul, Int.natAbs_mul]
        exact (lin_bound (le_max_right _ _) (le_max_left _ _)).trans
          (Nat.mul_le_mul_right _ (by unfold K; omega)))
  have hxy : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! hh
    simp [box, hh] at hsize
    omega
  obtain ⟨c,a,q,hc,hcop,hx,hy,hbox⟩ := primitive hxy
  have hcd : c ≤ d := Nat.le_of_dvd hd' (gcd_bound (x := x) (y := y)
    (W := W) (T := T) rfl rfl ((show Nat.Coprime 2 3 by decide).pow _ _)
    (dvd_of_mul_left_eq a hx.symm) (dvd_of_mul_left_eq q hy.symm))
  have hb : B < box a q := by
    by_contra! h
    rw [hbox] at hsize
    exact ht.not_ge (hsize.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h hcd)))
  have hupp : box a q ≤ K * T := by
    refine (Nat.le_mul_of_pos_right _ hc).trans (hbox.symm.le.trans (max_le ?_ ?_))
    · refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      exact (lin_bound hwt le_rfl).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · refine (Int.natAbs_add_le _ _).trans ?_
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      exact (lin_bound hwt le_rfl).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  have h₁ (hr : 1 ≤ r) : T ∣ (homEval s r x y).natAbs := by
    rw [← Int.natCast_dvd, ← Int.modEq_zero_iff_dvd]
    have hh := hom_congr (m := T) (a := x) (q := y) (a' := u*W) (q' := v*W) s r
      (by rw [Int.modEq_iff_dvd]; simp [x]) (by rw [Int.modEq_iff_dvd]; simp [y])
    rwa [hom_scale hd, hu hr, zero_mul] at hh
  have h₂ (hr : 2 ≤ r) : W ∣ (homEval s r x y).natAbs := by
    rw [← Int.natCast_dvd, ← Int.modEq_zero_iff_dvd]
    have hh := hom_congr (m := W) (a := x) (q := y) (a' := w*T) (q' := t*T) s r
      (by rw [Int.modEq_iff_dvd]; simp [x]) (by rw [Int.modEq_iff_dvd]; simp [y])
    rwa [hom_scale hd, hw hr, zero_mul] at hh
  obtain ⟨N,hn,hr,hsave⟩ := power_save n r _ h₁ h₂
  rw [hx,hy,hom_scale hd,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hn
  refine ⟨a,q,N,c^r,hcop,hb,pow_pos hc _,hn,hr.trans (le_max_left _ _),?_⟩
  calc
    _ ≤ (K*T)^min r 2 * d^r :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hupp _) (Nat.pow_le_pow_left hcd _)
    _ = K^min r 2 * T^min r 2 * d^r := by rw [mul_pow]
    _ ≤ K^min r 2 * (3*N) * d^r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsave)
    _ = K^min r 2 * 3 * d^r * N := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)

end EffectiveNonSquarefreeGranville
