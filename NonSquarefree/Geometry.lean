module
public import NonSquarefree.Basic

/-! Primitive reduction, avoidance of rational zeros, and the common radical estimate. -/

@[expose] public section
noncomputable section
namespace EffectiveNonSquarefreeGranville
open Polynomial
variable {s : ℤ[X]} {r : ℕ} {a q : ℤ}

theorem hom_scale (hd : s.natDegree ≤ r) (a q c : ℤ) :
    homEval s r (a*c) (q*c) = homEval s r a q * c^r := by
  rw [homEval, homEval, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_pow, mul_pow]
  have he : c^i * c^(r-i) = c^r := by
    rw [← pow_add, Nat.add_sub_of_le ((le_natDegree_of_mem_supp i hi).trans hd)]
  rw [← he]
  ring

theorem hom_congr {m a' q' : ℤ} (s : ℤ[X]) (r : ℕ)
    (ha : a ≡ a' [ZMOD m]) (hq : q ≡ q' [ZMOD m]) :
    homEval s r a q ≡ homEval s r a' q' [ZMOD m] := by
  unfold homEval
  induction s.support using Finset.induction_on with
  | empty => simp
  | insert i t h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h]
    exact (((Int.ModEq.refl _).mul (ha.pow i)).mul (hq.pow _)).add ih

theorem hom_rat (hd : s.natDegree ≤ r) (a : ℤ) (hq : q ≠ 0) :
    homEval s r a q = 0 ↔ (s.map (Int.castRingHom ℚ)).IsRoot ((a:ℚ) / q) := by
  have h : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have he : (homEval s r a q : ℚ) =
      eval ((a:ℚ)/q) (s.map (Int.castRingHom ℚ)) * q^r := by
    rw [homEval, Int.cast_sum, eval_map, eval₂_eq_sum, Polynomial.sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := (le_natDegree_of_mem_supp i hi).trans hd
    simp only [Int.cast_mul, Int.cast_pow, Int.coe_castRingHom, div_pow,
      pow_sub₀ _ h hi']
    ring
  rw [← Int.cast_eq_zero (α := ℚ), he, mul_eq_zero, or_iff_left (pow_ne_zero _ h)]
  rfl

theorem box_mul (a q c : ℤ) : box (a*c) (q*c) = box a q * c.natAbs := by
  simp only [box, Int.natAbs_mul, max_mul_of_nonneg _ _ (Nat.zero_le _)]

theorem primitive {x y : ℤ} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ (c : ℕ) (a q : ℤ), 0 < c ∧ IsCoprime a q ∧ x = a*c ∧ y = q*c ∧
      box x y = box a q * c := by
  have hp := Int.gcd_pos_iff.mpr h
  obtain ⟨a,q,hg,hx,hy⟩ := Int.exists_gcd_one hp
  refine ⟨_,a,q,hp,Int.isCoprime_iff_gcd_eq_one.mpr hg,hx,hy,?_⟩
  exact (congrArg₂ box hx hy).trans (by rw [box_mul, Int.natAbs_natCast])

theorem avoid (hs : s ≠ 0) (hd : s.natDegree ≤ r) :
    ∃ L : ℕ, ∀ a q : ℤ, IsCoprime a q → L < box a q → homEval s r a q ≠ 0 := by
  let p := s.map (Int.castRingHom ℚ)
  let b := fun t : ℚ => box t.num t.den
  have hp : p ≠ 0 := by
    intro h
    apply hs
    apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [Polynomial.map_zero]; exact h
  refine ⟨max 1 (p.roots.toFinset.sup b), fun a q hc hb hz => ?_⟩
  have hq : q ≠ 0 := by
    intro h
    subst q
    have ha := Int.isCoprime_iff_gcd_eq_one.mp hc
    simp at ha
    simp [box, ha] at hb
  let t : ℚ := (a : ℚ) / q
  have ht : t ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr
    ((mem_roots hp).mpr ((hom_rat hd a hq).mp hz))
  have he : a * (t.den : ℤ) = q * t.num := by
    have hh : (a:ℚ) / q = t.num / (t.den:ℚ) := (Rat.num_div_den t).symm
    rw [div_eq_div_iff (by exact_mod_cast hq) (by exact_mod_cast t.den_ne_zero),
        mul_comm (t.num : ℚ)] at hh
    exact_mod_cast hh
  obtain ⟨c,hc'⟩ := hc.symm.dvd_of_dvd_mul_left (show q ∣ a * (t.den : ℤ) by rw [he]; simp)
  have hn : c ≠ 0 := by intro h; simp [h, t.den_ne_zero] at hc'
  have ha : t.num = a*c := mul_left_cancel₀ hq (by rw [← he, hc']; ring)
  have hle : box a q ≤ b t := by
    unfold b
    rw [ha, hc', box_mul]
    exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hn)
  exact (not_le_of_gt hb) (hle.trans ((Finset.le_sup ht).trans (le_max_right _ _)))

/-- Unbounded primitive nonzeros satisfying a uniform power bound. -/
def Good (s : ℤ[X]) (r : ℕ) : Prop :=
  ∃ C : ℕ, ∀ B : ℕ, ∃ a q : ℤ, IsCoprime a q ∧ B < box a q ∧ homEval s r a q ≠ 0 ∧
    rad (homEval s r a q).natAbs ≤ C * box a q ^ (r-2)

theorem good_of_saving (hs : s ≠ 0) (hd : s.natDegree ≤ r) (C : ℕ)
    (h : ∀ B : ℕ, ∃ (a q : ℤ) (N z : ℕ), IsCoprime a q ∧ B < box a q ∧ 0 < z ∧
      N ∣ (homEval s r a q).natAbs * z ∧ rad N ≤ C ∧
      box a q ^ min r 2 * z ≤ C * N) : Good s r := by
  obtain ⟨L,hL⟩ := avoid hs hd
  refine ⟨C*C*mass s, fun B => ?_⟩
  obtain ⟨a,q,N,z,hc,hb,hz,hdv,hr,hb'⟩ := h (max B L)
  have hv := hL a q hc ((le_max_right _ _).trans_lt hb)
  have hn := Int.natAbs_ne_zero.mpr hv
  have hzn := mul_ne_zero hn hz.ne'
  have hl := (Nat.mul_le_mul_right N (rad_mono (dvd_mul_right _ z) hzn)).trans
    (rad_save hdv hzn)
  have hx : 0 < box a q := (Nat.zero_le _).trans_lt hb
  refine ⟨a,q,hc,(le_max_left _ _).trans_lt hb,hv,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < box a q ^ min r 2 * z by positivity)
  let v := (homEval s r a q).natAbs
  calc
    _ ≤ rad v * (C*N) := Nat.mul_le_mul_left _ hb'
    _ = C * (rad v * N) := by ring
    _ ≤ C * (C * (mass s * box a q ^ r * z)) := Nat.mul_le_mul_left _
      (hl.trans (Nat.mul_le_mul hr (Nat.mul_le_mul_right _ (size hd a q))))
    _ = _ := by
      have he : box a q ^ r = box a q ^ (r-2) * box a q ^ min r 2 := by
        rw [← pow_add, show r-2 + min r 2 = r by omega]
      rw [he]
      ring

end EffectiveNonSquarefreeGranville
