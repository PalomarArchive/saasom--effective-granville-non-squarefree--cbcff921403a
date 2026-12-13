module
public import NonSquarefree.Defs
import NonSquarefree.Cases
import NonSquarefree.Geometry
import NonSquarefree.Basic
import EffectiveGranville.Main
import EffectiveGranville.Charts

/-! The effective inequality uses the squarefree theorem. The upper bound
uses only integral divisibility and the elementary constructions in Cases. -/

namespace EffectiveNonSquarefreeGranville
open Real

/-- Effective additive lower bound in terms of the reduced support. -/
public theorem effective_non_squarefree_granville_lower
    (f : Polynomial ℤ) (D : ℕ) (s : Polynomial ℤ) (r : ℕ) (hs : IsReducedSupport f D s r)
    (hr : 3 ≤ r) (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1)
    (a q : ℤ) (hc : IsCoprime a q) (hv : homEval f D a q ≠ 0) :
    (r - 2 - ε : ℝ) * H a q <
      log (rad (homEval f D a q).natAbs) + r * height s * granvilleCutoff r ⌈1 / ε⌉₊ := by
  have hdv := lower_dvd hs a q
  have hne := ne_zero_of_dvd_ne_zero hv hdv
  obtain ⟨_,_,hp,hsep,hd,ht,_⟩ := hs
  have hlow : (r - 2 - ε : ℝ) * H a q <
      log (rad (homEval s r a q).natAbs) + r * height s * granvilleCutoff r ⌈1 / ε⌉₊ :=
    EffectiveGranville.Descent.granville_additive EffectiveGranville.Descent.strong
      s r hp hsep hd ht (by omega) ε he he' a q hc hne
  refine hlow.trans_le (add_le_add_left (log_le_log (Nat.cast_pos.mpr (rad_pos _)) ?_) _)
  exact Nat.cast_le.mpr (rad_mono (Int.natAbs_dvd_natAbs.mpr hdv) (Int.natAbs_ne_zero.mpr hv))

/-- The zero slope lower bound, sufficient in degrees of support at most two. -/
public theorem granville_zero_lower (f : Polynomial ℤ) (D : ℕ) (a q : ℤ) :
    0 ≤ log (rad (homEval f D a q).natAbs) := by
  exact log_nonneg (by exact_mod_cast (show 1 ≤ rad (homEval f D a q).natAbs from rad_pos _))

private theorem slope (r : ℕ) : ((r-2 : ℕ):ℝ) = max (r:ℝ) 2 - 2 := by
  rcases le_total 2 r with h|h
  · rw [max_eq_left (by exact_mod_cast h),Nat.cast_sub h]; norm_num
  · rw [max_eq_right (by exact_mod_cast h),Nat.sub_eq_zero_of_le h]; norm_num

/-- Every larger slope fails at arbitrarily high primitive nonzeros. -/
public theorem non_squarefree_granville_sharp_upper
    (f : Polynomial ℤ) (D : ℕ) (s : Polynomial ℤ) (r : ℕ) (hs : IsReducedSupport f D s r)
    (ε : ℝ) (he : 0 < ε) (M : ℝ) :
    ∃ a q : ℤ, IsCoprime a q ∧ homEval f D a q ≠ 0 ∧ M < H a q ∧
      log (rad (homEval f D a q).natAbs) < (max (r : ℝ) 2 - 2 + ε) * H a q := by
  have ⟨_,_,hp,hsep,hd,ht,_⟩ := hs
  obtain ⟨C,hC⟩ := support_good hp.ne_zero hd ht hsep
  let K := f.content.natAbs * C + 1
  obtain ⟨B,hB⟩ := exists_nat_gt (exp (max M (log K / ε)))
  obtain ⟨a,q,hc,hb,hv,hr⟩ := hC B
  obtain ⟨hn,hl⟩ := upper_rad hs hv
  have hb' := hB.trans (Nat.cast_lt.mpr hb)
  have hx := (exp_pos _).trans hb'
  have hh : H a q = log (box a q) := by simp [H,box]
  have hm := (lt_log_iff_exp_lt hx).mpr hb'
  refine ⟨a,q,hc,hn,by rw [hh]; exact (le_max_left _ _).trans_lt hm,?_⟩
  have he' := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hm)
  have hval : rad (homEval f D a q).natAbs ≤ K * box a q ^ (r-2) := by
    apply hl.trans
    unfold K
    rw [add_mul,mul_assoc]
    exact (Nat.mul_le_mul_left _ hr).trans (Nat.le_add_right _ _)
  have hk : 0 < (K:ℝ) := by unfold K; positivity
  have hh' := log_le_log (Nat.cast_pos.mpr (rad_pos _)) (Nat.cast_le (α := ℝ) |>.mpr hval)
  rw [Nat.cast_mul,Nat.cast_pow,log_mul hk.ne' (pow_ne_zero _ hx.ne'),log_pow,slope] at hh'
  rw [hh]
  linarith only [hh',he']

/-- The liminf, expressed as the least upper bound of eventual lower bounds. -/
public theorem exact_liminf_support_exponent
    (f : Polynomial ℤ) (D : ℕ) (s : Polynomial ℤ) (r : ℕ) (hs : IsReducedSupport f D s r) :
    IsLUB {t : ℝ | ∃ M : ℝ, ∀ a q : ℤ, IsCoprime a q → homEval f D a q ≠ 0 →
      M < H a q → t ≤ log (rad (homEval f D a q).natAbs) / H a q} (max (r : ℝ) 2 - 2) := by
  constructor
  · rintro t ⟨M,hM⟩
    by_contra! h
    obtain ⟨a,q,hc,hv,hh,hl⟩ :=
      non_squarefree_granville_sharp_upper f D s r hs _ (sub_pos.mpr h) (max M 0)
    rw [add_sub_cancel] at hl
    exact hl.not_ge ((le_div_iff₀ ((le_max_right _ _).trans_lt hh)).mp
      (hM a q hc hv ((le_max_left _ _).trans_lt hh)))
  · intro u hu
    by_cases hr : 3 ≤ r
    · rw [max_eq_left (show (2:ℝ) ≤ r by exact_mod_cast (show 2 ≤ r by omega))]
      by_contra! h
      let ε := min 1 (((r:ℝ)-2-u)/2)
      have he : 0 < ε := lt_min one_pos (by linarith)
      have hu' : u < (r:ℝ)-2-ε := by
        have : ε ≤ ((r:ℝ)-2-u)/2 := min_le_right _ _
        linarith
      obtain ⟨t,ht,ht'⟩ := exists_between hu'
      apply ht.not_ge
      apply hu
      let A := r * height s * granvilleCutoff r ⌈1 / ε⌉₊
      refine ⟨max 0 (A / ((r:ℝ)-2-ε-t)), fun a q hc hv hh => ?_⟩
      have hx := (div_lt_iff₀ (sub_pos.mpr ht')).mp ((le_max_right _ _).trans_lt hh)
      have hl := effective_non_squarefree_granville_lower f D s r hs hr ε he (min_le_left _ _) a q hc hv
      apply (le_div_iff₀ ((le_max_left _ _).trans_lt hh)).mpr
      unfold A at hx
      linarith only [hl,hx]
    · rw [max_eq_right (show (r:ℝ) ≤ 2 by exact_mod_cast (show r ≤ 2 by omega)),sub_self]
      exact hu ⟨0,fun a q _ _ hh => div_nonneg (granville_zero_lower f D a q) hh.le⟩

end EffectiveNonSquarefreeGranville
