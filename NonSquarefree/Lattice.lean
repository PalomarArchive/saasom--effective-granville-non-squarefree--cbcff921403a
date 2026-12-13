module
public import NonSquarefree.Geometry
import NonSquarefree.Lift
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic

/-! A short vector in the kernel of a lifted linear form. We keep its
content on the linear congruence, losing just one factor of the gcd. -/

namespace EffectiveNonSquarefreeGranville
open Polynomial

private theorem short (t : ℤ) {T : ℕ} (ht : 0 < T) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ box x y ≤ T ∧ ((T^2:ℕ):ℤ) ∣ x-y*t := by
  let : NeZero (T^2) := ⟨(pow_pos ht 2).ne'⟩
  let F : Fin (T+1) × Fin (T+1) → ZMod (T^2) :=
    fun z => z.1.val - z.2.val * (t : ZMod (T^2))
  obtain ⟨u,v,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, sq]; gcongr <;> omega)
  have hb (i j : Fin (T+1)) : ((i.val:ℤ)-j.val).natAbs ≤ T := by omega
  refine ⟨(u.1.val:ℤ)-v.1.val,(u.2.val:ℤ)-v.2.val, ?_,max_le (hb _ _) (hb _ _),?_⟩
  · by_contra! h
    apply hne
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  unfold F at he
  linear_combination he

variable {g s : ℤ[X]} {r : ℕ}

private theorem transfer {t a q m c : ℤ} (h : m ∣ g.eval t)
    (hlin : m ∣ a*c-q*c*t) : m ∣ aff g a q * c := by
  have hh := sub_dvd_eval_sub a (q*t) (g.scaleRoots q)
  rw [scaleRoots_eval_mul] at hh
  have hc : m ∣ (a-q*t)*c := by rw [show (a-q*t)*c = a*c-q*c*t by ring]; exact hlin
  have hdv := hc.trans (mul_dvd_mul_right hh c)
  rw [sub_mul] at hdv
  exact (dvd_sub_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _)).mp hdv

private theorem aff_ne (hg : g ≠ 0)
    (hr : ∀ x : ℚ, ¬(g.map (Int.castRingHom ℚ)).IsRoot x)
    {a q : ℤ} (hc : IsCoprime a q) : aff g a q ≠ 0 := by
  by_cases hq : q = 0
  · subst q
    have ha : a ≠ 0 := by intro h; rw [Int.isCoprime_iff_gcd_eq_one] at hc; simp [h] at hc
    rw [aff,scaleRoots_zero,smul_eq_C_mul,eval_mul,eval_C,eval_pow,eval_X]
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hg) (pow_ne_zero _ ha)
  have h := mt (hom_rat (le_refl g.natDegree) a hq).mp (hr _)
  rwa [hom_aff le_rfl, Nat.sub_self, pow_zero, one_mul] at h

public theorem nonsplit_good (hs : s ≠ 0) (hd : s.natDegree ≤ r) (hr : 2 ≤ r)
    (hsep : (s.map (Int.castRingHom ℚ)).Separable) (hg : 0 < g.natDegree)
    (hdv : g ∣ s) (hroot : ∀ x : ℚ, ¬(g.map (Int.castRingHom ℚ)).IsRoot x) :
    Good s r := by
  have hn := ne_zero_of_dvd_ne_zero hs hdv
  have h0 : g.eval 0 ≠ 0 := by
    intro he
    apply hroot 0
    rw [IsRoot.def, eval_map]
    simpa [coeff_zero_eq_eval_zero] using he
  obtain ⟨p,hp,hl⟩ := lifts hg h0 (hsep.of_dvd (Polynomial.map_dvd _ hdv))
  refine good_of_saving hs hd p (fun B => ?_)
  let n := mass g * B ^ g.natDegree
  let T := p^n
  have ht : mass g * B ^ g.natDegree < T := Nat.lt_pow_self hp.one_lt
  have ht' : 0 < T := Nat.zero_lt_of_lt ht
  obtain ⟨t,hval⟩ := hl (n*2)
  rw [pow_mul,← Nat.cast_pow,← Nat.cast_pow] at hval
  obtain ⟨x,y,hxy,hb,hm⟩ := short t ht'
  obtain ⟨c,a,q,hc,hcop,hx,hy,hbox⟩ := primitive hxy
  rw [hx,hy] at hm
  have htfr := transfer hval hm
  rw [Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast] at htfr
  rw [hbox] at hb
  have hpos : 0 < box a q := by
    unfold box
    rcases hxy with h|h
    · rw [hx] at h
      exact (Int.natAbs_pos.mpr (left_ne_zero_of_mul h)).trans_le (le_max_left _ _)
    · rw [hy] at h
      exact (Int.natAbs_pos.mpr (left_ne_zero_of_mul h)).trans_le (le_max_right _ _)
  have hcT := (Nat.le_mul_of_pos_left c hpos).trans hb
  have hlarge : B < box a q := by
    by_contra! hsmall
    have hsize := size (le_refl g.natDegree) a q
    rw [hom_aff le_rfl, Nat.sub_self, pow_zero, one_mul] at hsize
    have hlt := lt_of_le_of_lt (hsize.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsmall _))) ht
    have hle := Nat.le_of_dvd
      (Nat.mul_pos (Int.natAbs_pos.mpr (aff_ne hn hroot hcop)) hc) htfr
    rw [sq] at hle
    exact (Nat.mul_lt_mul_of_pos_right hlt hc).not_ge
      ((Nat.mul_le_mul_left T hcT).trans hle)
  refine ⟨a,q,T^2,c,hcop,hlarge,hc,?_,?_,?_⟩
  · rw [hom_aff hd]
    exact htfr.trans (mul_dvd_mul_right (Int.natAbs_dvd_natAbs.mpr
      (dvd_mul_of_dvd_right (aff_dvd hdv hs a q) _)) c)
  · exact (rad_pow _ _).trans ((rad_pow _ _).trans (rad_le hp.ne_zero))
  · rw [min_eq_right hr]
    calc
      _ ≤ box a q ^ 2 * c^2 := Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.le_mul_of_pos_left c hc)
      _ = (box a q * c)^2 := (mul_pow _ _ _).symm
      _ ≤ T^2 := Nat.pow_le_pow_left hb _
      _ ≤ _ := Nat.le_mul_of_pos_left _ hp.pos

end EffectiveNonSquarefreeGranville
