module
public import NonSquarefree.Geometry
import NonSquarefree.Split
import NonSquarefree.Lattice
import NonSquarefree.Lift

/-! Select independent rational zeros or a positive-degree factor with
no rational zeros. A simple zero at infinity counts as a direction. -/

namespace EffectiveNonSquarefreeGranville
open Polynomial
variable {s : ℤ[X]} {r : ℕ}

private theorem integral_factor {p : ℚ[X]} (hd : 0 < p.natDegree)
    (hp : p ∣ s.map (Int.castRingHom ℚ)) (hr : ∀ y : ℚ, ¬p.IsRoot y) :
    ∃ g : ℤ[X], 0 < g.natDegree ∧ g ∣ s ∧ ∀ y : ℚ, ¬(g.map (Int.castRingHom ℚ)).IsRoot y := by
  obtain ⟨u,b,hb,hu⟩ := clear p
  have hb' : (b:ℚ) ≠ 0 := by exact_mod_cast hb
  have hinj : Function.Injective (Int.castRingHom ℚ) := Int.cast_injective
  refine ⟨u.primPart,?_,?_,?_⟩
  · rw [natDegree_primPart, ← natDegree_map_eq_of_injective hinj, hu,
      natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hb') p]
    exact hd
  · apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ u.isPrimitive_primPart).mpr
    refine (Polynomial.map_dvd _ u.primPart_dvd).trans ?_
    rw [hu]
    obtain ⟨q,hq⟩ := hp
    rw [hq, mul_comm (C _)]
    exact mul_dvd_mul_left _ (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hb')).dvd
  · intro y hy
    have hh := hy.dvd (Polynomial.map_dvd _ u.primPart_dvd)
    rw [hu,IsRoot.def,eval_mul,eval_C] at hh
    exact hr y ((mul_eq_zero.mp hh).resolve_left hb')

private theorem finite_zero (hd : s.natDegree ≤ r) {x : ℚ}
    (hx : (s.map (Int.castRingHom ℚ)).IsRoot x) :
    homEval s r x.num x.den = 0 := by
  rw [hom_rat hd _ (by exact_mod_cast x.den_ne_zero), Int.cast_natCast, Rat.num_div_den]
  exact hx

private theorem independent {x y : ℚ} (h : x ≠ y) :
    x.num*(y.den:ℤ) - (x.den:ℤ)*y.num ≠ 0 := by
  intro he
  apply h
  calc
    x = (x.num:ℚ) / x.den := (Rat.num_div_den x).symm
    _ = (y.num:ℚ) / y.den := by
      rw [div_eq_div_iff (by exact_mod_cast x.den_ne_zero) (by exact_mod_cast y.den_ne_zero),
          mul_comm (y.num:ℚ)]
      exact_mod_cast sub_eq_zero.mp he
    _ = y := Rat.num_div_den y

public theorem support_good (hs : s ≠ 0) (hd : s.natDegree ≤ r) (ht : r ≤ s.natDegree+1)
    (hsep : (s.map (Int.castRingHom ℚ)).Separable) : Good s r := by
  have hm : (s.map (Int.castRingHom ℚ)).natDegree = s.natDegree :=
    natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) s
  have hn := hsep.ne_zero
  have hinf (h : s.natDegree < r) : homEval s r 1 0 = 0 := by
    rw [hom_aff hd, zero_pow (by omega : r - s.natDegree ≠ 0), zero_mul]
  by_cases hex : ∃ x : ℚ, (s.map (Int.castRingHom ℚ)).IsRoot x
  · obtain ⟨x,hx⟩ := hex
    have hz := finite_zero hd hx
    by_cases h : r < 2 ∨ s.natDegree < r
    · refine split_good hs hd x.num x.den 1 0 (by simp [x.den_ne_zero]) (fun _ => hz)
        (fun _ => hinf (by omega))
    obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr hx
    have hdv : p ∣ s.map (Int.castRingHom ℚ) := dvd_of_mul_left_eq _ hp.symm
    rw [hp] at hsep hn hm
    rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),natDegree_X_sub_C] at hm
    by_cases hy : ∃ y : ℚ, p.IsRoot y
    · obtain ⟨y,hy⟩ := hy
      have hne : x ≠ y := by
        intro he
        subst y
        have hh := (hsep.isCoprime.map (evalRingHom x)).ne_zero_or_ne_zero
        simp [IsRoot.def.mp hy] at hh
      exact split_good hs hd _ _ _ _ (independent hne) (fun _ => hz)
        (fun _ => finite_zero hd (hy.dvd hdv))
    · obtain ⟨g,hg,hgs,hgr⟩ := integral_factor (show 0 < p.natDegree by omega) hdv
        (not_exists.mp hy)
      exact nonsplit_good hs hd (by omega) (hp.symm ▸ hsep) hg hgs hgr
  · by_cases h : s.natDegree = 0
    · exact split_good hs hd 1 0 0 1 (by decide) (fun _ => hinf (by omega)) (fun _ => by omega)
    have hl : s.natDegree ≠ 1 := by
      intro h1
      exact hex (exists_root_of_degree_eq_one (by rw [degree_eq_natDegree hn,hm,h1]; norm_num))
    exact nonsplit_good hs hd (by omega) hsep (by omega : 0 < s.natDegree)
      dvd_rfl (not_exists.mp hex)

end EffectiveNonSquarefreeGranville
