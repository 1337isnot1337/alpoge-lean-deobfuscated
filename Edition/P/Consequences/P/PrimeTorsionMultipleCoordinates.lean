/- Reading edition
Shows that nonzero multiples of a point of prime order at least five have nonzero
y-coordinates and derives the required x-coordinate condition for short Weierstrass
curves.
-/

module
public import P.Consequences.V.VeluIsogenyDifferentialIdentities
public import P.Consequences.T.TranslationInvariantDenominatorNonvanishing
public import P.Consequences.I.IsogenyXMapDifferentialEquation
public import P.Consequences.R.RationalFunctionVanishingByPoleExclusion
public import P.Consequences.V.VeluEquationDefectAtInfinity
public import P.Consequences.T.TorsionTranslateCoordinateSums

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

open Classical in
private theorem exists_affine_multiple_with_y_ne_zero {F : Type} [Field F] (W : WeierstrassCurve F)
    (p : ℕ) (T : W.toAffine.Point) (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0) (hp : p.Prime) (h5 : 5 ≤ p)
    (hT : addOrderOf T = p) (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
    ∃ (e s : F) (h : W.toAffine.Nonsingular e s), k • T = .some e s h ∧ s ≠ 0 := by
  obtain ⟨hkLower, hkp⟩ := Finset.mem_Ico.mp hk
  have hSmulTNe : ∀ m : ℕ, 0 < m → m < 2 * p → m ≠ p → m • T ≠ 0 := by
    intro m hm0 hm hmp h
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h
    rw [hT] at hd
    obtain ⟨c, hc⟩ := hd
    rcases c with _ | _ | c
    · omega
    · omega
    · nlinarith
  have hSmulKTNe : k • T ≠ 0 := hSmulTNe k (by omega) (by omega) (by omega)
  match hQ : k • T with
  | .zero => exact absurd hQ hSmulKTNe
  | .some e s h =>
    refine ⟨e, s, h, rfl, fun hs => ?_⟩
    have hneg : -(k • T) = k • T := by
      rw [hQ, Affine.Point.neg_some]
      congr 1
      simp [Affine.negY, h₁, h₃, hs]
    have h2 : (2 * k) • T = 0 := by
      rw [mul_comm, mul_nsmul, two_nsmul]
      nth_rewrite 1 [← hneg]
      exact neg_add_cancel _
    refine hSmulTNe (2 * k) (by omega) (by omega) (fun h2p => ?_) h2
    have hTwoCases := hp.eq_one_or_self_of_dvd 2 ⟨k, h2p.symm⟩
    omega

open Classical in
theorem torsion_multiple_x_condition : VeluIdentityForPrimeOrderPoint := by
  intro F _ _ W p T h₁ h₂ h₃ hΔ hp h5 hT
  rw [condition_iff_defect_eq_zero]
  refine differential_error_eq_zero _ _ _ _ (fun k hk => ?_) (velu_defect_num_degree_lt_denom _ _ _ _)
  obtain ⟨e, s, h, hQ, hs⟩ := exists_affine_multiple_with_y_ne_zero W p T h₁ h₃ hp h5 hT k hk
  have hx : (k • T).xRep 0 = e := by simp [hQ, Affine.Point.xRep_some]
  have hWeierstrassEq : s ^ 2 = e ^ 3 + W.a₄ * e + W.a₆ := by
    have h0 := h.1
    rw [Affine.equation_iff] at h0
    rw [h₁, h₂, h₃] at h0
    linear_combination h0
  rw [hx]
  exact translation_invariant_denominator_ne_zero F W.a₄ W.a₆ e s _ _ hWeierstrassEq hs (RatFunc.isCoprime_num_denom _)
    (velu_defect_num_degree_lt_denom _ _ _ _)
    (isogeny_translate_invariance W p T h₁ h₂ h₃ hT k hk e s h hQ)

end ArithmeticResults
