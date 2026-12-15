/- Reading edition
Proves how field automorphisms transform theta values at related points and uses a
logarithmic Jacobian input to establish a further structural statement.
-/

import P.PureShimura.Z.ZilberPinkReductionStatementsPart2
import P.PureShimura.I.InverseGaloisMatchingProperties

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.ThetaGaloisAction
open Matrix
open scoped IntermediateField

theorem theta_values_galois_transform : GaloisConjugationStatement := by
  intro D C ζ z σ c₀ x h x' h' n0 s e
  obtain ⟨⟨x₁, u, m, hWitnessSpec⟩, k⟩ := (C.ex 3 σ three_pos dvd_rfl (IntermediateField.adjoin_induction ℚ
    (p := fun a _ => σ a = a) (fun a (h : a = ζ) => h ▸ s) (fun a => map_ratCast σ a) (fun a b _ _ p q => by rw [map_add, p, q])
    (fun a _ p => by rw [map_inv₀, p]) (fun a b _ _ p q => by rw [map_mul, p, q]) z.2)).imp_left (· x h)
  obtain ⟨-, h₁, t, t0, ht⟩ := k x x₁ u m hWitnessSpec
  simp only [Siegel2.F.embed2, map_div₀] at e
  have n1 := (map_ne_zero σ).2 n0
  have hThetaNeZero : C.θ 3 x' c₀ ≠ 0 := fun q => one_ne_zero ((div_self n1).symm.trans ((e c₀).trans (by rw [q, div_zero])))
  obtain ⟨γ, g, rfl⟩ := ((C.base 3 three_pos dvd_rfl).1.sep x₁ h₁ x' h').1 ⟨C.θ 3 x' c₀ / σ (C.θ 3 x c₀) / t,
    div_ne_zero (div_ne_zero hThetaNeZero n1) t0, funext fun c => by
      rw [ht, smul_smul, div_mul_cancel₀ _ t0, Pi.smul_apply, smul_eq_mul, div_mul_comm, e c, div_mul_cancel₀ _ hThetaNeZero]⟩
  exact ⟨_, ((LinearGroup.inverse_matching_holds D (LinearGroup.correspondenceOfDatum C) σ x x₁ u m).2.2.1 γ g).1⟩

theorem zero_add_shift_eq_mixed_add_zero (hBounds18 : ThetaRatioExponentialBounds) : growthProp := by
  intro D C
  have b := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨𝒞, f, h, -⟩ := b.low
  choose K K0 hK using hBounds18 D _ _ _ b
  obtain ⟨c, hc⟩ := (f.image fun a => K a * (1 + K a)).bddAbove
  refine ⟨c, fun y m Y hYCondition e => ?_⟩
  obtain ⟨γ, g, a, ha, s⟩ := h y m
  obtain ⟨t, t0, ht⟩ := (b.sep y m _ s.choose_spec.2.choose_spec.2.1).2 ⟨γ, g, rfl⟩
  have k := (hK a _ s).2
  simp only [thetaMonomialSum, ht, Pi.smul_apply, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 t0)] at k
  have p := K0 a
  have l := Real.exp_le_exp.1 ((e.trans (k.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) (Real.exp_pos _).le))).trans_eq (Real.exp_add _ _).symm)
  refine ⟨γ, g, ((div_le_iff₀' p).1 (show _ ≤ (1 + K a) * (1 + Y) by nlinarith [mul_nonneg p.le hYCondition])).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc ⟨a, ha, rfl⟩) (by linarith)

end PureShimura2.H.ThetaGaloisAction
