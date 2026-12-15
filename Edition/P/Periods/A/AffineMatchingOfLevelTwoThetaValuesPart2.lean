/- Reading edition
Relates matching at doubled arguments to proportional level-two theta vectors and obtains
a single affine map realizing pointwise matches.
-/

import P.Periods.T.ThetaSeriesRatiosSeparatePoints
import P.Periods.L.LinearityOfMapsBetweenProjectiveEmbeddings
import P.Periods.L.LevelTwoThetaDifferentialCriterion
import P.AdditionalResults.N.NineModuleCoreAggregatorPart2

namespace PeriodLatticeRealization

open Transcendence.K Matrix ArithmeticCore.AbelianHeights2 MvPolynomial

variable {g : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem IsProjectiveLatticeEmbedding.shift (h : IsProjectiveLatticeEmbedding f Λ) (v : Fin g → ℂ) : IsProjectiveLatticeEmbedding (fun z => f (z + v)) Λ := by
  obtain ⟨K, hK, cover⟩ := h.compact
  refine ⟨h.differentiable.comp (differentiable_id.add_const v), fun _ => h.ne_zero _, fun z t c e => ?_,
    fun z w => by rw [h.fibre, add_sub_add_right_eq_sub], K, hK, cover⟩
  rw [fderiv_comp_add_right] at e
  exact h.hNondegenerate16 _ _ _ e

private theorem exists_scalar_theta_level_two_double (h : CellAssignment Ω) (w : Fin g → ℂ) : ∃ d : ℂ, d ≠ 0 ∧ ∀ b : LayeredIndex (Fin g) 2,
    thetaVector 2 Ω ((2 : ℂ) • w) b = d * thetaCharacteristicPhase b * thetaLevel 2 Ω w b := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  obtain ⟨a, rfl⟩ := P.surjective w
  obtain ⟨c, c₀, hc⟩ := exists_scale_theta_level_two h a
  obtain ⟨d, d₀, hd⟩ := exists_common_theta_series_factor (M := 2) h ((2 : ℝ) • a)
  refine ⟨d * c, mul_ne_zero d₀ c₀, fun b => ?_⟩
  have e := hd b
  rw [periodMap_smul, Complex.ofReal_ofNat, hc, Pi.smul_apply, smul_eq_mul] at e
  rw [hP, thetaVector, e]
  ring

private theorem match_double_iff_theta_proportional (h : CellAssignment Ω) (h' : CellAssignment Ω') (w w' : Fin g → ℂ) :
    ProjectivelyEqualThetaVectors 2 Ω Ω' ((2 : ℂ) • w) ((2 : ℂ) • w') ↔ ∃ a : ℂ, thetaLevel 2 Ω w = a • thetaLevel 2 Ω' w' := by
  obtain ⟨d, d₀, hd⟩ := exists_scalar_theta_level_two_double h w
  obtain ⟨d', d₁, hd'⟩ := exists_scalar_theta_level_two_double h' w'
  constructor
  · rintro ⟨κ, hKappa, e⟩
    refine ⟨d' / (κ * d), funext fun b => ?_⟩
    have e₁ := congrFun e b
    have n : thetaCharacteristicPhase b ≠ 0 := ex_ne_zero2 _
    rw [Pi.smul_apply, hd, hd', smul_eq_mul] at e₁
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hKappa d₀)]
    exact mul_left_cancel₀ n (by linear_combination -e₁)
  · rintro ⟨a, e⟩
    have a₀ : a ≠ 0 := fun o => (theta_level_two_lattice_property h).ne_zero w (by rw [e, o, zero_smul])
    refine ⟨d' / (d * a), div_ne_zero d₁ (mul_ne_zero d₀ a₀), funext fun b => ?_⟩
    rw [Pi.smul_apply, hd, hd', e, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp

theorem theta_level_two_equiv_affine : ProjectiveEqualityIsAffine := by
  intro g Ω Ω' h h' k
  have hTwoSmul (z : Fin g → ℂ) : (2 : ℂ) • (2 : ℂ)⁻¹ • z = z := smul_inv_smul₀ two_ne_zero z
  have k₁ (w) : ∃ w', ∃ a : ℂ, thetaLevel 2 Ω w = a • thetaLevel 2 Ω' w' := by
    obtain ⟨z', e⟩ := k ((2 : ℂ) • w)
    exact ⟨_, (match_double_iff_theta_proportional h h' w _).1 (hTwoSmul z' ▸ e)⟩
  obtain ⟨v, hvSpec⟩ := k₁ 0
  obtain ⟨T, -, hT⟩ := (theta_level_two_lattice_property h).exists_linear_period_map ((theta_level_two_lattice_property h').shift v)
    (fun w => by
      obtain ⟨w', e⟩ := k₁ w
      exact ⟨w' - v, by rwa [sub_add_cancel]⟩) (by rwa [zero_add])
  refine ⟨LinearMap.toMatrix' T.toLinearMap, (2 : ℂ) • v, fun z => ?_⟩
  have e := (match_double_iff_theta_proportional h h' _ _).2 (hT ((2 : ℂ)⁻¹ • z))
  rwa [smul_add, map_smul, hTwoSmul, hTwoSmul, ← LinearEquiv.coe_toLinearMap, ← LinearMap.toMatrix'_mulVec] at e

end PeriodLatticeRealization
