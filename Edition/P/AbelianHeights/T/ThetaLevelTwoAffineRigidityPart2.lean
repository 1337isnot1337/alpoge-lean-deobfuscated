/- Reading edition
Relates level-two theta functions to scaled theta values at 2w through a nonvanishing
exponential prefactor, and uses this to show that projectively equivalent level-two theta
maps differ by an affine change of variables.
-/

import P.Periods.L.LinearityOfMapsBetweenProjectiveEmbeddings
import P.Periods.L.LevelTwoThetaDifferentialCriterion
import P.AbelianHeights.T.ThetaCharacteristicNonvanishing
import P.AbelianHeights.T.ThetaModulusRecoveryStatementsPart2

noncomputable section

namespace ArithmeticCore.AbelianHeights2.ThetaNonvanishing3

open Complex Matrix Transcendence.K PeriodLatticeRealization

variable {g : ℕ} {ι : Type} [Fintype ι]

theorem projective_lattice_embedding_translate {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
    (h : IsProjectiveLatticeEmbedding f Λ) (w₀ : Fin g → ℂ) : IsProjectiveLatticeEmbedding (fun w => f (w + w₀)) Λ where
  differentiable := h.differentiable.comp (differentiable_id.add_const w₀)
  ne_zero z := h.ne_zero (z + w₀)
  hNondegenerate16 z t c e := by
    rw [fderiv_comp_add_right] at e
    exact h.hNondegenerate16 (z + w₀) t c e
  fibre z w := by
    rw [h.fibre (z + w₀) (w + w₀), add_sub_add_right_eq_sub]
  compact := by
    obtain ⟨K, hK, hc⟩ := h.compact
    refine ⟨(fun x => x - w₀) '' K, hK.image (continuous_id.sub continuous_const), fun z => ?_⟩
    obtain ⟨w, hw, hm⟩ := hc (z + w₀)
    refine ⟨w - w₀, ⟨w, hw, rfl⟩, ?_⟩
    rwa [show z - (w - w₀) = z + w₀ - w by abel]

private def levelTwoPhase (c : ThetaCharacteristic g 2) : ℂ :=
  ex (-(charFirstVector 2 c ⬝ᵥ charSecondVector 2 c))

private theorem level_two_prefactor_ne_zero (c : ThetaCharacteristic g 2) : levelTwoPhase c ≠ 0 :=
  ex_ne_zero2 _

private theorem theta_level_two_eq_prefactor_mul {Ω : Matrix (Fin g) (Fin g) ℂ} (hPos22 : Ω.IsSymm) (w : Fin g → ℂ)
    (c : ThetaCharacteristic g 2) :
    thetaLevel 2 Ω w c = levelTwoPhase c * thetaVector 2 Ω ((2 : ℂ) • w) c := by
  rw [theta_level_eq_ex_mul_theta_series hPos22 w c]
  simp [levelTwoPhase, thetaVector]

private theorem theta_level_two_proportional_iff {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} (hPos22 : Ω.IsSymm)
    (hSymm15 : Ω'.IsSymm) (w w' : Fin g → ℂ) (a : ℂ) :
    thetaLevel 2 Ω w = a • thetaLevel 2 Ω' w' ↔
      thetaVector 2 Ω ((2 : ℂ) • w) = a • thetaVector 2 Ω' ((2 : ℂ) • w') := by
  constructor <;> intro e <;> funext c <;> have e' := congrFun e c <;>
    simp only [Pi.smul_apply, smul_eq_mul, theta_level_two_eq_prefactor_mul hPos22, theta_level_two_eq_prefactor_mul hSymm15] at e' ⊢
  · exact mul_left_cancel₀ (level_two_prefactor_ne_zero c) (by rw [e']; ring)
  · rw [e']; ring

theorem theta_level_two_equiv_affine : ProjectiveEqualityIsAffine := by
  intro g τ τ' hτ hτ' hTau
  have h : CellAssignment τ := hτ
  have h' : CellAssignment τ' := hτ'
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  have k : ∀ w, ∃ w', ∃ a : ℂ, thetaLevel 2 τ w = a • thetaLevel 2 τ' w' := by
    intro w
    obtain ⟨z', κ, hκ, e⟩ := hTau ((2 : ℂ) • w)
    refine ⟨(2 : ℂ)⁻¹ • z', κ⁻¹, (theta_level_two_proportional_iff h.1 h'.1 _ _ _).2 ?_⟩
    rw [smul_inv_smul₀ two, e, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  obtain ⟨w₀, a₀, e₀⟩ := k 0
  have emb' := projective_lattice_embedding_translate (theta_level_two_lattice_property h') w₀
  have k' : ∀ w, ∃ w', ∃ a : ℂ, thetaLevel 2 τ w = a • (fun v => thetaLevel 2 τ' (v + w₀)) w' := by
    intro w
    obtain ⟨w', a, e⟩ := k w
    exact ⟨w' - w₀, a, by simpa using e⟩
  obtain ⟨T, -, hT⟩ := (theta_level_two_lattice_property h).exists_linear_period_map emb' k' ⟨a₀, by simpa using e₀⟩
  refine ⟨LinearMap.toMatrix' T.toLinearMap, (2 : ℂ) • w₀, fun z => ?_⟩
  obtain ⟨a, e⟩ := hT ((2 : ℂ)⁻¹ • z)
  have e2 := (theta_level_two_proportional_iff h.1 h'.1 _ _ a).1 e
  rw [smul_inv_smul₀ two, smul_add, ← map_smul, smul_inv_smul₀ two] at e2
  have ha : a ≠ 0 := by
    rintro rfl
    exact (theta_level_two_lattice_property h).ne_zero _ (by rw [e, zero_smul])
  refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
  rw [LinearMap.toMatrix'_mulVec, e2, smul_smul, inv_mul_cancel₀ ha, one_smul]
  rfl

end ArithmeticCore.AbelianHeights2.ThetaNonvanishing3
