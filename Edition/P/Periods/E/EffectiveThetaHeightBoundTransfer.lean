/- Reading edition
Combines computable degree and discriminant estimates with theta height bounds to obtain
effective bounds for enlarged period realizations and prescribed period matrices.
-/

import P.AdditionalResults.U.UniformResidueFieldBounds
import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.A.AbelianModelPeriodPresentation
import P.AdditionalResults.E.EightfoldUniformizationWithRetraction
import P.Periods.P.PeriodRealizationHeightBoundPredicates

namespace PeriodLatticeRealization

open FieldOfDefinitionBounds NumberField Module Real AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.stepFiber Jacobian2

def degreeDiscriminantBound (n : ℕ) : ℕ := torsionFieldDegreeBound n + selfPowerBound (torsionFieldDegreeBound n)

theorem degree_discriminant_bound_computable : Computable degreeDiscriminantBound := by
  have hc : Computable torsionFieldDegreeBound := by
    unfold torsionFieldDegreeBound
    fun_prop
  exact Primrec.nat_add.to_comp.comp hc (computable_selfPowerBound.comp hc)

theorem ThetaHeightBound2.le {g M n B : ℕ} {C : ℕ → ℕ} (h : ThetaHeightBound2 g M C) (hB : ∀ k ≤ degreeDiscriminantBound n, C k ≤ B) {L : ComplexSubfield}
    [NumberField L] (y : AlgebraicThetaPoint g M L) (deg : finrank ℚ L ≤ torsionFieldDegreeBound n) {s : ℝ} {a : ℤ} (hs : 0 ≤ s)
    (additional_joint_input_proof : log |(discr L : ℝ)| ≤ selfPowerBound (torsionFieldDegreeBound n) * (s + log |(a : ℝ)| + 1)) :
    Height.logHeight y.y ≤ (degreeDiscriminantBound n * B : ℕ) * (s + log |(a : ℝ)| + 1) := by
  have hD (a : ℤ) : 0 ≤ log |(a : ℝ)| := log_abs (a : ℝ) ▸ log_intCast_nonneg a
  have h1 : (1 : ℝ) ≤ torsionFieldDegreeBound n := Nat.one_le_cast.2 (finrank_pos.trans_le deg)
  rw [Nat.cast_mul, mul_comm _ (B : ℝ), mul_assoc, degreeDiscriminantBound, Nat.cast_add]
  exact (h L y).trans (mul_le_mul (Nat.cast_le.2 (hB _ (deg.trans le_self_add)))
    (by nlinarith [mul_nonneg (torsionFieldDegreeBound n).cast_nonneg (add_nonneg hs (hD a))]) (add_nonneg zero_le_one (hD _))
    B.cast_nonneg)

theorem effective_enlarged_height_transfer : EffectiveEnlargedHeightTransfer := by
  refine ⟨_, degree_discriminant_bound_computable, ?_⟩
  rintro _ M d B C hM hNormOne10 h hB K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : AlgNumbers →+* ℂ, e.comp (algebraMap K AlgNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨_, _, X, ρ, k⟩ := exists_ab_presentation (g := AbelianVarietyGalois.dim A) (model5 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hFactor1, hFactor2, hFactor3⟩ := exists_triangular_factorization (n := Fin (8 * AbelianVarietyGalois.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := uniformization_of_period_retraction k z.sg z₂ z₃ hFactor2 hFactor1 hFactor3 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, additional_joint_input_proof⟩ := exists_bounded_field_of_residues (n := AbelianVarietyGalois.dim A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) hNormOne10 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by positivity) additional_joint_input_proof⟩

theorem effective_fixed_period_transfer : EffectiveFixedPeriodTransfer := by
  refine ⟨_, degree_discriminant_bound_computable, ?_⟩
  rintro _ M d m B C hM hNormOne10 hm h hB K _ A S σ U t u Ω N hK rfl good x hx hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := period_data_of_normalized_exp (A := model5 A) (g := AbelianVarietyGalois.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ hx hN hm ker exp
  obtain ⟨L, _, y, e, deg, additional_joint_input_proof⟩ := exists_bounded_field_of_residues (n := AbelianVarietyGalois.dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) hNormOne10 good (b.toLevelStructure hm q) (by omega) hm (by omega) fun _ => b.hasCompatibleGaloisLift hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) additional_joint_input_proof⟩

end PeriodLatticeRealization
