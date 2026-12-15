/- Reading edition
Shows that relaxing the numerical bounds on step family data preserves the existence of a
witness with exactly the same graded family.
-/

module
public import P.Zeta.S.ShiftedProfileBlockWeights
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

open Classical

variable {w : ZeroEstimates.Setup2}

theorem exists_step_data_relax_same_family {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] {stepFamily : Φ × Fin (r + 1) → WeightSystem} {k₀ : ℤ} {D R o ν lo U δ δ₁ S Λ em : ℝ}
    (I : BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D R o ν lo U δ δ₁ S Λ em) {D' R' o' ν' U' δ' spread Λ' em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (hU : U' ≤ U) (hδ : δ ≤ δ') (hδ₁ : δ₁ ≤ spread)
    (hΛ : Λ ≤ Λ') (he : em ≤ em') :
    ∃ I' : BlockApproximationData w sc h η β r Φ q q₁ stepFamily k₀ D' R' o' ν' lo U' δ' spread S Λ' em', I'.y = I.y := by
  refine
    ⟨{ scaleBound2 := I.scaleBound2
       depthBound := I.depthBound
       componentBound := I.componentBound
       joinBound := I.joinBound
       y := I.y
       rat := TransferCertificate.pathApprox_mono I.rat hR hD ho
       norm_le_of_boundedBy := I.norm_le_of_boundedBy.trans hν
       abv := ?_
       upper := fun ζ₁ hζ => TransferCertificate.le_mono_error2 (I.upper ζ₁ hζ)
         (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
       mod := TransferCertificate.asympMonotone_mono I.mod hΛ he
       qBound2 := I.qBound2 }, rfl⟩
  intro Q _ hQ hAlphaBounds J
  exact TransferCertificate.le_mono_error2 (I.abv Q hQ (fun α => ⟨(hAlphaBounds α).1, (hAlphaBounds α).2.trans hU⟩) J)
    (mul_le_mul_of_nonneg_right hδ (Real.sqrt_nonneg _))

end ZetaTheory.DefectVanishesOn.BlockApproximation
