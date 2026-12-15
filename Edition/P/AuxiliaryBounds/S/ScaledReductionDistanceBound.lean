/- Reading edition
Assuming band approximants exist, bounds the distance between a scalar multiple of the
reduced model shift and the shift itself by fifty times the scale error.
-/

module
public import P.AuxiliaryBounds.G.GoodConfigurationDefinitions
public import P.AuxiliaryBounds.G.GoodPointShiftStability
public import P.AuxiliaryBounds.S.SphereCapTransvectionRenaming
public import P.AuxiliaryBounds.P.PrimePowerSetupIndependentLift
public import P.AuxiliaryBounds.C.ConfigurationBasicConsequences
public import P.AuxiliaryBounds.P.PositionwiseIntegerLiftCorrections
public import P.AuxiliaryBounds.F.FiltrationReductionOrthogonality

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.StepCancellation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem scaled_reduction_dist_le (hH : BandApproximantExists L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cardBound : ℝ) (σ : L ≃ₐ[ℚ] L) (p : Place2 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgNumbers : ν → ℕ) [∀ γ, NeZero (AlgNumbers γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (tolerance2 : ℝ) (Λ : w.StructuralData sc ν AlgNumbers a tolerance2)
      (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → SampleDomain → ResidueVector w.D ω),
      GoodConfiguration K AlgNumbers a Λ X pos ω W →
    ∀ (k : RenamingGroup) (expansion3 expansion6 : SignedDigitExpansion), (∀ γ, rename2 k (X γ) = transvectSelectedRows w X pos W γ) → (∀ α, rename2 k (W α) = W α) →
      expansion3.Is (fun o α => X (pos α) o) → expansion6.Is (fun o α => W α o) → expansion6.isLocalOffBlock (fun o γ => X γ o) →
      expansion3.isLocalOffBlock (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      dist (k • (w.restrictValue p (Λ.point2 X) ⊞₂ expansion6.top (w.A.res p.1.P))) (w.restrictValue p (Λ.point2 X) ⊞₂ expansion6.top (w.A.res p.1.P)) ≤ 50 * sc.e := by
  obtain ⟨c1, h1⟩ := PositionwiseLiftCorrection.exists_indep_digits_of_good_config (L := L)
  obtain ⟨c2, h2⟩ := PositionwiseLiftCorrection.coordinateVectors (L := L)
  obtain ⟨extraConstant, h3⟩ := PositionwiseLiftCorrection.exists_threshold_shift_approximation (L := L)
  refine ⟨c1 + c2 + extraConstant, ?_⟩
  intro c hc cF hcF w sc g cardBound σ p κ _ _ K ν _ _ AlgNumbers _ a tolerance2 Λ X pos ω _ W hG k expansion3 expansion6 hCancels hInW hBX hWMem _ _
  have hE := h1 c (by omega) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X pos ω W hG
  obtain ⟨hBounds, hCLogT, hlo, hUpper, hZNondeg, hcard⟩ := h2 c (by omega) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X pos ω W hG
  obtain ⟨hXs, hXAux, hpr, hfix⟩ := h3 c (by omega) cF hcF w sc g cardBound σ p κ K ν AlgNumbers a tolerance2 Λ X pos ω W hG
  have hTransformWEq : rename2 k (fun o α => W α o) = fun o α => W α o := by
    funext o α
    exact congrFun (hInW α) o
  have hindep : Indep (fun o γ => X γ o) (fun o α => W α o) :=
    Uniform2.linear_independent_of_cover (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.nondegeneratePair
  have hc0 : (Λ.point2 X).mean2 = 0 := (Λ.isGoodCombinedPoint_sum hXAux).1
  have hFixedEstimate := PositionwiseLiftCorrection.reduceFiltration_boxAdd_of_indep w p hfix hc0 hindep hUpper
  have hF : expansion6.top (w.A.res p.1.P) = partitionValue (w.A.res p.1.P) (fun o α => W α o) := hWMem.top
  rw [hF, ← hFixedEstimate]
  have hk : ∀ y : w.W.M.F, k • w.restrictValue p y = w.restrictValue p (k • y) := fun y => by
    rw [EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn]
    exact (LocalExpansionData.reduce_action (h := w.toLocalExpansionData) p k y).symm
  rw [hk]
  refine (LocalExpansionData.lipschitz_reduce (h := w.toLocalExpansionData) p _ _).trans ?_
  rw [smul_box2, smul_partitionElement k hUpper, hTransformWEq, TransvectionRenaming.smul_point_to_model_of_rename Λ X (transvectSelectedRows w X pos W) hXAux k hCancels]
  refine w.dist_shift_good_points_le hBounds hCLogT (fun i => (hG.contextCondition.1 i).1) (fun i m μ => (hG.contextCondition.1 i).2.2 m μ)
    (Λ.isGoodCombinedPoint_sum hXAux) (Λ.isGoodCombinedPoint_sum hXs) hUpper hZNondeg hcard (fun γ z => PositionwiseLiftCorrection.integerLiftAtPosition w pos γ z)
    (m := 1) one_pos (by exact_mod_cast hlo) (fun γ => hpr γ) hE

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.StepCancellation
