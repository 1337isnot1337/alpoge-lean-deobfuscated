/- Reading edition
Packages the prerequisite and auxiliary estimates as structures and combines them with
theta height bounds and discriminant control to derive the conductor height bound and
model height bound.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2
open FaltingsHeightBounds
open scoped Nat

structure CountingPrerequisites : Prop where
  auxiliaryValue2 : gaussValuationExists
  localChart : projectiveCoordNormalization
  form : formInScalarMultiple
  atlas3 : derivationDenominatorBound
  cover : valuationChartCover
  span : regularFormChartExpansion
  level : levelStructureFieldBound
  baseRing : TorsionFieldInstance
  field : thetaModelOfPeriodMatrix
  model : baseChangeModel
  discriminant : DiscriminantBoundInstance
  relations : ThetaIdealDefinedOverField

structure AuxiliaryParameterEstimates : Prop where
  separated5 : neronLocalRingContained
  proper : properLocalRingDominated
  localSectionsAt : localRingsAreSmooth
  galoisAction3 : formIntegralFromValuationRings
  equivariant_lift_exists : neronConductorAssembly
  up : chartBaseChangeStable
  semistable_unramified_extension : chartOfGaussValuation
  series2 : SmoothFrameFromGaussValuation
  taylor : chartImpliesDerivationChart
  degree22 : derivationChartImpliesScaled
  dimension4 : thetaBoundAssembly
  degree : heightBoundOfLocalArchBounds
  down : formHeightBaseChangeInvariant
  period3 : formNonzeroAssembly
  theta : thetaHeightAssembly
  smooth : finalBoundAssembly
  top : neronHeightTransfer

theorem thetaModelHeightBound.mono {M₀ : ℕ → ℕ} {C C' : ℕ → ℕ → ℝ} (h : thetaModelHeightBound M₀ C)
    (le : ∀ g M, C g M ≤ C' g M) : thetaModelHeightBound M₀ C' :=
  fun g => ⟨(h g).1, fun M hM hd τ hτ L _ _ i y hy hζ hr F _ _ ρ hρ m hm hc => by
  obtain ⟨L₁, _, _, a, H⟩ := (h g).2 M hM hd τ hτ L i y hy hζ hr F ρ hρ m hm hc
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, h₀, h₁, h₂⟩ := H L' K' b hb
  exact ⟨I, h₀, h₁, h₂.trans (by linarith [le g M])⟩⟩

theorem conductorHeightBound.mono {C C' : ℕ → ℕ → ℕ → ℕ} (h : conductorHeightBound C) (le : ∀ g n d, C g n d ≤ C' g n d) :
    conductorHeightBound C' := fun n K _ A hA S hS m hm => by
  obtain ⟨L₁, _, _, a, H⟩ := h n K A hA S hS m hm
  refine ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => ?_⟩
  obtain ⟨I, h₀, h₁, h₂⟩ := H L' K' b hb
  exact ⟨I, h₀, h₁, h₂.trans (add_le_add le_rfl (Nat.cast_le.2 (le _ _ _)))⟩

theorem cases_of_input_bound (K : CountingPrerequisites) (S : AuxiliaryParameterEstimates) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} (hθ : VectorFiltrationSystem.thetaHeightDiscriminantBound2 M₁ C₁)
    {L : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hI : HasThetaModelData L N δ b)
    (hA : ∀ (g M : ℕ) (hM : 0 < M), L g ∣ M → AlgebraicElementsAreRational g M hM) {C₂ : ℕ → ℕ → ℕ}
    (hC : ∀ g M, Real.log (N g M * (δ g M)! ^ (6 * g) : ℕ) - Real.log ((2 * Real.pi) ^ g * √(b g M)) ≤ C₂ g M)
    {C : ℕ → ℕ → ℕ → ℕ} (le : ∀ g n d, degreeBound21 M₁ (fun g => L g * L g) C₁ C₂ g n d ≤ C g n d) :
    MultipliersEqSmoothOfNeronOrProper ∧ conductorHeightBound C ∧ modelHeightBound C :=
  have equivariant_lift_exists := S.equivariant_lift_exists S.separated5 S.proper S.localSectionsAt S.galoisAction3
  have smooth := S.smooth S.down (S.period3 K.cover K.span K.level K.field K.model S.down) K.baseRing K.field
    K.model K.discriminant K.relations _ _ _ _ hθ ((S.theta (S.dimension4 K.auxiliaryValue2 K.localChart K.form S.semistable_unramified_extension S.up
      (S.series2 K.auxiliaryValue2 S.semistable_unramified_extension) (S.degree22 K.atlas3 (S.taylor S.semistable_unramified_extension))) S.degree S.down L L N δ b hI
        (fun g => (hI g).1) hA).mono hC)
  ⟨equivariant_lift_exists, smooth.mono le, S.top equivariant_lift_exists _ (smooth.mono le)⟩

end ArithmeticCore.AbelianHeights2.Neron2
