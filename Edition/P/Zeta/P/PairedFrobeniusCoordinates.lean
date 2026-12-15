/- Reading edition
Defines the second iterated Frobenius coordinate and establishes common preimages, finite
degrees, degree scaling, norm preservation and local pairing identities for both
coordinates.
-/

module
public import P.Zeta.C.CapDataComparisonPair
public import P.ZeroEstimates.I.IteratedFrobeniusFiltrationIdentities
import P.ZeroEstimates.P.PrimeFrobeniusFiltrationIteration

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CapDataPair

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p} (Q : CapDataPair w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)

def frobeniusIteratedFiltration : ProjectiveFiltration (primeFrobeniusData p.1.P) S.R := (ProjectiveFiltration.iterateFrobenius2 (Λ := primeFrobeniusData p.1.P) (M := S.R))^[Q.b] Q.D.projectiveFiltration

def secondIteratedCoord : ProjectiveFiltration (primeFrobeniusData p.1.P) S.R := (ProjectiveFiltration.iterateFrobenius2 (Λ := primeFrobeniusData p.1.P) (M := S.R))^[Q.b'] Q.E.projectiveFiltration

theorem exists_common_frobenius_preimage (v : C) : ∃ s : algClosureZMod p.1.P,
    (primeFrobeniusData p.1.P).up Q.b (s : OnePoint (algClosureZMod p.1.P)) = Q.D.point2 v ∧
      (primeFrobeniusData p.1.P).up Q.b' (s : OnePoint (algClosureZMod p.1.P)) = Q.E.point2 v := by
  obtain ⟨s, h1, h2⟩ := Q.node (Q.D.ul v)
  refine ⟨s, ?_, ?_⟩
  · rw [ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.up_pointToModel_eq, h1]
    rfl
  · rw [ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.up_pointToModel_eq, h2]
    show _ = ((p.1.ι (Q.E.transfer16.τ • Q.E.ul v) : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P))
    rw [Q.hCoeffEq23]

theorem iterated_coords_have_finite_degree : Q.frobeniusIteratedFiltration.HasFiniteDegree2 ∧ Q.secondIteratedCoord.HasFiniteDegree2 := by
  exact ⟨ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.hasFiniteDegree _ Q.D.hasFiniteDegree, ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.hasFiniteDegree _ Q.E.hasFiniteDegree⟩

theorem degree_frobenius_scaling : Q.frobeniusIteratedFiltration.degree4 = ((p.1.P : ℕ) : ℝ) ^ Q.b * Q.D.projectiveFiltration.degree4 ∧ Q.secondIteratedCoord.degree4 = ((p.1.P : ℕ) : ℝ) ^ Q.b' * Q.E.projectiveFiltration.degree4 := by
  exact ⟨ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.eq_of_definition _ Q.D.hasFiniteDegree, ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.eq_of_definition _ Q.E.hasFiniteDegree⟩

theorem iterated_coords_norm_and_gram_eq (y : S.R.F) : norm2 Q.frobeniusIteratedFiltration = norm2 Q.D.projectiveFiltration ∧ norm2 Q.secondIteratedCoord = norm2 Q.E.projectiveFiltration ∧
    pairing2 Q.frobeniusIteratedFiltration (ProjectiveFiltration.constantLift (primeFrobeniusData p.1.P) y) = pairing2 Q.D.projectiveFiltration (ProjectiveFiltration.constantLift (primeFrobeniusData p.1.P) y) ∧
    pairing2 Q.secondIteratedCoord (ProjectiveFiltration.constantLift (primeFrobeniusData p.1.P) y) = pairing2 Q.E.projectiveFiltration (ProjectiveFiltration.constantLift (primeFrobeniusData p.1.P) y) := by
  exact ⟨ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.norm_eq2 _ _, ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.norm_eq2 _ _,
    ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.gram_iterate_frobenius_constant_lift _ _ _, ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.gram_iterate_frobenius_constant_lift _ _ _⟩

theorem local_pairing_frobenius_scaling (s : OnePoint (algClosureZMod p.1.P)) (z : S.R.F) :
    ProjectiveFiltration.localPairing s (((((p.1.P : ℕ) ^ Q.b : ℕ) : ℝ≥0)) • z) Q.frobeniusIteratedFiltration =
        ((p.1.P : ℕ) : ℝ) ^ Q.b * ProjectiveFiltration.localPairing ((primeFrobeniusData p.1.P).up Q.b s) z Q.D.projectiveFiltration ∧
      ProjectiveFiltration.localPairing s (((((p.1.P : ℕ) ^ Q.b' : ℕ) : ℝ≥0)) • z) Q.secondIteratedCoord =
        ((p.1.P : ℕ) : ℝ) ^ Q.b' * ProjectiveFiltration.localPairing ((primeFrobeniusData p.1.P).up Q.b' s) z Q.E.projectiveFiltration := by
  have hP : ∀ j : ℕ, (((p.1.P : ℕ) ^ j : ℕ) : ℝ≥0) ≠ 0 := fun j => by
    have := p.1.P.2.pos
    positivity
  constructor
  · unfold frobeniusIteratedFiltration
    rw [ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.local_pairing_eq2, div_self (hP _), one_smul]
  · unfold secondIteratedCoord
    rw [ZeroEstimates.Field.Quantitative2.LowerBound.PrimeFrobeniusIteration.local_pairing_eq2, div_self (hP _), one_smul]

end CapDataPair

end ZetaTheory.SmallDigitFold
