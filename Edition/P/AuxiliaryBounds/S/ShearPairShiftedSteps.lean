/- Reading edition
Defines a two-coordinate shear family from projective and companion forms, then shows the
resulting shifted steps are fixed, polar, homogeneous, window-determined, and have
explicit squared norms and distances.
-/

module
public import P.AuxiliaryBounds.C.ConeMixingProfilesAndEnergy
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums
import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.SaturatedFiltration
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)} {a c a' c' : ℕ → ℝ → ℝ≥0}

def shearPair3 (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : SampleDomain → Fin 2 → ZMod (p ^ n) :=
  fun ω α => ![projectiveForm E₁ E₂ s, projectiveCompanion E₁ E₂ s] α ω

theorem nondegenerate_shearPair (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) : Uniform2 (shearPair3 E₁ E₂ s) :=
  nondegenerate_fin_two_iff_pair.2 (nondegenerate_shear hE s).1

theorem shearPair_determinedBy_pair (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    determinedBy (shearPair3 E₁ E₂ s) (pair2 E₁ E₂) := by
  intro ω ω' h
  have h' := (nondegenerate_shear (p := p) hE s).2.1 ω ω' h
  simp only [pair2, Prod.mk.injEq] at h'
  funext α
  fin_cases α
  · exact h'.1
  · exact h'.2

theorem shiftedStep_eq_shearPair (a c : ℕ → ℝ → ℝ≥0) (s : OnePoint (ZMod p)) :
    pairedCone S n a c E₁ E₂ s = coneSum2 S n ![a, c] (shearPair3 E₁ E₂ s) := by
  rw [coneSum2, DigitPartitions.finsetBoxSum_split_pair]
  rfl

theorem isDecreasingProfile_pair (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) : ∀ α, IsDecreasingProfile n (![a, c] α) := by
  intro α
  fin_cases α
  · exact ha
  · exact hc

theorem shiftedStep_polar_and_fixed (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    InFixedPolar (pairedCone S n a c E₁ E₂ s) ∧ Invariant2 (pair2 E₁ E₂) (pairedCone S n a c E₁ E₂ s) := by
  rw [shiftedStep_eq_shearPair]
  exact ⟨(cone_sum_equivariant_polar S (isDecreasingProfile_pair ha hc)).outputNode _ (nondegenerate_shearPair hE s),
    (cone_sum_fixed_by_stabilizer S (isDecreasingProfile_pair ha hc) (nondegenerate_shearPair hE s)).mono (shearPair_determinedBy_pair hE s)⟩

omit [W.IsDense] in
theorem isDecreasingProfile_add {b : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) : IsDecreasingProfile n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, hDistALe, az⟩ := ha
  obtain ⟨bm, ⟨B, hB⟩, hDistBLe, hBZero⟩ := hb
  refine ⟨fun m => (am m).add (bm m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (hDistALe m μ) (hDistBLe m μ), fun m hm => ?_⟩
  simp [az m hm, hBZero m hm]

omit [W.IsDense] in
theorem gram_self_eq_normSq (x : W.M.F) : pairing2 x x = norm2 x ^ 2 := by
  simp [pairing2]

theorem dist_sq_shiftedStep_eq (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (ha' : IsDecreasingProfile n a') (hc' : IsDecreasingProfile n c')
    (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (pairedCone S n a c E₁ E₂ s) (pairedCone S n a' c' E₁ E₂ s) ^ 2 = logDistanceSq2 p n a a' + logDistanceSq2 p n c c' := by
  rw [shiftedStep_eq_shearPair, shiftedStep_eq_shearPair,
    dist_sq_cone_sum_eq_block_sum S (isDecreasingProfile_pair ha hc) (isDecreasingProfile_pair ha' hc') (nondegenerate_shearPair hE s), Fin.sum_univ_two]
  rfl

theorem normSq_shiftedStep_eq (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (hE : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    norm2 (pairedCone S n a c E₁ E₂ s) ^ 2 = blockMinGram p n a a + blockMinGram p n c c := by
  rw [← gram_self_eq_normSq, shiftedStep_eq_shearPair, gram_cone_sum_eq_block_sum S (isDecreasingProfile_pair ha hc) (isDecreasingProfile_pair ha hc) (nondegenerate_shearPair hE s),
    Fin.sum_univ_two]
  rfl

theorem shearPair_smul (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) (t : ℝ≥0) (hE : Uniform2 (pair2 E₁ E₂))
    (s : OnePoint (ZMod p)) : pairedCone S n (t • a) (t • c) E₁ E₂ s = t • pairedCone S n a c E₁ E₂ s := by
  rw [shiftedStep_eq_shearPair, shiftedStep_eq_shearPair, ← cone_sum_smul S (isDecreasingProfile_pair ha hc) t (nondegenerate_shearPair hE s)]
  congr 1
  funext α
  fin_cases α <;> rfl

omit [W.IsDense] in
theorem shiftedStep_congr_window (ha : ∀ i, ∀ μ ∈ admissibleInterval p, a i μ = a' i μ) (hc : ∀ i, ∀ μ ∈ admissibleInterval p, c i μ = c' i μ)
    (s : OnePoint (ZMod p)) : pairedCone S n a c E₁ E₂ s = pairedCone S n a' c' E₁ E₂ s := by
  unfold pairedCone
  rw [layered_digit_sum_congr_on_window S ha, layered_digit_sum_congr_on_window S hc]

end ZeroEstimates.Cone.SaturatedFiltration
