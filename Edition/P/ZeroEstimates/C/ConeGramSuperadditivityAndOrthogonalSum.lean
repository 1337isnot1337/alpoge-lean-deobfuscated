/- Reading edition
Proves Gram superadditivity for finite cone sums in complete CAT(0) cone spaces,
establishes polar membership and stabilizer invariance of projective cone elements, and
proves squared-norm additivity for independent stabilized elements.
-/

module
public import P.ZeroEstimates.A.AveragedProjectiveFiltrationAssembly
public import P.CoordinateModels.P.ProductLevelFunctionOrder
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.WindowConstruction2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

theorem sum_gram_le_gram_boxSum2 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} (t : Finset σ) (f : σ → X)
    (z : X) : ∑ q ∈ t, pairing2 (f q) z ≤ pairing2 (coneSum t f) z := by
  have key : ∀ l : List σ, (l.map fun q => pairing2 (f q) z).sum ≤ pairing2 ((l.map f).foldr (· ⊞₂ ·) 0) z := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, List.foldr_cons]
      have h := inner_box_left_of_compatible z (f q) ((l.map f).foldr (· ⊞₂ ·) 0)
      rw [inner_comm z (f q), inner_comm z, inner_comm z] at h
      linarith
  have e : ∑ q ∈ t, pairing2 (f q) z = (t.toList.map fun q => pairing2 (f q) z).sum := by
    first
      | exact (Finset.sum_map_toList t _).symm
      | exact (Finset.sum_comm3 t _).symm
      | simp
  rw [e]
  exact key t.toList

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}

theorem projective_pair_determinedBy (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    determinedBy (projectiveForm E₁ E₂ v) (pair2 E₁ E₂) ∧ determinedBy (projectiveCompanion E₁ E₂ v) (pair2 E₁ E₂) := by
  constructor <;> intro ω ω' h <;> simp only [pair2, Prod.mk.injEq] at h <;> cases v <;>
    simp [projectiveForm, projectiveCompanion, h.1, h.2]

private theorem fixed_by_stabilizer_weighted_sum {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    Invariant2 E (layeredDigitSum S n a E) := by
  have h := (layered_digit_sum_truncate S ha le_rfl hE).1
  refine Invariant2.mono h ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

theorem profileCone_inFixedPolar {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) {E₁ E₂ : SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) : InFixedPolar (pairedCone S n a c E₁ E₂ v) :=
  LevelFunctionOrder.inFixedPolar_box_of_nondegenerate (equivariant_polar_layered_digit_sum S ha) (equivariant_polar_layered_digit_sum S hc) (nondegenerate_shear hE v).1

omit [W.IsDense] in
theorem norm_copySum_sq_of_indep [W.IsDense] {Γ Δ : Type} {Z₁ : SampleDomain → Γ} {Z₂ : SampleDomain → Δ} (hi : Indep Z₁ Z₂) {x y : W.M.F}
    (hx : InFixedPolar x) (hx₁ : Invariant2 Z₁ x) (hy : Invariant2 Z₂ y) : norm2 (x ⊞₂ y) ^ 2 = norm2 x ^ 2 + norm2 y ^ 2 := by
  have h := (indep_product_formulas hi hx DigitPartitionGeometry.zero_inFixedPolar (by rw [box_zero]; exact hx) hx₁ (ImportedChain.fixedByStabilizer_zero Z₁) hy
    (ImportedChain.fixedByStabilizer_zero Z₂)).1
  rw [box_zero] at h
  simpa [norm2] using h

end ZeroEstimates.Cone.WindowConstruction2
