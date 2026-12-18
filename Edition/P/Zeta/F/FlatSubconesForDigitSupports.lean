/- Reading edition
Builds a flat subcone containing every digit layer support sum, for a uniform family Z, admissible weights, and layers below n. The construction uses binomial column equivalences. Every element of the subcone lies in the fixed polar and is invariant under Z. The same conclusion holds for one layer sum at a prime level. Warning: `hDataZ` states uniformity of Z, not a data package.
-/

module
public import P.Zeta.D.DigitLayerSupportSums
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.EnergyBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {r n : ℕ}

omit [W.IsDense] in
private theorem isAdmissibleWeight_cutOut2 {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) : isAdmissibleWeight p (ZeroEstimates.cut2 p γ) := by
  have hWindowMeasurable : MeasurableSet (admissibleWindow p) :=
    (measurable_indicator_const_iff (1 : ℝ≥0)).1 (isWindowWeight_windowOne (p := p)).1.1
  obtain ⟨B, hB⟩ := hγ.2
  refine ⟨hγ.1.indicator hWindowMeasurable, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (Set.indicator_le_self _ _ μ).trans (hB ⟨μ, hμ, rfl⟩)

omit [W.IsDense] in
private theorem finset_box_sum_mem_flat_subcone {𝒦 : Set W.M.F} (h : FlatSubcone 𝒦) {σ : Type} (s : Finset σ) (u : σ → W.M.F)
    (hu : ∀ i ∈ s, u i ∈ 𝒦) : coneSum s u ∈ 𝒦 := by
  unfold coneSum
  have hl : ∀ i ∈ s.toList, u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_toList.mp hi)
  generalize s.toList = l at hl ⊢
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))

private theorem exists_flatSubcone_weightedSupport {Γ σ : Type} [Fintype Γ] [Fintype σ] [DecidableEq σ] {X : SampleDomain → Γ}
    (hX : Uniform2 X) (T : Γ ≃ (σ → ZMod p)) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ (∀ γ α, isAdmissibleWeight p γ → D.digitPartition γ (fun ω => T (X ω) α) ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, InFixedPolar x ∧ Invariant2 X x := by
  have hU : Uniform2 fun ω => T (X ω) := Locality.nondegenerate_comp_equiv hX T
  obtain ⟨𝒦, hFlatSubcone, hDigitPartitionMem, hfix, -⟩ := D.flat (E := fun α ω => T (X ω) α) hU
  refine ⟨𝒦, hFlatSubcone, fun γ α hγ => hDigitPartitionMem γ α hγ, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono ?_⟩⟩
  intro ω ω' h
  funext α
  show T (X ω) α = T (X ω') α
  rw [h]

private theorem binomial_matrix_neg_apply_self {R : Type*} [CommRing R] (s : R) (y : Fin (r + 1) → R) : binomialMatrix (-s) (binomialMatrix s y) = y := by
  unfold binomialMatrix
  rw [Matrix.mulVec_mulVec, pascalShiftMatrix_mul, neg_add_cancel, pascalShiftMatrix_zero, Matrix.one_mulVec]

private theorem binomial_matrix_apply_neg_self {R : Type*} [CommRing R] (s : R) (y : Fin (r + 1) → R) : binomialMatrix s (binomialMatrix (-s) y) = y := by
  simpa using binomial_matrix_neg_apply_self (-s) y

private def binomialMatrixEquiv {R : Type*} [CommRing R] (r : ℕ) (s : R) : (Fin (r + 1) → R) ≃ (Fin (r + 1) → R) where
  toFun y := binomialMatrix s y
  invFun y := binomialMatrix (-s) y
  left_inv y := binomial_matrix_neg_apply_self s y
  right_inv y := binomial_matrix_apply_neg_self s y

private def columnBinomialEquiv (r n : ℕ) (s : ZMod p) :
    (Fin (r + 1) × Fin n → ZMod p) ≃ (Fin (r + 1) × Fin n → ZMod p) where
  toFun x a := binomialMatrix s (fun α => x (α, a.2)) a.1
  invFun x a := binomialMatrix (-s) (fun α => x (α, a.2)) a.1
  left_inv x := by
    funext a
    exact congrFun (binomial_matrix_neg_apply_self s fun α => x (α, a.2)) a.1
  right_inv x := by
    funext a
    exact congrFun (binomial_matrix_apply_neg_self s fun α => x (α, a.2)) a.1

theorem exists_flatSubcone_digitSupport {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) (w : IntegralProjectivePoint) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧
      (∀ γ : Fin (r + 1) → ℝ → ℝ≥0, (∀ i, isAdmissibleWeight p (γ i)) → ∀ j < n, layerSupportSum D γ (digitLayer Z j) w ∈ 𝒦) ∧
      ∀ x ∈ 𝒦, InFixedPolar x ∧ Invariant2 Z x := by
  have hG : Uniform2 fun ω (a : Fin (r + 1) × Fin n) => slotCompression p a.2 (Z ω a.1) :=
    AuxiliaryTheory.PrimeCoordinates.nondegenerate_digit_family (E := fun α ω => Z ω α) hDataZ
  have hDigitFamilyCondition : determinedBy (fun ω (a : Fin (r + 1) × Fin n) => slotCompression p a.2 (Z ω a.1)) Z := by
    intro ω ω' h
    funext a
    show slotCompression p a.2 (Z ω a.1) = slotCompression p a.2 (Z ω' a.1)
    rw [h]
  cases w with
  | none =>
    obtain ⟨𝒦, hFlatSubcone, hDigitPartitionMem, hfix⟩ := exists_flatSubcone_weightedSupport (D := D) hG (Equiv.refl _)
    refine ⟨𝒦, hFlatSubcone, fun γ hγ j hj => ?_, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono hDigitFamilyCondition⟩⟩
    exact finset_box_sum_mem_flat_subcone hFlatSubcone _ _ fun i _ => hDigitPartitionMem _ (i, ⟨j, hj⟩) (isAdmissibleWeight_cutOut2 (hγ _))
  | some u =>
    obtain ⟨𝒦, hFlatSubcone, hDigitPartitionMem, hfix⟩ := exists_flatSubcone_weightedSupport (D := D) hG (columnBinomialEquiv r n (u : ZMod p))
    refine ⟨𝒦, hFlatSubcone, fun γ hγ j hj => ?_, fun x hx => ⟨(hfix x hx).1, (hfix x hx).2.mono hDigitFamilyCondition⟩⟩
    exact finset_box_sum_mem_flat_subcone hFlatSubcone _ _ fun i _ => hDigitPartitionMem _ (i, ⟨j, hj⟩) (isAdmissibleWeight_cutOut2 (hγ _))

theorem digitSupport_polar_and_fixed {e : SampleDomain → Fin (r + 1) → ZMod p} (he : Uniform2 e) {γ : Fin (r + 1) → ℝ → ℝ≥0}
    (hγ : ∀ i, isAdmissibleWeight p (γ i)) (w : IntegralProjectivePoint) : InFixedPolar (layerSupportSum D γ e w) ∧ Invariant2 e (layerSupportSum D γ e w) := by
  cases w with
  | none =>
    obtain ⟨𝒦, hFlatSubcone, hDigitPartitionMem, hfix⟩ := exists_flatSubcone_weightedSupport (D := D) he (Equiv.refl _)
    exact hfix _ (finset_box_sum_mem_flat_subcone hFlatSubcone _ _ fun i _ => hDigitPartitionMem _ i (isAdmissibleWeight_cutOut2 (hγ _)))
  | some u =>
    obtain ⟨𝒦, hFlatSubcone, hDigitPartitionMem, hfix⟩ := exists_flatSubcone_weightedSupport (D := D) he (binomialMatrixEquiv r (u : ZMod p))
    exact hfix _ (finset_box_sum_mem_flat_subcone hFlatSubcone _ _ fun i _ => hDigitPartitionMem _ i (isAdmissibleWeight_cutOut2 (hγ _)))

end ZetaTheory.ProjectiveLineShells.EnergyBounds
