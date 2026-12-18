/- Reading edition
Shows that residue reduction commutes with projective forms and companions, then expresses
adjacent weighted profile steps using scaled ordered levels.
-/

module
public import P.ZeroEstimates.S.SplitProfileNormCalculations
public import P.PrimeCoordinates.S.ShiftedStepFibreInterpolation
public import P.PrimeCoordinates.O.OrderedLevelLiftSequence
public import P.PrimeCoordinates.M.ModularReductionLevelLift
public import P.CoordinateModels.W.WeightedProjectiveGramIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime]

theorem reduce_comp_projectiveForm {n j : ℕ} (hj : j ≤ n) (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    reduce2 p j ∘ projectiveForm E₁ E₂ v = projectiveForm (reduce2 p j ∘ E₁) (reduce2 p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    funext ω
    simp only [Function.comp, projectiveForm]
    rw [reduce_add hj, reduce_mul hj]
    congr 2
    unfold reduce2
    rw [ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)]

theorem reduce_comp_projectiveCompanion {n j : ℕ} (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    reduce2 p j ∘ projectiveCompanion E₁ E₂ v = projectiveCompanion (p := p) (reduce2 p j ∘ E₁) (reduce2 p j ∘ E₂) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl

theorem scaled_windowIndicator_props {η l : ℝ} (hAdmissible22 : joinShiftedUnit η l ⊆ admissibleWindow p) :
    Measurable ((lo η l).toNNReal • windowIndicator η l) ∧ (∀ μ, ((lo η l).toNNReal • windowIndicator η l) μ ≤ (lo η l).toNNReal) ∧
      ∀ μ ∉ admissibleWindow p, ((lo η l).toNNReal • windowIndicator η l) μ = 0 := by
  refine ⟨(measurable_const.indicator measurableSet_Ioo).const_smul _, fun μ => ?_, fun μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, windowIndicator]
    by_cases h : μ ∈ joinShiftedUnit η l
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · have : μ ∉ joinShiftedUnit η l := fun h => hμ (hAdmissible22 h)
    simp [windowIndicator, Set.indicator_of_notMem this]

variable {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ} {N : Finset (OnePoint (ZMod p))}
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

theorem pairedCone_prefixProfile_window {η l : ℝ} (h : PrimeCoordinates.WindowBounds p η l) (hAdmissible22 : joinShiftedUnit η l ⊆ admissibleWindow p) (L : OrderedLevels D η l) {m : ℕ}
    (hm : m < n) (hE : Uniform2 (pair2 E₁ E₂)) (v : OnePoint (ZMod p)) :
    pairedCone S n (prefixProfile (m + 1) ((lo η l).toNNReal • windowIndicator η l)) (prefixProfile m ((lo η l).toNNReal • windowIndicator η l)) E₁ E₂ v =
      (lo η l).toNNReal • component2 (L.G (m + 1)) ((L.G m).up (m + 1)) (reduce2 p (m + 1) ∘ E₁) (reduce2 p (m + 1) ∘ E₂) v := by
  obtain ⟨hmeas, hBounded, hSpec⟩ := scaled_windowIndicator_props hAdmissible22
  have hU := (nondegenerate_shear (p := p) hE v).1
  have h1 : Uniform2 (projectiveForm E₁ E₂ v) := Uniform2.toPaired hU
  have h2 : Uniform2 (projectiveCompanion E₁ E₂ v) := Uniform2.snd hU
  unfold pairedCone component2
  rw [layered_digit_sum_step_profile S hmeas ⟨_, hBounded⟩ hm h1, layered_digit_sum_step_profile S hmeas ⟨_, hBounded⟩ hm.le h2, cutOut_eq_self_of_supported hSpec,
    S.generator_smul_weight (isWindowWeight_windowIndicator hAdmissible22) _ hm h1, S.generator_smul_weight (isWindowWeight_windowIndicator hAdmissible22) _ hm.le h2, smul_box]
  congr 2
  · show S.Z (windowIndicator η l) (m + 1) (reduce2 p (m + 1) ∘ projectiveForm E₁ E₂ v) = _
    rw [reduce_comp_projectiveForm hm, S.link η l h hAdmissible22 L (m + 1) _ (by rw [← reduce_comp_projectiveForm hm]; exact RowInterpolation.nondegenerate_reduce hm h1)]
  · show S.Z (windowIndicator η l) m (reduce2 p m ∘ projectiveCompanion E₁ E₂ v) = L.G m (reduce2 p m ∘ projectiveCompanion (reduce2 p (m + 1) ∘ E₁) (reduce2 p (m + 1) ∘ E₂) v)
    rw [S.link η l h hAdmissible22 L m _ (RowInterpolation.nondegenerate_reduce hm.le h2)]
    congr 1
    induction v using OnePoint.rec with
    | infty => funext ω; exact (reduce_reduce (Nat.le_succ m) hm _).symm
    | coe s => funext ω; exact (reduce_reduce (Nat.le_succ m) hm _).symm

end ZeroEstimates.Cone
