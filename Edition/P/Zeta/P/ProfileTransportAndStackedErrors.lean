/- Reading edition
Proves weight system bounds are preserved under monotone maps, bounds for an
auxiliary band profile, and transport of cell families across equal profiles with
structural data and approximation bounds preserved. It also combines component
approximation errors by the square root of summed squares and gives the constant
error and zero family cases. Warning: `within_bounds_map_of_monotone2` and `Setup2`
carry archive suffixes.
-/

module

public import P.Zeta.R.RescaledModulusChangeStage
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.B.BoxSumAndCrossEnergyLinearity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.RescaledModulusStage.ProfileTransport

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

theorem to_bounded_step_map (P : WeightSystem) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0) (h η : ℝ) :
    WeightSystem.toBoundedStep (fun j k => f (P j k)) h η = fun j μ => f (P.toBoundedStep h η j μ) := by
  funext j μ
  unfold WeightSystem.toBoundedStep
  split_ifs <;> simp [hf]

theorem within_bounds_map_of_monotone2 {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0)
    (hmono : Monotone f) (hle : ∀ x, x ≤ 1 → f x ≤ 1) : WeightSystem.withinBounds (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hmono.comp_antitone (h1 k), fun j k => hle _ (h2 j k), fun j k hj => by simp [h3 j k hj, hf],
    fun j k hNonzero => h4 j k ?_⟩
  intro h0
  apply hNonzero
  simp [h0, hf]

theorem indexed_weights_within_bounds (r : ℕ) (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) (i : ℕ) :
    (auxiliaryBandProfile r η k₀ i).withinBounds r k₀ ⌈Real.log 2 / η⌉ := by
  have hK : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hη)
  have hr0 : (0 : ℝ≥0) < 5 * (r : ℝ≥0) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [auxiliaryBandProfile]
    split_ifs with hOneLe29 hCardPos8 hj hj'
    · gcongr
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
  · intro j k
    simp only [auxiliaryBandProfile]
    split_ifs
    · rw [div_le_one hr0]
      have : r - (i + j) ≤ 5 * r := by omega
      exact_mod_cast this
    · exact le_rfl
    · exact zero_le_one
    · exact zero_le_one
  · intro j k hj
    simp only [auxiliaryBandProfile]
    have : r - (i + j) = 0 := by omega
    split_ifs with hOneLe29 hCardPos8 hj'
    · simp [this]
    · omega
    · rfl
    · rfl
  · intro j k hNonzero
    by_contra hk
    apply hNonzero
    simp only [auxiliaryBandProfile]
    rw [if_neg (by omega), if_neg (by omega)]

def castProfile {w : Setup2} {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    (ζ : CellStableFamily w sc q F) : CellStableFamily w sc q G :=
  e ▸ ζ

theorem castProfile_toGradedFamily {w : Setup2} {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    (ζ : CellStableFamily w sc q F) : (castProfile e ζ).toStructuralData = ζ.toStructuralData := by
  subst e
  rfl

theorem admissible_castProfile {w : Setup2} {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    {ζ : CellStableFamily w sc q F} (hζ : PrimePowerApproximation.CellApproximationBounds ζ) : PrimePowerApproximation.CellApproximationBounds (castProfile e ζ) := by
  subst e
  exact hζ

theorem controlledApprox_smul_stack {w : Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (c : ℝ≥0) {F G : ∀ α, StructuralData w (Γ α)} {e : σ → ℝ} (h : ∀ α, ControlledApprox (StructuralData.smul c (F α)) (G α) (e α)) :
    ControlledApprox (StructuralData.smul c (StructuralData.stack F)) (StructuralData.stack G) (Real.sqrt (∑ α, e α ^ 2)) := by
  intro X hX
  have h2 := ControlledApprox.stack h X hX
  change dist (StructuralData.lowerProfile (fun α => StructuralData.smul c (F α)) X) (StructuralData.lowerProfile G X) ≤ _ at h2
  change dist (c • StructuralData.lowerProfile F X) (StructuralData.lowerProfile G X) ≤ _
  unfold StructuralData.lowerProfile at h2 ⊢
  rw [ZetaTheory.PrimePowerApproximation.BoxSumLinearity.smul_box_sum]
  exact h2

theorem sqrt_sum_const_sq {σ : Type} [Fintype σ] {e : ℝ} (he : 0 ≤ e) :
    Real.sqrt (∑ _α : σ, e ^ 2) = e * Real.sqrt (Fintype.card σ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he,
    mul_comm]

theorem zero_const_add_apply {w : Setup2} {Γ : Type} [Fintype Γ] (y : StructuralData w Γ) (X : SampleDomain → Γ) :
    (TransferCertificate.add (StructuralData.scaledPartitionFamily 0) y).Y X = y.Y X := by
  simp [TransferCertificate.add, StructuralData.addFamily, StructuralData.scaledPartitionFamily]

end ZetaTheory.DefectVanishesOn.RescaledModulusStage.ProfileTransport
