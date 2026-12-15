/- Reading edition
Proves that scaled linear and transformed tables have decreasing profiles and rewrites
their binomial coordinate cone sums through the core map.
-/

module
public import P.Zeta.L.LinearAndTiltedStageWeights
public import P.ZeroEstimates.P.PrimeWeightedApproximationFramework
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.ZeroEstimates.R.ResidueConeCombinationLaws
public import P.ZeroEstimates.L.LayerDecompositionAndFlatSubconeAlgebra
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.Zeta.P.PascalShiftMatrixAlgebra

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.TableConeTransport

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

theorem scaled_linear_table_decreasing {n r : ℕ} (a : ℝ≥0) {b c : ℕ → ℝ → ℝ≥0} (hb : ZeroEstimates.IsDecreasingProfile n b) (hc : ZeroEstimates.IsDecreasingProfile n c) :
    IsDecreasingTable n (a • linearStageWeights r b c) := by
  intro i
  obtain ⟨bSupport2, ⟨B₁, hB₁⟩, hba, hbz⟩ := hb
  obtain ⟨hParamNonneg6, ⟨B₂, hB₂⟩, hca, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨a * (r * B₁ + B₂), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · have h1 := bSupport2 m
    have h2 := hParamNonneg6 m
    show Measurable fun μ => a * (((r - (i : ℕ) : ℕ) : ℝ≥0) * b m μ + c m μ)
    fun_prop
  · simp only [Pi.smul_apply, smul_eq_mul, linearStageWeights]
    have hr : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
    gcongr
    · exact hB₁ m μ
    · exact hB₂ m μ
  · simp only [Pi.smul_apply, smul_eq_mul, linearStageWeights]
    gcongr
    · exact hba m μ
    · exact hca m μ
  · funext μ
    simp [linearStageWeights, hbz m hm, hcz m hm]

theorem scaled_transformed_table_decreasing {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : ZeroEstimates.IsDecreasingProfile n b)
    (hc : ZeroEstimates.IsDecreasingProfile n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) :
    IsDecreasingTable n ((3 * a) • tiltedStageWeights r a b c) := by
  intro i
  obtain ⟨bSupport2, -, hba, hbz⟩ := hb
  obtain ⟨hParamNonneg6, ⟨B₂, hB₂⟩, hca, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨3 * a * (B₂ + ((r : ℝ) / 2 + |rho2 r i|).toNNReal), fun m μ => ?_⟩, fun m μ => ?_,
    fun m hm => ?_⟩
  · have h1 := bSupport2 m
    have h2 := hParamNonneg6 m
    show Measurable fun μ => 3 * a * (c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * (a : ℝ))) * rho2 r i).toNNReal * b m μ)
    fun_prop
  · simp only [Pi.smul_apply, smul_eq_mul, tiltedStageWeights]
    gcongr
    · exact hB₂ m μ
    · rcases hb01 m μ with h0 | h1
      · simp [h0]
      · rw [h1, mul_one]
        obtain ⟨hl, hu⟩ := hbs m μ (by rw [h1]; exact one_ne_zero)
        apply Real.toNNReal_le_toNNReal
        have ha' : (0 : ℝ) < a := by exact_mod_cast ha
        have hx0 : 0 ≤ 1 - 2 * μ / (3 * a) := by
          rw [sub_nonneg, div_le_one (by positivity)]
          linarith
        have hx1 : 1 - 2 * μ / (3 * a) ≤ 1 := by
          have : 0 ≤ 2 * μ / (3 * a) := by
            apply div_nonneg <;> linarith
          linarith
        have : (1 - 2 * μ / (3 * a)) * rho2 r i ≤ |rho2 r i| := by
          calc (1 - 2 * μ / (3 * a)) * rho2 r i ≤ |(1 - 2 * μ / (3 * a)) * rho2 r i| := le_abs_self _
            _ = |1 - 2 * μ / (3 * a)| * |rho2 r i| := abs_mul _ _
            _ ≤ 1 * |rho2 r i| := by
              gcongr
              rw [abs_of_nonneg hx0]
              exact hx1
            _ = |rho2 r i| := one_mul _
        linarith
  · simp only [Pi.smul_apply, smul_eq_mul, tiltedStageWeights]
    gcongr
    · exact hca m μ
    · exact hba m μ
  · funext μ
    simp [tiltedStageWeights, hbz m hm, hcz m hm]

theorem binomial_cone_sum_eq_core_box_sum (w : ZeroEstimates.Setup2) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] {Z : SampleDomain → 𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hDataZ : Uniform2 Z)
    (T : 𝔅 → ProfileFamily r) (hT : ∀ β, IsDecreasingTable n (T β)) (t : ℤ) :
    w.coneSum2 P n (fun x : 𝔅 × Fin (r + 1) => T x.1 x.2)
        (fun x ω => binomialMatrix ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2) =
      (w.core P).shiftIncrement (coneSum Finset.univ fun β => finiteShellPoint (w.sys P h7) n (T β) (fun ω => Z ω β) t) := by
  classical
  rw [ZeroEstimates.Setup2.conePoint_eq_core_shift w P h7]
  congr 1
  set F : SampleDomain → 𝔅 × Fin (r + 1) → ZMod ((P : ℕ) ^ n) :=
    fun ω x => binomialMatrix ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (Z ω x.1) x.2 with hF
  have hFNondeg : Uniform2 F := by
    let f : (𝔅 → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) →+ (𝔅 × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
      { toFun := fun g x => binomialMatrix ((t : ℤ) : ZMod ((P : ℕ) ^ n)) (g x.1) x.2
        map_zero' := by
          funext x
          simp [binomialMatrix]
        map_add' := fun g g' => by
          funext x
          simp [binomialMatrix, Matrix.mulVec_add] }
    have hf : Function.Surjective f := fun g =>
      ⟨fun β => binomialMatrix (-((t : ℤ) : ZMod ((P : ℕ) ^ n))) (fun i => g (β, i)), by
        funext x
        show binomialMatrix _ (binomialMatrix _ _) x.2 = g x
        rw [binomialMatrix, binomialMatrix, Matrix.mulVec_mulVec, pascalShiftMatrix_mul, add_neg_cancel, pascalShiftMatrix_zero, Matrix.one_mulVec]⟩
    exact hDataZ.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom f hf)
  obtain ⟨ℒ, hfl, hmem, -, -⟩ := (w.sys P h7).exists_common_flat_orthogonal_cone (n := n) (E := fun x ω => F ω x) hFNondeg
  unfold ZeroEstimates.Cone.coneSum2 finiteShellPoint ZeroEstimates.Cone.coneSum2
  rw [← Finset.univ_product_univ, ZeroEstimates.Cone.ProfileLayerDecomposition.finset_box_sum_product hfl]
  intro x
  exact hmem x _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone _ (hT x.1 x.2))

end ZetaTheory.GridApproximation.TableConeTransport
