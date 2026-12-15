/- Reading edition
Uses a discriminant-dependent Hermite bound to obtain an integral primitive element of a
number field with explicitly bounded house.
-/

module
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Ideal.KummerDedekind
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

@[expose] public section

open scoped NumberField IntermediateField

open NumberField

variable {K : Type*} [Field K] [NumberField K]

noncomputable def primitiveElementHouseBound (D : ℕ) : ℝ :=
  Real.sqrt (1 + (NumberField.hermiteTheorem.boundOfDiscBdd D : ℝ) ^ 2)

private theorem house_le_of_forall_infinite_place_le {α : K} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ w : InfinitePlace K, w α ≤ c) : house α ≤ c := by
  rw [house, pi_norm_le_iff_of_nonneg hc]
  intro φ
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem exists_integral_generator_house_le3 :
    ∃ θ : 𝓞 K, ℚ⟮(θ : K)⟯ = ⊤ ∧ house (θ : K) ≤ primitiveElementHouseBound (discr K).natAbs := by
  set N := (discr K).natAbs
  set B := NumberField.hermiteTheorem.boundOfDiscBdd N
  have hK : |discr K| ≤ (N : ℤ) := (Int.natCast_natAbs _).ge
  have hMinkowski : mixedEmbedding.minkowskiBound K ↑1 < B :=
    NumberField.hermiteTheorem.minkowskiBound_lt_boundOfDiscBdd hK
  have hpos : 0 ≤ primitiveElementHouseBound N := Real.sqrt_nonneg _
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  rcases InfinitePlace.isReal_or_isComplex w₀ with hw₀ | hw₀
  · have hB : mixedEmbedding.minkowskiBound K ↑1 < mixedEmbedding.convexBodyLTFactor K * B := by
      calc mixedEmbedding.minkowskiBound K ↑1 < B := hMinkowski
        _ = 1 * B := by rw [one_mul]
        _ ≤ mixedEmbedding.convexBodyLTFactor K * B := by
          gcongr; exact mod_cast mixedEmbedding.one_le_convexBodyLTFactor K
    obtain ⟨a, ha, hlt⟩ := mixedEmbedding.exists_primitive_element_lt_of_isReal K hw₀ hB
    refine ⟨a, ha, house_le_of_forall_infinite_place_le hpos fun w ↦ (hlt w).le.trans ?_⟩
    rw [primitiveElementHouseBound, NNReal.coe_max, NNReal.coe_one]
    refine max_le (Real.le_sqrt_of_sq_le (by linarith)) (Real.le_sqrt_of_sq_le (by nlinarith))
  · have hB : mixedEmbedding.minkowskiBound K ↑1 < mixedEmbedding.convexBodyLT'Factor K * B := by
      calc mixedEmbedding.minkowskiBound K ↑1 < B := hMinkowski
        _ = 1 * B := by rw [one_mul]
        _ ≤ mixedEmbedding.convexBodyLT'Factor K * B := by
          gcongr; exact mod_cast mixedEmbedding.one_le_convexBodyLT'Factor K
    obtain ⟨a, ha, hlt⟩ := mixedEmbedding.exists_primitive_element_lt_of_isComplex K hw₀ hB
    exact ⟨a, ha, house_le_of_forall_infinite_place_le hpos fun w ↦ (hlt w).le⟩
