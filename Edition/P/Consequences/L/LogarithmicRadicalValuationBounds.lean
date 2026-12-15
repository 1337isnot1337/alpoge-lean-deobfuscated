/- Reading edition
Bounds the logarithmic radical by a normalized sum of prime ideal log norms and height
contributions controlled by valuation thresholds outside the chosen set.
-/

module
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

namespace ArithmeticResults

open NumberField IsDedekindDomain StatementData

variable {F : Type} [Field F] [NumberField F]

private theorem radical_le_of_support_subset {x : F} (U : Finset (HeightOneSpectrum (𝓞 F)))
    (hU : ∀ v, (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) → v ∈ U) :
    logarithmicRadical2 x ≤ normalizedLogNormSum U := by
  have hs : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    U.finite_toSet.subset fun v hWitness => hU v hWitness
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨
      v.valuation F (x - 1) ≠ 1), Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
      ∑ v ∈ hs.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    finsum_mem_eq_finite_toFinset_sum _ hs
  unfold logarithmicRadical2 normalizedLogNormSum
  rw [hsum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v hWitness => hU v (hs.mem_toFinset.1 hWitness))
    fun _ _ _ => Real.log_natCast_nonneg _

theorem radical_le_of_units_outside {x : F} (T : Finset (HeightOneSpectrum (𝓞 F)))
    (h : ∀ v ∉ T, v.valuation F x = 1 ∧ v.valuation F (x - 1) = 1) : logarithmicRadical2 x ≤ normalizedLogNormSum T := by
  refine radical_le_of_support_subset T fun v hWitness => ?_
  by_contra hNotMemT2
  obtain ⟨h1, h2⟩ := h v hNotMemT2
  exact hWitness.elim (· h1) (· h2)

theorem radical_le_of_valuation_thresholds {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hValSmall : ∀ v ∉ T, v.valuation F x < 1 → v.valuation F x ≤ WithZero.exp (-(p : ℤ)))
    (hValLarge : ∀ v ∉ T, 1 < v.valuation F x → WithZero.exp (r : ℤ) ≤ v.valuation F x)
    (hValSubOne3 : ∀ v ∉ T, v.valuation F (x - 1) < 1 → v.valuation F (x - 1) ≤ WithZero.exp (-(q : ℤ))) :
    logarithmicRadical2 x ≤ normalizedLogNormSum T + ht x / p + ht x / r + ht (x - 1) / q := by
  classical
  have hX1NeZero : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  set Z := (valuationSupport x).filter fun v => v ∉ T ∧ v.valuation F x < 1
  set P := (valuationSupport x).filter fun v => v ∉ T ∧ 1 < v.valuation F x
  set O := (valuationSupport (x - 1)).filter fun v => v ∉ T ∧ v.valuation F (x - 1) < 1
  have hsub : logarithmicRadical2 x ≤ normalizedLogNormSum (T ∪ Z ∪ P ∪ O) := by
    refine radical_le_of_support_subset _ fun v hWitness => ?_
    by_cases hNotMemT2 : v ∈ T
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hNotMemT2))
    rcases ne_or_eq (v.valuation F x) 1 with h | h
    · rcases h.lt_or_gt with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨(mem_valuationSupport_iff hx0).2 h.ne, hNotMemT2, h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨(mem_valuationSupport_iff hx0).2 h.ne', hNotMemT2, h⟩))
    · have hValNeOne : v.valuation F (x - 1) ≠ 1 := hWitness.resolve_left (not_not.2 h)
      have hle : v.valuation F (x - 1) ≤ 1 :=
        (v.valuation F).map_sub_le h.le (map_one (v.valuation F)).le
      exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨(mem_valuationSupport_iff hX1NeZero).2 hValNeOne, hNotMemT2, lt_of_le_of_ne hle hValNeOne⟩)
  have hNormSumLe : (p : ℝ) * normalizedLogNormSum Z ≤ ht x := mul_normalized_log_norm_le_ht hx0 Z p fun v hWitness => by
    obtain ⟨-, hNotMemT2, hlt⟩ := Finset.mem_filter.1 hWitness
    exact hValSmall v hNotMemT2 hlt
  have hP : (r : ℝ) * normalizedLogNormSum P ≤ ht x := by
    rw [← ht_inv]
    refine mul_normalized_log_norm_le_ht (inv_ne_zero hx0) P r fun v hWitness => ?_
    obtain ⟨-, hNotMemT2, hlt⟩ := Finset.mem_filter.1 hWitness
    rw [map_inv₀, WithZero.exp_neg]
    exact inv_anti₀ WithZero.exp_pos (hValLarge v hNotMemT2 hlt)
  have hO : (q : ℝ) * normalizedLogNormSum O ≤ ht (x - 1) := mul_normalized_log_norm_le_ht hX1NeZero O q fun v hWitness => by
    obtain ⟨-, hNotMemT2, hlt⟩ := Finset.mem_filter.1 hWitness
    exact hValSubOne3 v hNotMemT2 hlt
  have hZ' : normalizedLogNormSum Z ≤ ht x / p := (le_div_iff₀' (by exact_mod_cast hp)).2 hNormSumLe
  have hP' : normalizedLogNormSum P ≤ ht x / r := (le_div_iff₀' (by exact_mod_cast hr)).2 hP
  have hNormSumO : normalizedLogNormSum O ≤ ht (x - 1) / q := (le_div_iff₀' (by exact_mod_cast hq)).2 hO
  have h1 := normalized_log_norm_union_le (T ∪ Z ∪ P) O
  have h2 := normalized_log_norm_union_le (T ∪ Z) P
  have h3 := normalized_log_norm_union_le T Z
  linarith

end ArithmeticResults
