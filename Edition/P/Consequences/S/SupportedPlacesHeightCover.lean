/- Reading edition
Defines the finite places where the affine ratio approaches β and bounds their normalized
log-norm sum by height terms, giving a cover of supported places along a sequence.
-/

module
public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions
import P.Consequences.N.NormalizedHeightsAndPrimeSupport
import P.Consequences.A.AffineProjectiveHeightAgreement

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain StatementData ProjectiveDynamics

variable {F : Type} [Field F] [NumberField F]

private lemma le_exp_neg_one_of_lt_one {a : WithZero (Multiplicative ℤ)} (h0 : a ≠ 0)
    (h : a < 1) : a ≤ WithZero.exp (-1) := by
  rw [← WithZero.exp_log h0] at h ⊢
  rw [WithZero.exp_lt_one_iff] at h
  rw [WithZero.exp_le_exp]
  omega

open Classical in
private def approachPlaces (β : F) (x : Fin 2 → F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  if x 1 ≠ 0 ∧ x 0 ≠ β * x 1 then
    (valuationSupport (affineRatio x - β)).filter fun v ↦ v.valuation F (affineRatio x - β) < 1
  else ∅

private lemma normalized_log_height_nonneg (x : Fin 2 → F) : 0 ≤ normalizedProjectiveHeight x :=
  div_nonneg (Height.logHeight_nonneg x) (Nat.cast_nonneg _)

private lemma normalized_approachPlaces_le (β : F) (x : Fin 2 → F) :
    normalizedLogNormSum (approachPlaces β x) ≤ normalizedProjectiveHeight x + (ht β + 1) := by
  classical
  unfold approachPlaces
  split_ifs with h
  · obtain ⟨h1, h0⟩ := h
    have hy : affineRatio x - β ≠ 0 := by
      rw [affineRatio, sub_ne_zero, Ne, div_eq_iff h1]
      exact h0
    have hT := mul_normalized_log_norm_le_ht hy
      ((valuationSupport (affineRatio x - β)).filter fun v ↦ v.valuation F (affineRatio x - β) < 1) 1
      fun v hWitness ↦ le_exp_neg_one_of_lt_one (by simpa using hy) (Finset.mem_filter.mp hWitness).2
    have hsub := ht_sub_le (affineRatio x) β
    rw [affine_height_eq_projective_height F x h1] at hsub
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      norm_num at this
      linarith
    push_cast at hT
    linarith
  · simp only [normalizedLogNormSum, Finset.sum_empty, zero_div]
    have := normalized_log_height_nonneg x
    have := ht_nonneg β
    linarith

private lemma mem_approachPlaces_of_supported {β : F} {x : Fin 2 → F} {v : HeightOneSpectrum (𝓞 F)}
    (h0 : x 0 ≠ β * x 1) (hWitness : IsValuationCloseTo v β x) : v ∈ approachPlaces β x := by
  classical
  have h1 : x 1 ≠ 0 := by
    rintro h
    rw [IsValuationCloseTo, h, map_zero] at hWitness
    exact not_lt_zero hWitness
  have hy : affineRatio x - β = (x 0 - β * x 1) / x 1 := by
    rw [affineRatio]
    field_simp
  have hlt : v.valuation F (affineRatio x - β) < 1 := by
    rw [hy, map_div₀, div_lt_one₀ ((Valuation.pos_iff _).mpr h1)]
    exact hWitness
  have hDiffNeZero : affineRatio x - β ≠ 0 := by
    rw [hy]
    exact div_ne_zero (sub_ne_zero.mpr h0) h1
  simp only [approachPlaces, ne_eq, h1, h0, not_false_eq_true, and_self, ↓reduceIte,
    Finset.mem_filter, mem_valuationSupport_iff hDiffNeZero]
  exact ⟨hlt.ne, hlt⟩

theorem exists_supported_places_cover : EarlierOrbitPrimeSupportBound := by
  intro F _ _ x β N
  classical
  refine ⟨(Finset.range N).biUnion fun m ↦ approachPlaces β (x m), ?_, ?_⟩
  · induction N with
    | zero => simp [normalizedLogNormSum]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.range_add_one, Finset.biUnion_insert]
      have hu := normalized_log_norm_union_le (approachPlaces β (x N))
        ((Finset.range N).biUnion fun m ↦ approachPlaces β (x m))
      have hN := normalized_approachPlaces_le β (x N)
      push_cast
      linarith
  · intro v hWitness m hm h0 hValCond
    exact hWitness (Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr hm, mem_approachPlaces_of_supported h0 hValCond⟩)

end ArithmeticResults.HomogeneousMap
