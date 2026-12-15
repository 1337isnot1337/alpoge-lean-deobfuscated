/- Reading edition
Bounds the log root discriminant of a Galois extension of bounded degree by that of the
base field, the normalized log norms of ramified primes, and the log of the degree bound.
-/

module
public import P.AbelianHeights.T.TorsionFieldDiscriminantHeight
public import P.AbelianHeights.R.RootDiscriminantBoundAssemblyPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain Module

private lemma log_root_discr_le_of_unramified_outside (D : ℕ) (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra F L] [IsGalois F L] (hD : finrank F L ≤ D)
    (S : Finset (Ideal (𝓞 F)))
    (hS : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S → Algebra.IsUnramifiedIn (𝓞 L) w) :
    Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      Real.log |(discr F : ℝ)| / finrank ℚ F +
        (1 / (finrank ℚ F : ℝ)) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D := by
  classical
  have h : logNormDifferentBound := log_different_bound_of_dvd (different_dvd_of_exponent_bound
    (different_exponent_bound trace_congruence_local trace_divisible_of_different
      comap_pow_le_under_pow exists_local_uniformizer_elem))
  have hNeBot : ∀ w ∈ S.filter (· ≠ ⊥), w ≠ ⊥ := fun w hw => (Finset.mem_filter.mp hw).2
  have hOutside : ∀ w : Ideal (𝓞 F), w.IsPrime → w ≠ ⊥ → w ∉ S.filter (· ≠ ⊥) →
      Algebra.IsUnramifiedIn (𝓞 L) w := fun w hw hNonzero hnot =>
    hS w hw hNonzero (fun hmem => hnot (Finset.mem_filter.mpr ⟨hmem, hNonzero⟩))
  have key := h F L (S.filter (· ≠ ⊥)) hNeBot hOutside
  have hsum : ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun w _ _ => Real.log_natCast_nonneg _)
  have hDiscr :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have hRankPos : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have hRankMul : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have hAbsDiscr : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, hDiscr]
    push_cast
    ring
  have hLogDiscr : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [hAbsDiscr, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hLogLe : Real.log (finrank F L) ≤ Real.log D :=
    Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hD)
  rw [hRankMul] at key
  push_cast at key
  rw [hLogDiscr, hRankMul]
  push_cast
  have hRankPosReal : (0 : ℝ) < finrank ℚ F := by exact_mod_cast hRankPos
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  have hMain : (Real.log |(discr F : ℝ)| / finrank ℚ F +
      1 / (finrank ℚ F : ℝ) * ∑ w ∈ S, Real.log (Ideal.absNorm w) + Real.log D) *
        ((finrank ℚ F : ℝ) * finrank F L) =
      finrank F L * Real.log |(discr F : ℝ)| + finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w)
        + (finrank ℚ F : ℝ) * finrank F L * Real.log D := by
    field_simp
  rw [hMain]
  have h1 : (finrank ℚ F : ℝ) * finrank F L * Real.log (finrank F L) ≤
      (finrank ℚ F : ℝ) * finrank F L * Real.log D :=
    mul_le_mul_of_nonneg_left hLogLe (by positivity)
  have h2 : (finrank F L : ℝ) * ∑ w ∈ S.filter (· ≠ ⊥), Real.log (Ideal.absNorm w) ≤
      finrank F L * ∑ w ∈ S, Real.log (Ideal.absNorm w) :=
    mul_le_mul_of_nonneg_left hsum hn'.le
  linarith

theorem root_discriminant_bound_holds : FaltingsHeightBounds.TorsionDiscriminantFactorialHolds := by
  intro D d K L _ _ hKL _ hL S hS
  change _ ≤ _ + FaltingsHeightBounds.discriminantFactorialTerm D
  rw [FaltingsHeightBounds.discriminantFactorialTerm]
  obtain ⟨L', hLLe, _, hNormal, hstab, hfix⟩ := exists_closure_factorial_degree K L hKL
  have : NumberField L' := { }
  have hKLe : K ≤ L' := hKL.trans hLLe
  obtain ⟨T, hT, hTSpec⟩ := prime_support_log_norm_le K D.factorial D.factorial_ne_zero
  let : Algebra K L' := (IntermediateField.inclusion hKLe).toRingHom.toAlgebra
  have : IsGalois K L' := isGalois_of_le_of_cond K L' hKLe hstab
  have : IsScalarTower ℚ K L' := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have hFinrankPos : 0 < finrank ℚ K := Module.finrank_pos
  have hFinrankLeFact : finrank K L' ≤ D.factorial := by
    have h := Module.finrank_mul_finrank ℚ K L'
    have h1 : finrank K L' ≤ finrank ℚ L' := by
      rw [← h]
      exact Nat.le_mul_of_pos_left _ hFinrankPos
    exact h1.trans (hNormal.trans (Nat.factorial_le hL))
  classical
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ (S ∪ T).image (·.asIdeal) →
      Algebra.IsUnramifiedIn (𝓞 L') w := by
    intro w hw hNonzero hnot
    let v : HeightOneSpectrum (𝓞 K) := ⟨w, hw, hNonzero⟩
    have hvNotS : v ∉ S := fun hWitness => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_left _ hWitness, rfl⟩)
    have hvNotT : v ∉ T := fun hWitness => hnot (Finset.mem_image.2 ⟨v, Finset.mem_union_right _ hWitness, rfl⟩)
    have hFactNotMem : ((D.factorial : ℕ) : 𝓞 K) ∉ v.asIdeal := fun h => hvNotT (hT v h)
    exact isUnramifiedIn_of_fixed_condition K L' hKLe hstab v (hfix v (hS v hvNotS hFactNotMem))
  have key := log_root_discr_le_of_unramified_outside D.factorial K L' hFinrankLeFact ((S ∪ T).image (·.asIdeal)) hunr
  have hImageSum : ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) :=
    Finset.sum_image_le_of_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hUnionSum : ∑ v ∈ S ∪ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_union_inter]
    have : 0 ≤ ∑ v ∈ S ∩ T, Real.log (Ideal.absNorm v.asIdeal) :=
      Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    linarith
  have hmono : Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      Real.log |(discr L' : ℝ)| / finrank ℚ L' := by
    let : Algebra L L' := (IntermediateField.inclusion hLLe).toRingHom.toAlgebra
    exact log_root_discr_le_of_extension L L'
  have hKr : (0 : ℝ) < finrank ℚ K := by exact_mod_cast hFinrankPos
  have hT' : (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) ≤
      Real.log D.factorial := by
    rw [one_div_mul_eq_div, div_le_iff₀ hKr]
    linarith
  have hsplit : (1 / (finrank ℚ K : ℝ)) *
      ∑ w ∈ (S ∪ T).image (·.asIdeal), Real.log (Ideal.absNorm w) ≤
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hImageSum.trans hUnionSum) (by positivity)
  have hDefEq : normalizedLogNormDiscriminant K S = Real.log |(discr K : ℝ)| / finrank ℚ K +
      (1 / (finrank ℚ K : ℝ)) * ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := by
    rw [normalizedLogNormDiscriminant]
    field_simp
    ring
  linarith

end ArithmeticCore.AbelianHeights2
