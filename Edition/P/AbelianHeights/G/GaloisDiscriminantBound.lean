/- Reading edition
Establishes the discriminant bound instance used for Faltings height estimates, bounding
the root discriminant of a Galois extension by the base root discriminant, ramified prime
norms and log D.
-/

module
public import P.AbelianHeights.F.FaltingsHeightUpperBounds
public import P.AbelianHeights.R.RootDiscriminantBoundAssemblyPart2

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain Module UniqueFactorizationMonoid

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
  have hDiscrEq3 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have hRankPos : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have hRankMul : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have hAbsDiscr : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, hDiscrEq3]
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

section Auxiliary50

variable {K : Type} [Field K] [NumberField K]

private lemma prime_mem_factors_of_mem {a : 𝓞 K} (ha : a ≠ 0) {w : Ideal (𝓞 K)}
    (hw : w.IsPrime) (hw0 : w ≠ ⊥) (haw : a ∈ w) :
    w ∈ (normalizedFactors (Ideal.span {a})).toFinset := by
  have hSpanTop7 : Ideal.span {a} ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hdvd : w ∣ Ideal.span {a} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr haw)
  obtain ⟨q, hq, hwq⟩ := exists_mem_normalizedFactors_of_dvd hSpanTop7
    (Ideal.prime_of_isPrime hw0 hw).irreducible hdvd
  rw [associated_iff_eq] at hwq
  rw [Multiset.mem_toFinset, hwq]
  exact hq

private lemma sum_log_norm_factors_le (n : ℕ) (hn : 0 < n) :
    ∑ w ∈ (normalizedFactors (Ideal.span {(n : 𝓞 K)})).toFinset,
        Real.log (Ideal.absNorm w) ≤ finrank ℚ K * Real.log n := by
  set T := (normalizedFactors (Ideal.span {(n : 𝓞 K)})).toFinset
  have hSpanTop7 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hn.ne'
  have hnorm : Ideal.absNorm (Ideal.span {(n : 𝓞 K)}) = n ^ finrank ℚ K := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ (𝓞 K)),
      Algebra.norm_algebraMap, RingOfIntegers.rank]
    simp
  have hProdDvd : ∏ w ∈ T, w ∣ Ideal.span {(n : 𝓞 K)} := by
    have h1 : ∏ w ∈ T, w ∣ (normalizedFactors (Ideal.span {(n : 𝓞 K)})).prod :=
      Multiset.toFinset_prod_dvd_prod _
    rwa [(associated_iff_eq.mp (prod_normalizedFactors hSpanTop7))] at h1
  have hdvd : Ideal.absNorm (∏ w ∈ T, w) ∣ n ^ finrank ℚ K := hnorm ▸ map_dvd _ hProdDvd
  have hpos : 0 < Ideal.absNorm (∏ w ∈ T, w) :=
    Nat.pos_of_dvd_of_pos hdvd (pow_pos hn _)
  have hNonzero : ∀ w ∈ T, (Ideal.absNorm w : ℝ) ≠ 0 := by
    intro w hw
    have h0 : ∏ w ∈ T, Ideal.absNorm w ≠ 0 := by rw [← map_prod]; exact hpos.ne'
    exact_mod_cast Finset.prod_ne_zero_iff.mp h0 w hw
  rw [← Real.log_prod hNonzero, ← Real.log_pow, ← Nat.cast_prod, ← map_prod]
  apply Real.log_le_log (by exact_mod_cast hpos)
  exact_mod_cast Nat.le_of_dvd (pow_pos hn _) hdvd

end Auxiliary50

theorem discriminant_bound_instance : FaltingsHeightBounds.DiscriminantBoundInstance := by
  intro D d K L _ _ _ _ _ _ hd hD S hS
  classical
  set T := (normalizedFactors (Ideal.span {((D.factorial : ℕ) : 𝓞 K)})).toFinset
  set S' := S.image (·.asIdeal) ∪ T
  have hunr : ∀ w : Ideal (𝓞 K), w.IsPrime → w ≠ ⊥ → w ∉ S' →
      Algebra.IsUnramifiedIn (𝓞 L) w := by
    intro w hw hw0 hwNotMem
    exact hS ⟨w, hw, hw0⟩ (fun h => hwNotMem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ h)))
      (fun h => hwNotMem (Finset.mem_union_right _ (prime_mem_factors_of_mem
        (by exact_mod_cast (Nat.factorial_pos D).ne') hw hw0 h)))
  have h := log_root_discr_le_of_unramified_outside D K L hD S' hunr
  have hdPos : (0 : ℝ) < d := by
    rw [← hd]; exact_mod_cast finrank_pos
  have hnpos : (0 : ℝ) < finrank K L := by exact_mod_cast finrank_pos
  have hDiscrEq3 : (finrank ℚ L : ℝ) = d * finrank K L := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd]; push_cast; ring
  rw [hDiscrEq3, hd, div_le_iff₀ (mul_pos hdPos hnpos)] at h
  have hLogNormNonneg : ∀ w : Ideal (𝓞 K), 0 ≤ Real.log (Ideal.absNorm w) := fun w =>
    Real.log_natCast_nonneg _
  have hunion : ∑ w ∈ S', Real.log (Ideal.absNorm w) ≤
      ∑ w ∈ S.image (·.asIdeal), Real.log (Ideal.absNorm w) +
        ∑ w ∈ T, Real.log (Ideal.absNorm w) := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun w _ => hLogNormNonneg w)
  have himage : ∑ w ∈ S.image (·.asIdeal), Real.log (Ideal.absNorm w) =
      ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) :=
    Finset.sum_image fun x _ y _ hxy => HeightOneSpectrum.ext hxy
  have hFactorialAux := sum_log_norm_factors_le (K := K) D.factorial (Nat.factorial_pos D)
  rw [hd] at hFactorialAux
  unfold FaltingsHeightBounds.discriminantErrorTerm
  set n : ℝ := (finrank K L : ℝ)
  set A := Real.log |(discr K : ℝ)|
  set σ := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal)
  set σ' := ∑ w ∈ S', Real.log (Ideal.absNorm w)
  set ℓ := Real.log (D.factorial : ℝ)
  set c := Real.log (D : ℝ)
  have hσ' : σ' ≤ σ + d * ℓ := by linarith
  have hℓ : 0 ≤ ℓ := Real.log_natCast_nonneg _
  have hc : 0 ≤ c := Real.log_natCast_nonneg _
  have hnLeD : n ≤ D := Nat.cast_le.mpr hD
  have h1 : (A / d + 1 / d * σ' + c) * (d * n) = n * A + n * σ' + d * n * c := by
    field_simp
  have h2 : n * σ' ≤ n * (σ + d * ℓ) := mul_le_mul_of_nonneg_left hσ' hnpos.le
  have h3 : n * d * (c + ℓ) ≤ D * d * (c + ℓ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnLeD hdPos.le) (by positivity)
  rw [h1] at h
  linarith

end ArithmeticCore.AbelianHeights2
