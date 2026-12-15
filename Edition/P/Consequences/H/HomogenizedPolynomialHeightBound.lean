/- Reading edition
Homogenizes an integer polynomial and pairs it with a power of the extra variable to bound
evaluation height using total degree and absolute coefficient sum.
-/

module
public import P.Consequences.E.EllipticTorsionHeightStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.EllipticHeightBounds

open MvPolynomial Height Real Module NumberField

variable {K : Type} [Field K] {ι : Type}

private noncomputable def homogenizeExponent (D : ℕ) (m : ι →₀ ℕ) : Option ι →₀ ℕ :=
  m.mapDomain some + Finsupp.single none (D - m.degree)

private lemma homogenize_exponent_some (D : ℕ) (m : ι →₀ ℕ) (i : ι) : homogenizeExponent D m (some i) = m i := by
  simp [homogenizeExponent, Finsupp.mapDomain_apply_of_injective (Option.some_injective ι) m i]

private lemma homogenize_exponent_injective (D : ℕ) : Function.Injective (homogenizeExponent (ι := ι) D) := by
  intro m m' h
  ext i
  rw [← homogenize_exponent_some D m i, ← homogenize_exponent_some D m' i, h]

private lemma homogenize_exponent_degree {D : ℕ} {m : ι →₀ ℕ} (hm : m.degree ≤ D) :
    (homogenizeExponent D m).degree = D := by
  simp only [homogenizeExponent, map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
  omega

private noncomputable def homogenizeInt (P : MvPolynomial ι ℤ) : MvPolynomial (Option ι) K :=
  ∑ m ∈ P.support, monomial (homogenizeExponent P.totalDegree m) (P.coeff m : K)

private lemma homogenize_int_is_homogeneous (P : MvPolynomial ι ℤ) :
    (homogenizeInt (K := K) P).IsHomogeneous P.totalDegree :=
  IsHomogeneous.sum _ _ _ fun _ hm =>
    isHomogeneous_monomial _ (homogenize_exponent_degree (le_totalDegree hm))

private lemma homogenize_exponent_prod_one (D : ℕ) (m : ι →₀ ℕ) (α : ι → K) :
    (homogenizeExponent D m).prod (fun n e => (fun i : Option ι => i.elim 1 α) n ^ e) =
      m.prod fun i e => α i ^ e := by
  rw [homogenizeExponent, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [Finsupp.prod_single_index, Option.elim_none, Option.elim_some, one_pow, pow_zero, mul_one]

private lemma eval_homogenize_int_one (P : MvPolynomial ι ℤ) (α : ι → K) :
    eval (fun i : Option ι => i.elim 1 α) (homogenizeInt P) = aeval α P := by
  rw [homogenizeInt, map_sum, aeval_def, eval₂_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, homogenize_exponent_prod_one, Finsupp.prod]
  simp

private lemma coeff_homogenize_int (P : MvPolynomial ι ℤ) (m : ι →₀ ℕ) :
    (homogenizeInt (K := K) P).coeff (homogenizeExponent P.totalDegree m) = (P.coeff m : K) := by
  classical
  rw [homogenizeInt, coeff_sum]
  simp_rw [coeff_monomial, (homogenize_exponent_injective _).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, Int.cast_zero]

open scoped Classical in
private lemma support_homogenize_int_subset (P : MvPolynomial ι ℤ) :
    (homogenizeInt (K := K) P).support ⊆ P.support.image (homogenizeExponent P.totalDegree) := by
  classical
  refine support_sum.trans (Finset.biUnion_subset.mpr fun m hm => ?_)
  exact (support_monomial_subset).trans (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hm))

private lemma map_int_cast_le_abs (v : AbsoluteValue K ℝ) (n : ℤ) : v (n : K) ≤ |(n : ℝ)| := by
  have hEstimate20 : ∀ k : ℕ, v (k : K) ≤ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      calc v ((k : K) + 1) ≤ v k + v 1 := v.add_le _ _
        _ ≤ k + 1 := by rw [map_one]; linarith
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using hEstimate20 k
  · simpa [map_neg_eq_map] using hEstimate20 k

open scoped Classical in
private lemma homogenize_coeff_sum_le (v : AbsoluteValue K ℝ) (P : MvPolynomial ι ℤ) :
    (AddMonoidAlgebra.coeff (homogenizeInt (K := K) P)).sum (fun _ c => v c) ≤
      ∑ m ∈ P.support, |(P.coeff m : ℝ)| := by
  classical
  calc (AddMonoidAlgebra.coeff (homogenizeInt (K := K) P)).sum (fun _ c => v c)
      = ∑ d ∈ (homogenizeInt (K := K) P).support, v ((homogenizeInt (K := K) P).coeff d) := rfl
    _ ≤ ∑ d ∈ P.support.image (homogenizeExponent P.totalDegree), v ((homogenizeInt (K := K) P).coeff d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (support_homogenize_int_subset P) fun _ _ _ => by positivity
    _ = ∑ m ∈ P.support, v ((P.coeff m : ℤ) : K) := by
        rw [Finset.sum_image fun a _ b _ h => homogenize_exponent_injective _ h]
        simp_rw [coeff_homogenize_int]
    _ ≤ ∑ m ∈ P.support, |(P.coeff m : ℝ)| := Finset.sum_le_sum fun m _ => map_int_cast_le_abs v _

private noncomputable def homogeneousPair (P : MvPolynomial ι ℤ) : Fin 2 → MvPolynomial (Option ι) K :=
  ![homogenizeInt P, X none ^ P.totalDegree]

private lemma homogeneous_pair_is_homogeneous (P : MvPolynomial ι ℤ) (j : Fin 2) :
    (homogeneousPair (K := K) P j).IsHomogeneous P.totalDegree := by
  fin_cases j
  · exact homogenize_int_is_homogeneous P
  · simpa [homogeneousPair] using (isHomogeneous_X K (none : Option ι)).pow P.totalDegree

private lemma eval_homogeneous_pair_one (P : MvPolynomial ι ℤ) (α : ι → K) :
    (fun j => eval (fun i : Option ι => i.elim 1 α) (homogeneousPair P j)) = ![aeval α P, 1] := by
  ext j
  fin_cases j
  · simp [homogeneousPair, eval_homogenize_int_one]
  · simp [homogeneousPair]

private lemma homogenize_coeff_is_int (P : MvPolynomial ι ℤ) {d : Option ι →₀ ℕ}
    (hd : d ∈ (homogenizeInt (K := K) P).support) : ∃ n : ℤ, (homogenizeInt (K := K) P).coeff d = n := by
  classical
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (support_homogenize_int_subset P hd)
  exact ⟨_, coeff_homogenize_int P m⟩

private lemma coeff_sum_X_pow_eq_one (v : AbsoluteValue K ℝ) (i : Option ι) (D : ℕ) :
    (AddMonoidAlgebra.coeff (X i ^ D : MvPolynomial (Option ι) K)).sum (fun _ c => v c) = 1 := by
  classical
  change ∑ d ∈ (X i ^ D : MvPolynomial (Option ι) K).support, v ((X i ^ D : MvPolynomial (Option ι) K).coeff d) = 1
  rw [X_pow_eq_monomial, support_monomial, ite_eq_right one_ne_zero, Finset.sum_singleton, coeff_monomial,
    ite_eq_left rfl, map_one]

private lemma homogeneous_pair_coeff_is_int (P : MvPolynomial ι ℤ) (j : Fin 2) {d : Option ι →₀ ℕ}
    (hd : d ∈ (homogeneousPair (K := K) P j).support) : ∃ n : ℤ, (homogeneousPair (K := K) P j).coeff d = n := by
  classical
  fin_cases j
  · exact homogenize_coeff_is_int P hd
  · simp only [homogeneousPair, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hd ⊢
    rw [coeff_X_pow]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

variable [NumberField K]

private lemma pair_mul_height_bound_le_coeff_sum (P : MvPolynomial ι ℤ) (hS : 1 ≤ ∑ m ∈ P.support, |(P.coeff m : ℝ)|) :
    max (mulHeightBound (homogeneousPair (K := K) P)) 1 ≤ (∑ m ∈ P.support, |(P.coeff m : ℝ)|) ^ finrank ℚ K := by
  set S := ∑ m ∈ P.support, |(P.coeff m : ℝ)|
  have hPowBound8 : 1 ≤ S ^ finrank ℚ K := one_le_pow₀ hS
  refine max_le ?_ hPowBound8
  rw [mulHeightBound_eq]
  have hnon : (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K),
      ⨆ j, max (⨆ s : (homogeneousPair (K := K) P j).support, v.val ((homogeneousPair (K := K) P j).coeff s)) 1) = 1 := by
    calc _ = ∏ᶠ _ : AdmissibleAbsValues.nonarchAbsVal (K := K), (1 : ℝ) := finprod_congr fun v => ?_
      _ = 1 := finprod_one
    have hWitness := AdmissibleAbsValues.isNonarchimedean v.val v.prop
    refine le_antisymm (ciSup_le fun j => max_le (Real.iSup_le (fun s => ?_) zero_le_one) le_rfl) ?_
    · obtain ⟨n, hn⟩ := homogeneous_pair_coeff_is_int P j s.prop
      rw [hn]
      exact hWitness.apply_intCast_le_one (by simp) (map_one _) (map_neg_eq_map _)
    · exact Finite.le_ciSup_of_le 0 (le_max_right _ _)
  have hArchBound : (AdmissibleAbsValues.archAbsVal.map fun v : AbsoluteValue K ℝ =>
      ⨆ j, (AddMonoidAlgebra.coeff (homogeneousPair (K := K) P j)).sum (fun _ c => v c)).prod ≤ S ^ finrank ℚ K := by
    calc _ ≤ (AdmissibleAbsValues.archAbsVal.map fun _ : AbsoluteValue K ℝ => S).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg fun j => Finsupp.sum_nonneg' fun _ => by positivity)
            (fun v _ => ciSup_le fun j => ?_)
      _ = S ^ finrank ℚ K := by
          rw [Multiset.map_const', Multiset.prod_replicate, ← totalWeight_eq_finrank]
          rfl
    fin_cases j
    · exact homogenize_coeff_sum_le v P
    · simpa [homogeneousPair, coeff_sum_X_pow_eq_one] using hS
  rw [hnon, mul_one]
  exact hArchBound

theorem log_height_aeval_int_le : PolynomialEvalHeightBound3 := by
  intro K _ _ ι _ α P
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have hS : 1 ≤ ∑ m ∈ P.support, |(P.coeff m : ℝ)| := by
    obtain ⟨m, hm⟩ := support_nonempty.mpr hP
    calc (1 : ℝ) ≤ |(P.coeff m : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs (MvPolynomial.mem_support_iff.mp hm)
      _ ≤ _ := Finset.single_le_sum (f := fun m => |(P.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm
  have h := logHeight_eval_le (homogeneous_pair_is_homogeneous (K := K) P) (fun i : Option ι => i.elim 1 α)
  rw [eval_homogeneous_pair_one, ← logHeight₁_eq_logHeight] at h
  refine h.trans ?_
  gcongr
  calc Real.log (max (mulHeightBound (homogeneousPair (K := K) P)) 1)
      ≤ Real.log (_ ^ finrank ℚ K) :=
        Real.log_le_log (by positivity) (pair_mul_height_bound_le_coeff_sum P hS)
    _ = _ := Real.log_pow _ _

end ArithmeticResults.EllipticTorsionTheory.EllipticHeightBounds
