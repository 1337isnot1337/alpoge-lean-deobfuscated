/- Reading edition
Constructs the analytic map from ordered roots to coefficients and proves nearby monic
complex polynomials admit root lists close to any prescribed ordering.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2.RootMonodromy

private lemma coeff_monicPolynomial {d : ℕ} (b : Fin d → ℂ) (j : Fin d) : (monicPolyOfCoeffs b).coeff j = b j := by
  simp [monicPolyOfCoeffs, coeff_X_pow, Fin.val_inj, j.isLt.ne]

private lemma monic_and_natDegree_monicPolynomial {d : ℕ} (b : Fin d → ℂ) : (monicPolyOfCoeffs b).Monic ∧ (monicPolyOfCoeffs b).natDegree = d := by
  have h := degree_sum_fin_lt b
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [monicPolyOfCoeffs, natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow])]
  simp

private lemma monicPolynomial_injective {d : ℕ} : Function.Injective (monicPolyOfCoeffs (d := d)) := by
  intro b b' h
  funext j
  have := congrArg (fun p : ℂ[X] => p.coeff j) h
  simpa [coeff_monicPolynomial] using this

private def coeffs7 {d : ℕ} (y : Fin d → ℂ) : Fin d → ℂ := fun i => (∏ j, (X - C (y j))).coeff i

private lemma monic_polynomial_of_root_coefficients {d : ℕ} (y : Fin d → ℂ) : monicPolyOfCoeffs (coeffs7 y) = ∏ i, (X - C (y i)) := by
  have hm : (∏ i, (X - C (y i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)
  have hd : (∏ i, (X - C (y i))).natDegree = d := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (y i)]
    simp
  have hs := hm.as_sum
  rw [hd] at hs
  rw [hs, monicPolyOfCoeffs]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun i => C ((∏ i, (X - C (y i))).coeff i) * X ^ i) d

private lemma analytic_linear_product_coeff {d : ℕ} (n : ℕ) :
    AnalyticOnNhd ℂ (fun y : Fin d → ℂ => (∏ i, (X - C (y i))).coeff n) univ := by
  have key := Finset.prod_induction (s := Finset.univ) (fun i : Fin d => fun y : Fin d → ℂ => X - C (y i))
    (fun P : (Fin d → ℂ) → ℂ[X] => ∀ n, AnalyticOnNhd ℂ (fun y => (P y).coeff n) univ) ?_ ?_ ?_
  · simpa only [Finset.prod_apply] using key n
  · intro P Q hP hQ m
    simp only [Pi.mul_apply, coeff_mul]
    exact Finset.analyticOnNhd_fun_sum _ fun (k : ℕ × ℕ) _ => (hP k.1).mul (hQ k.2)
  · intro m
    simp only [Pi.one_apply]
    exact analyticOnNhd_const
  · intro i _ m
    by_cases hm : m = 0
    · subst hm
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero]
      exact analyticOnNhd_const.sub ((ContinuousLinearMap.proj i : (Fin d → ℂ) →L[ℂ] ℂ).analyticOnNhd _)
    · simp only [coeff_sub, coeff_C, hm, ite_false, sub_zero]
      exact analyticOnNhd_const

private lemma analytic_coefficients_of_roots {d : ℕ} : AnalyticOnNhd ℂ (coeffs7 (d := d)) univ :=
  AnalyticOnNhd.pi (f := fun (i : Fin d) (y : Fin d → ℂ) => (∏ j, (X - C (y j))).coeff i)
    fun i => analytic_linear_product_coeff (i : ℕ)

private lemma exists_roots_factorization2 {d : ℕ} (b : Fin d → ℂ) : ∃ y : Fin d → ℂ, monicPolyOfCoeffs b = ∏ i, (X - C (y i)) := by
  obtain ⟨hm, hd⟩ := monic_and_natDegree_monicPolynomial b
  have hc : (monicPolyOfCoeffs b).roots.card = d := IsAlgClosed.card_roots_eq_natDegree.trans hd
  have hp := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (hc.trans hd.symm)
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = (monicPolyOfCoeffs b).roots := ⟨_, Multiset.coe_toList _⟩
  rw [← hl] at hc hp
  rw [Multiset.coe_card] at hc
  refine ⟨fun i => l.get (Fin.cast hc.symm i), ?_⟩
  rw [← hp, Multiset.map_coe, Multiset.prod_coe]
  exact (Fin.prod_univ_fun_getElem l (fun a => X - C a)).symm.trans
    (Equiv.prod_comp (finCongr hc.symm) (fun j => X - C (l.get j))).symm

private lemma norm_root_le_one_add_sum_coeff {d : ℕ} (b : Fin d → ℂ) {z : ℂ} (hz : (monicPolyOfCoeffs b).IsRoot z) :
    ‖z‖ ≤ 1 + ∑ i, ‖b i‖ := by
  cases d with
  | zero => simp [monicPolyOfCoeffs, IsRoot] at hz
  | succ n =>
    rcases le_or_gt ‖z‖ 1 with h | h
    · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (b i)]
    · have hz' : z ^ (n + 1) = -∑ i, b i * z ^ (i : ℕ) := by
        simp [IsRoot, monicPolyOfCoeffs, eval_finsetSum] at hz
        linear_combination hz
      have h1 : ‖z‖ ^ n * ‖z‖ ≤ ‖z‖ ^ n * ∑ i, ‖b i‖ := by
        rw [← pow_succ, ← norm_pow, hz', norm_neg, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_pow, mul_comm]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.le (by omega)) (norm_nonneg _)
      have := le_of_mul_le_mul_left h1 (by positivity)
      linarith

private lemma exists_perm_of_linear_products_eq {d : ℕ} (a c : Fin d → ℂ)
    (h : ∏ i, (X - C (a i)) = ∏ i, (X - C (c i))) : ∃ σ : Equiv.Perm (Fin d), a ∘ σ = c := by
  classical
  have hroots : ∀ e : Fin d → ℂ, (∏ i, (X - C (e i))).roots = Multiset.map e Finset.univ.val := by
    intro e
    have hf : (fun i => X - C (e i)) = (fun z => X - C z) ∘ e := rfl
    rw [Finset.prod_eq_multiset_prod, hf, ← Multiset.map_map, roots_multiset_prod_X_sub_C]
  have hm := congrArg Polynomial.roots h
  rw [hroots, hroots] at hm
  have hcard : ∀ z, Fintype.card {i // c i = z} = Fintype.card {i // a i = z} := by
    intro z
    have := congrArg (Multiset.count z) hm
    simp only [Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [eq_comm, Finset.card, Finset.filter_val] using this.symm
  let e : ∀ z, {i // c i = z} ≃ {i // a i = z} := fun z => Fintype.equivOfCardEq (hcard z)
  refine ⟨(Equiv.sigmaFiberEquiv c).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv a)), ?_⟩
  funext i
  simp [Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight]
  exact (e (c i) ⟨i, rfl⟩).2

private lemma eventually_exists_nearby_roots {d : ℕ} (b y : Fin d → ℂ) (hy : monicPolyOfCoeffs b = ∏ i, (X - C (y i)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ b' in 𝓝 b, ∃ y' : Fin d → ℂ, monicPolyOfCoeffs b' = ∏ i, (X - C (y' i)) ∧ ‖y' - y‖ < δ := by
  by_contra hNonzero
  rw [Filter.not_eventually] at hNonzero
  obtain ⟨bs, hbs, hBsProp⟩ := exists_seq_forall_of_frequently hNonzero
  choose rootSeq hPolyEq9 using fun n => exists_roots_factorization2 (bs n)
  obtain ⟨C0, hC0Bound⟩ := isBounded_iff_forall_norm_le.1 (isBounded_range_of_tendsto bs hbs)
  have hC0Nonneg : 0 ≤ C0 := (norm_nonneg _).trans (hC0Bound _ (mem_range_self 0))
  have hRoots : ∀ n i, (monicPolyOfCoeffs (bs n)).IsRoot (rootSeq n i) := by
    intro n i
    rw [hPolyEq9 n, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hbound : ∀ n, rootSeq n ∈ closedBall (0 : Fin d → ℂ) (1 + d * C0) := by
    intro n
    rw [mem_closedBall_zero_iff]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (norm_root_le_one_add_sum_coeff _ (hRoots n i)).trans ?_
    gcongr
    calc ∑ j, ‖bs n j‖ ≤ ∑ _j : Fin d, C0 :=
          Finset.sum_le_sum fun j _ => (norm_le_pi_norm (bs n) j).trans (hC0Bound _ (mem_range_self n))
      _ = d * C0 := by simp
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall hbound
  have hGatherEq : ∀ n, coeffs7 (rootSeq n) = bs n := fun n => monicPolynomial_injective ((monic_polynomial_of_root_coefficients _).trans (hPolyEq9 n).symm)
  have hva : coeffs7 a = b := by
    have h1 : Tendsto (fun n => coeffs7 (rootSeq (φ n))) atTop (𝓝 (coeffs7 a)) :=
      (analytic_coefficients_of_roots.continuous.tendsto a).comp hlim
    have h2 : Tendsto (fun n => coeffs7 (rootSeq (φ n))) atTop (𝓝 b) :=
      (hbs.comp hφ.tendsto_atTop).congr fun n => (hGatherEq (φ n)).symm
    exact tendsto_nhds_unique h1 h2
  have hProdEq : ∏ i, (X - C (a i)) = ∏ i, (X - C (y i)) := by rw [← monic_polynomial_of_root_coefficients, hva, hy]
  obtain ⟨σ, hσ⟩ := exists_perm_of_linear_products_eq a y hProdEq
  have hTendsto : Tendsto (fun n => rootSeq (φ n) ∘ σ) atTop (𝓝 y) := by
    rw [← hσ]
    exact ((continuous_pi fun i => continuous_apply (σ i)).tendsto a).comp hlim
  obtain ⟨n, hn⟩ := (hTendsto.eventually (ball_mem_nhds y hδ)).exists
  refine hBsProp (φ n) ⟨rootSeq (φ n) ∘ σ, ?_, by simpa [dist_eq_norm] using hn⟩
  rw [hPolyEq9 (φ n)]
  exact (Equiv.prod_comp σ (fun i => X - C (rootSeq (φ n) i))).symm

theorem monic_polynomial_root_facts : monicPolynomialRootFacts := by
  intro d b
  exact ⟨(monic_and_natDegree_monicPolynomial b).1, (monic_and_natDegree_monicPolynomial b).2, ⟨coeffs7, analytic_coefficients_of_roots, monic_polynomial_of_root_coefficients⟩,
    fun b' h => monicPolynomial_injective h, fun y hy δ hδ => eventually_exists_nearby_roots b y hy hδ⟩

end ArithmeticCore.MilnorWood2.RootMonodromy
