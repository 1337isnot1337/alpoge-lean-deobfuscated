/- Reading edition
Considers functions on valued points that are generically ratios of finite set suprema
over a subfield. Proves this class is closed under products, inverses, max, min, powers
and finite suprema and infima.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

open Filter
open scoped Classical Pointwise

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph.SupRatioRules

variable (hS : supSizeStatement) {K : Type} [Field K] (A : Subfield K)
include hS

theorem sup_value_nonneg (τ : ValuedPoint K) (S : Finset K) : 0 ≤ τ.max3 S := ((hS K S S).1 τ).1

theorem sup_value_union (τ : ValuedPoint K) (S T : Finset K) : τ.max3 (S ∪ T) = max (τ.max3 S) (τ.max3 T) :=
  ((hS K S T).1 τ).2.1

theorem sup_value_singleton (τ : ValuedPoint K) (a : K) : τ.max3 {a} = τ.v (τ.φ a) :=
  ((hS K {a} {a}).1 τ).2.2.2.1 a

theorem eventually_sup_mul (S T : Finset K) : ∀ᶠ τ in gen K, τ.max3 (S * T) = τ.max3 S * τ.max3 T :=
  (hS K S T).2.mono fun _ h => h.1

theorem eventually_sup_pos {T : Finset K} (hT : ∃ t ∈ T, t ≠ 0) : ∀ᶠ τ in gen K, 0 < τ.max3 T :=
  (hS K T T).2.mono fun _ h => h.2.2 hT

theorem eventually_sup_eq_zero {T : Finset K} (hT : ¬∃ t ∈ T, t ≠ 0) : ∀ᶠ τ in gen K, τ.max3 T = 0 :=
  (hS K T T).2.mono fun τ h => le_antisymm (not_lt.1 fun h' => hT (h.2.1 h')) (sup_value_nonneg hS τ T)

omit hS in
theorem mul_subset_of_subset {S T : Finset K} (hS' : (S : Set K) ⊆ A) (hT : (T : Set K) ⊆ A) :
    ((S * T : Finset K) : Set K) ⊆ A := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 (Finset.mem_coe.1 hx)
  exact A.mul_mem (hS' ha) (hT hb)

omit hS in
theorem union_subset_of_subset {S T : Finset K} (hS' : (S : Set K) ⊆ A) (hT : (T : Set K) ⊆ A) :
    ((S ∪ T : Finset K) : Set K) ⊆ A := by
  rw [Finset.coe_union]
  exact Set.union_subset hS' hT

omit hS in
theorem exists_ne_zero_mul {T T' : Finset K} (hT : ∃ t ∈ T, t ≠ 0) (hT' : ∃ t ∈ T', t ≠ 0) :
    ∃ t ∈ T * T', t ≠ 0 := by
  obtain ⟨t, ht, h0⟩ := hT
  obtain ⟨t', ht', hTNe⟩ := hT'
  exact ⟨t * t', Finset.mul_mem_mul ht ht', mul_ne_zero h0 hTNe⟩

omit hS in
theorem sup_ratio_congr_eventually {f g : ValuedPoint K → ℝ} (hf : IsRatioOfValuationSuprema A f) (h : ∀ᶠ τ in gen K, f τ = g τ) : IsRatioOfValuationSuprema A g := by
  obtain ⟨S, T, hS', hT, ht, hf⟩ := hf
  exact ⟨S, T, hS', hT, ht, (hf.and h).mono fun τ h => h.2 ▸ h.1⟩

theorem eventually_nonneg {f : ValuedPoint K → ℝ} (hf : IsRatioOfValuationSuprema A f) : ∀ᶠ τ in gen K, 0 ≤ f τ := by
  obtain ⟨S, T, -, -, -, hf⟩ := hf
  exact hf.mono fun τ h => h ▸ div_nonneg (sup_value_nonneg hS τ S) (sup_value_nonneg hS τ T)

theorem eventually_sup_value_singleton_one : ∀ᶠ τ in gen K, τ.max3 {1} = 1 :=
  gen_eventuallyRingHom.one.mono fun τ h => by rw [sup_value_singleton hS, h, map_one]

theorem supRatio_atom (f : ∀ τ : ValuedPoint K, τ.k) (hf : IsRegularFamily2 A f) : IsRatioOfValuationSuprema A fun τ => τ.v (f τ) := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨{a}, {1}, by simp [ha], by simp, ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [hf, eventually_sup_value_singleton_one hS] with τ h1 h2
  rw [h2, div_one, sup_value_singleton hS, h1]

theorem monomial_zero2 : IsRatioOfValuationSuprema A fun _ => (0 : ℝ) := by
  refine ⟨{0}, {1}, by simp, by simp,
    ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [eventually_sup_eq_zero hS (T := {0}) (by simp)] with τ h
  rw [h, zero_div]

theorem sup_ratio_one : IsRatioOfValuationSuprema A fun _ => (1 : ℝ) := by
  refine ⟨{1}, {1}, by simp, by simp,
    ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [eventually_sup_value_singleton_one hS] with τ h
  rw [h, div_one]

theorem sup_ratio_mul {f g : ValuedPoint K → ℝ} (hf : IsRatioOfValuationSuprema A f) (hg : IsRatioOfValuationSuprema A g) : IsRatioOfValuationSuprema A fun τ => f τ * g τ := by
  obtain ⟨S, T, hSA, hTSpec21, ht, hf⟩ := hf
  obtain ⟨S', T', hSBound6, hTEq2, ht', hg⟩ := hg
  refine ⟨S * S', T * T', mul_subset_of_subset A hSA hSBound6, mul_subset_of_subset A hTSpec21 hTEq2, exists_ne_zero_mul ht ht', ?_⟩
  filter_upwards [hf, hg, eventually_sup_mul hS S S', eventually_sup_mul hS T T'] with τ h1 h2 h3 h4
  rw [h1, h2, h3, h4, div_mul_div_comm]

theorem sup_ratio_inv {f : ValuedPoint K → ℝ} (hf : IsRatioOfValuationSuprema A f) : IsRatioOfValuationSuprema A fun τ => (f τ)⁻¹ := by
  obtain ⟨S, T, hSA, hTSpec21, ht, hf'⟩ := hf
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · exact ⟨T, S, hTSpec21, hSA, hs, hf'.mono fun τ h => by show (f τ)⁻¹ = _; rw [h, inv_div]⟩
  · refine sup_ratio_congr_eventually A (monomial_zero2 hS A) ?_
    filter_upwards [hf', eventually_sup_eq_zero hS hs] with τ h1 h2
    rw [h1, h2, zero_div, inv_zero]

theorem sup_ratio_max {f g : ValuedPoint K → ℝ} (hf : IsRatioOfValuationSuprema A f) (hg : IsRatioOfValuationSuprema A g) :
    IsRatioOfValuationSuprema A fun τ => max (f τ) (g τ) := by
  obtain ⟨S, T, hSA, hTSpec21, ht, hf⟩ := hf
  obtain ⟨S', T', hSBound6, hTEq2, ht', hg⟩ := hg
  refine ⟨S * T' ∪ S' * T, T * T', union_subset_of_subset A (mul_subset_of_subset A hSA hTEq2) (mul_subset_of_subset A hSBound6 hTSpec21),
    mul_subset_of_subset A hTSpec21 hTEq2, exists_ne_zero_mul ht ht', ?_⟩
  filter_upwards [hf, hg, eventually_sup_mul hS S T', eventually_sup_mul hS S' T, eventually_sup_mul hS T T',
    eventually_sup_pos hS ht, eventually_sup_pos hS ht'] with τ h1 h2 h3 h4 h5 hb hd
  rw [h1, h2, sup_value_union hS, h3, h4, h5, ← max_div_div_right (mul_pos hb hd).le,
    mul_div_mul_right _ _ hd.ne', mul_comm (τ.max3 T) (τ.max3 T'), mul_div_mul_right _ _ hb.ne']

omit hS in
theorem min_eq_inv_max_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : min a b = (max a⁻¹ b⁻¹)⁻¹ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (inv_anti₀ ha h), inv_inv]
  · rw [min_eq_right h, max_eq_right (inv_anti₀ hb h), inv_inv]

theorem supRatio_min {f g : ValuedPoint K → ℝ} (hf : IsRatioOfValuationSuprema A f) (hg : IsRatioOfValuationSuprema A g) :
    IsRatioOfValuationSuprema A fun τ => min (f τ) (g τ) := by
  obtain ⟨S, T, hSA, hTSpec21, ht, hf'⟩ := id hf
  obtain ⟨S', T', hSBound6, hTEq2, ht', hg'⟩ := id hg
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · by_cases hs' : ∃ s ∈ S', s ≠ 0
    · refine sup_ratio_congr_eventually A (sup_ratio_inv hS A (sup_ratio_max hS A (sup_ratio_inv hS A hf) (sup_ratio_inv hS A hg))) ?_
      filter_upwards [hf', hg', eventually_sup_pos hS hs, eventually_sup_pos hS hs', eventually_sup_pos hS ht,
        eventually_sup_pos hS ht'] with τ h1 h2 p1 p2 hPos65 hSucc
      rw [min_eq_inv_max_inv (h1 ▸ div_pos p1 hPos65) (h2 ▸ div_pos p2 hSucc)]
    · refine sup_ratio_congr_eventually A (monomial_zero2 hS A) ?_
      filter_upwards [hg', eventually_sup_eq_zero hS hs', eventually_nonneg hS A hf] with τ h1 h2 h3
      rw [h1, h2, zero_div, min_eq_right h3]
  · refine sup_ratio_congr_eventually A (monomial_zero2 hS A) ?_
    filter_upwards [hf', eventually_sup_eq_zero hS hs, eventually_nonneg hS A hg] with τ h1 h2 h3
    rw [h1, h2, zero_div, min_eq_left h3]

theorem supRatio_pow {f : ValuedPoint K → ℝ} (hf : IsRatioOfValuationSuprema A f) (n : ℕ) : IsRatioOfValuationSuprema A fun τ => f τ ^ n := by
  induction n with
  | zero => exact sup_ratio_congr_eventually A (sup_ratio_one hS A) (Eventually.of_forall fun τ => (pow_zero _).symm)
  | succ n ih => exact sup_ratio_congr_eventually A (sup_ratio_mul hS A ih hf) (Eventually.of_forall fun τ => (pow_succ _ _).symm)

theorem sup_ratio_finset_prod (ι : Type) (s : Finset ι) (f : ι → ValuedPoint K → ℝ) (hf : ∀ i ∈ s, IsRatioOfValuationSuprema A (f i)) :
    IsRatioOfValuationSuprema A fun τ => ∏ i ∈ s, f i τ := by
  induction s using Finset.induction_on with
  | empty => exact sup_ratio_congr_eventually A (sup_ratio_one hS A) (Eventually.of_forall fun τ => Finset.prod_empty.symm)
  | insert a s ha ih =>
    refine sup_ratio_congr_eventually A (sup_ratio_mul hS A (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))) ?_
    exact Eventually.of_forall fun τ => by rw [Finset.prod_insert ha]

theorem sup_ratio_finite_i_sup (ι : Type) [Finite ι] (f : ι → ValuedPoint K → ℝ) (hf : ∀ i, IsRatioOfValuationSuprema A (f i)) :
    IsRatioOfValuationSuprema A fun τ => ⨆ i, f i τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact sup_ratio_congr_eventually A (monomial_zero2 hS A) (Eventually.of_forall fun τ => (Real.iSup_of_isEmpty _).symm)
  · have : Fintype ι := Fintype.ofFinite ι
    have key : ∀ (s : Finset ι) (hs : s.Nonempty), IsRatioOfValuationSuprema A fun τ => s.sup' hs fun i => f i τ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact sup_ratio_congr_eventually A (hf a) (Eventually.of_forall fun τ => (Finset.sup'_singleton _).symm)
      | cons a s ha hs ih =>
        refine sup_ratio_congr_eventually A (sup_ratio_max hS A (hf a) ih) (Eventually.of_forall fun τ => ?_)
        rw [Finset.sup'_cons hs]
    exact sup_ratio_congr_eventually A (key Finset.univ Finset.univ_nonempty)
      (Eventually.of_forall fun τ => Finset.sup'_univ_eq_ciSup _)

theorem sup_ratio_finite_i_inf (ι : Type) [Finite ι] (f : ι → ValuedPoint K → ℝ) (hf : ∀ i, IsRatioOfValuationSuprema A (f i)) :
    IsRatioOfValuationSuprema A fun τ => ⨅ i, f i τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact sup_ratio_congr_eventually A (monomial_zero2 hS A) (Eventually.of_forall fun τ => (Real.iInf_of_isEmpty _).symm)
  · have : Fintype ι := Fintype.ofFinite ι
    have key : ∀ (s : Finset ι) (hs : s.Nonempty), IsRatioOfValuationSuprema A fun τ => s.inf' hs fun i => f i τ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact sup_ratio_congr_eventually A (hf a) (Eventually.of_forall fun τ => (Finset.inf'_singleton _).symm)
      | cons a s ha hs ih =>
        refine sup_ratio_congr_eventually A (supRatio_min hS A (hf a) ih) (Eventually.of_forall fun τ => ?_)
        rw [Finset.inf'_cons hs]
    exact sup_ratio_congr_eventually A (key Finset.univ Finset.univ_nonempty)
      (Eventually.of_forall fun τ => Finset.inf'_univ_eq_ciInf _)

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph.SupRatioRules

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

open SupRatioRules in
theorem ratio_rules_statement_holds : ratioRulesStatement := fun hS _ _ A =>
  { congr := fun _ _ hf h => sup_ratio_congr_eventually A hf h
    atom := supRatio_atom hS A
    zero := monomial_zero2 hS A
    one := sup_ratio_one hS A
    mul := fun _ _ => sup_ratio_mul hS A
    inv := fun _ => sup_ratio_inv hS A
    pow := fun _ n hf => supRatio_pow hS A hf n
    max := fun _ _ => sup_ratio_max hS A
    min := fun _ _ => supRatio_min hS A
    prod := sup_ratio_finset_prod hS A
    sup := sup_ratio_finite_i_sup hS A
    inf := sup_ratio_finite_i_inf hS A }

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
