/- Reading edition
Uses homogeneous coordinate products and valuation subrings to construct a finite family
of coordinates whose selected charts satisfy a prescribed local property.
-/

import P.GeometricBounds.L.LogFormReductionAssembly

noncomputable section

open Set

namespace ArithmeticCore.MilnorWood2.ArithmeticModel

open ArithmeticCore.V.SchemeSetting2
open Hyperbolic2 (Dominates2)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section Products

variable (k) {m : ℕ} (x : Fin m → K)

private def monomialSpan3 (E : ℕ) : Submodule k K :=
  Submodule.span k (range fun f : Fin E → Fin m => ∏ l, x (f l))

private def monomialsWithScaledGenerators (E : ℕ) {J : Type} (b : J → Fin m) (t : J → K) : (Fin E → Fin m) ⊕ J → K :=
  Sum.elim (fun f => ∏ l, x (f l)) fun j => x (b j) ^ E * t j

variable {k x}

private lemma prod_mem_homogeneous_span {E : ℕ} (f : Fin E → Fin m) : ∏ l, x (f l) ∈ monomialSpan3 k x E :=
  Submodule.subset_span ⟨f, rfl⟩

private lemma mul_mem_monomial_span2 {E F : ℕ} {u v : K} (hu : u ∈ monomialSpan3 k x E)
    (hWitness : v ∈ monomialSpan3 k x F) : u * v ∈ monomialSpan3 k x (E + F) := by
  have h := Submodule.mul_mem_mul hu hWitness
  rw [monomialSpan3, monomialSpan3, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨f, rfl⟩, _, ⟨g, rfl⟩, rfl⟩
  exact ⟨Fin.append f g, by simp [Fin.prod_univ_add]⟩

private lemma pow_mem_homogeneous_span (i : Fin m) (E : ℕ) : x i ^ E ∈ monomialSpan3 k x E := by
  simpa using prod_mem_homogeneous_span (k := k) (x := x) (fun _ : Fin E => i)

private lemma one_mem_homogeneous_span_zero : (1 : K) ∈ monomialSpan3 k x 0 := by
  simpa using prod_mem_homogeneous_span (k := k) (x := x) (Fin.elim0 : Fin 0 → Fin m)

private lemma pow_mul_mem_of_degree_le {i : Fin m} {t : K} {e E : ℕ}
    (h : x i ^ e * t ∈ monomialSpan3 k x e) (hle : e ≤ E) : x i ^ E * t ∈ monomialSpan3 k x E := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  have := mul_mem_monomial_span2 (pow_mem_homogeneous_span (k := k) (x := x) i c) h
  rwa [← mul_assoc, ← pow_add, add_comm c e] at this

end Products

private lemma eventually_pow_mul_mem_span (Y : ImportedModel k K) (b : Fin (Y.M + 1)) {t : K}
    (ht : t ∈ Y.chart2 b) : ∃ e, ∀ E, e ≤ E → Y.x b ^ E * t ∈ monomialSpan3 k Y.x E := by
  suffices ∃ e, Y.x b ^ e * t ∈ monomialSpan3 k Y.x e from
    this.imp fun e he E hE => pow_mul_mem_of_degree_le he hE
  rw [ImportedModel.chart2] at ht
  induction ht using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    refine ⟨1, ?_⟩
    have h : Y.x b ^ 1 * (Y.x i / Y.x b) = Y.x i ^ 1 := by field_simp [Y.x_ne b]
    rw [h]
    exact pow_mem_homogeneous_span i 1
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r one_mem_homogeneous_span_zero
  | add u v _ _ hu hWitness =>
    obtain ⟨e, he⟩ := hu
    obtain ⟨e', hOneLeE4⟩ := hWitness
    refine ⟨e + e', ?_⟩
    rw [mul_add]
    exact add_mem (pow_mul_mem_of_degree_le he (Nat.le_add_right _ _))
      (pow_mul_mem_of_degree_le hOneLeE4 (Nat.le_add_left _ _))
  | mul u v _ _ hu hWitness =>
    obtain ⟨e, he⟩ := hu
    obtain ⟨e', hOneLeE4⟩ := hWitness
    refine ⟨e + e', ?_⟩
    convert mul_mem_monomial_span2 he hOneLeE4 using 1
    ring

private lemma div_pow_mem_chart_of_mem_monomial_span (Y : ImportedModel k K) (c : Fin (Y.M + 1)) {E : ℕ} {v : K}
    (hWitness : v ∈ monomialSpan3 k Y.x E) : v / Y.x c ^ E ∈ Y.chart2 c := by
  induction hWitness using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, rfl⟩ := hu
    rw [← Fin.prod_const, ← Finset.prod_div_distrib]
    exact prod_mem fun l _ => Algebra.subset_adjoin ⟨f l, rfl⟩
  | zero => simp
  | add u v _ _ hu hWitness => rw [add_div]; exact add_mem hu hWitness
  | smul r u _ hu => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hu r

private lemma le_adjoin_inv (A : Subalgebra k K) (s : K) : A ≤ adjoinInv A s :=
  fun _ h => Algebra.subset_adjoin (mem_insert_of_mem _ h)

private lemma inv_mem_adjoin_inv (A : Subalgebra k K) (s : K) : s⁻¹ ∈ adjoinInv A s :=
  Algebra.subset_adjoin (mem_insert _ _)

private lemma adjoin_ratios_eq_localization (Y : ImportedModel k K) {E : ℕ} {J : Type} (b : J → Fin (Y.M + 1))
    (t : J → K) (hIndexWeightEq : ∀ j, Y.x (b j) ^ E * t j ∈ monomialSpan3 k Y.x E) (j : J) (hTNeZero7 : t j ≠ 0) :
    Algebra.adjoin k (range fun i => monomialsWithScaledGenerators Y.x (E + 1) b t i / monomialsWithScaledGenerators Y.x (E + 1) b t (Sum.inr j)) =
      adjoinInv (Y.chart2 (b j)) (t j) := by
  set σ := monomialsWithScaledGenerators Y.x (E + 1) b t (Sum.inr j)
  have hσ : σ = Y.x (b j) ^ (E + 1) * t j := rfl
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have key : ∀ v ∈ monomialSpan3 k Y.x (E + 1), v / σ ∈ adjoinInv (Y.chart2 (b j)) (t j) := by
      intro v hWitness
      rw [hσ, div_mul_eq_div_div, div_eq_mul_inv (v / _)]
      exact mul_mem (le_adjoin_inv _ _ (div_pow_mem_chart_of_mem_monomial_span Y (b j) hWitness)) (inv_mem_adjoin_inv _ _)
    rcases i with f | j'
    · exact key _ (prod_mem_homogeneous_span _)
    · exact key _ (pow_mul_mem_of_degree_le (hIndexWeightEq j') (Nat.le_succ E))
  · set R := Algebra.adjoin k (range fun i => monomialsWithScaledGenerators Y.x (E + 1) b t i / σ)
    have key : ∀ v ∈ monomialSpan3 k Y.x (E + 1), v / σ ∈ R := by
      intro v hWitness
      induction hWitness using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨f, rfl⟩ := hu
        exact Algebra.subset_adjoin ⟨Sum.inl f, rfl⟩
      | zero => simp
      | add u v _ _ hu hWitness => rw [add_div]; exact add_mem hu hWitness
      | smul r u _ hu => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hu r
    have hAdjoinLe10 : Y.chart2 (b j) ≤ R := by
      rw [ImportedModel.chart2, Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h := key _ (add_comm E 1 ▸ mul_mem_monomial_span2 (pow_mem_homogeneous_span (k := k) i 1) (hIndexWeightEq j))
      have e : Y.x i ^ 1 * (Y.x (b j) ^ E * t j) / σ = Y.x i / Y.x (b j) := by
        rw [hσ]
        field_simp [Y.x_ne (b j), hTNeZero7]
        ring
      rwa [e] at h
    rw [adjoinInv, Algebra.adjoin_le_iff]
    rintro _ (rfl | hu)
    · have e : Y.x (b j) ^ (E + 1) / σ = (t j)⁻¹ := by
        rw [hσ]
        field_simp [Y.x_ne (b j), hTNeZero7]
      have h := key _ (pow_mem_homogeneous_span (k := k) (b j) (E + 1))
      rwa [e] at h
    · exact hAdjoinLe10 hu

private lemma valuation_le_of_div_mem2 (O : ValuationSubring K) {u v : K} (hWitness : v ≠ 0)
    (h : u / v ∈ O) : O.valuation u ≤ O.valuation v := by
  have h1 := (O.valuation_le_one_iff _).2 h
  calc O.valuation u = O.valuation (u / v) * O.valuation v := by
        rw [← map_mul, div_mul_cancel₀ _ hWitness]
    _ ≤ 1 * O.valuation v := mul_le_mul_left h1 _
    _ = O.valuation v := one_mul _

private lemma exists_localization_le_valuation_ring (Y : ImportedModel k K) (F : ∀ b, Finset (Y.chart2 b))
    (hF : ∀ b, Ideal.span (F b : Set (Y.chart2 b)) = ⊤) (O : ValuationSubring K)
    (hO : ∀ a : k, algebraMap k K a ∈ O) : ∃ b, ∃ t ∈ F b, ∀ u ∈ adjoinInv (Y.chart2 b) t, u ∈ O := by
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (Y.x i))
    Finset.univ_nonempty
  let O' : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have hAdjoinLe10 : Y.chart2 c ≤ O' := by
    rw [ImportedModel.chart2, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    show Y.x i / Y.x c ∈ O
    have hc0 : O.valuation (Y.x c) ≠ 0 := (Valuation.ne_zero_iff _).2 (Y.x_ne c)
    rw [← O.valuation_le_one_iff]
    calc O.valuation (Y.x i / Y.x c) = O.valuation (Y.x i) * (O.valuation (Y.x c))⁻¹ := by
          rw [map_div₀, div_eq_mul_inv]
      _ ≤ O.valuation (Y.x c) * (O.valuation (Y.x c))⁻¹ :=
          mul_le_mul_left (hc i (Finset.mem_univ _)) _
      _ = 1 := mul_inv_cancel₀ hc0
  have hunit : ∃ t ∈ F c, O.valuation (t : K) = 1 := by
    by_contra! hno
    let φ : Y.chart2 c →+* O :=
      { toFun := fun u => ⟨u, hAdjoinLe10 u.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hle : Ideal.span (F c : Set (Y.chart2 c)) ≤ (IsLocalRing.maximalIdeal O).comap φ := by
      rw [Ideal.span_le]
      intro t ht
      show φ t ∈ IsLocalRing.maximalIdeal O
      rw [ValuationSubring.valuation_lt_one_iff]
      exact lt_of_le_of_ne (O.valuation_le_one (φ t)) (hno t ht)
    rw [hF c] at hle
    have h1 : φ 1 ∈ IsLocalRing.maximalIdeal O := hle Submodule.mem_top
    rw [map_one] at h1
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨t, ht, hWitness⟩ := hunit
  refine ⟨c, t, ht, fun u hu => ?_⟩
  have hle : adjoinInv (Y.chart2 c) t ≤ O' := by
    rw [adjoinInv, Algebra.adjoin_le_iff]
    rintro _ (rfl | hv')
    · show (t : K)⁻¹ ∈ O
      rw [← O.valuation_le_one_iff, map_inv₀, hWitness, inv_one]
    · exact hAdjoinLe10 hv'
  exact hle hu

private lemma exists_fin_equiv_sending_to_zero {ι : Type} [Fintype ι] (i₀ : ι) :
    ∃ (M : ℕ) (τ : ι ≃ Fin (M + 1)), τ i₀ = 0 := by
  have h : Fintype.card ι = Fintype.card ι - 1 + 1 :=
    (Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i₀⟩)).symm
  let τ₀ : ι ≃ Fin (Fintype.card ι - 1 + 1) := (Fintype.equivFin ι).trans (finCongr h)
  exact ⟨_, τ₀.trans (Equiv.swap (τ₀ i₀) 0), by simp⟩

theorem exists_homogeneous_chart_refinement : FiniteLocalizationCover := by
  intro k K _ _ _ Y P hP
  classical
  have htop : ∀ b, Ideal.span {s : Y.chart2 b | (s : K) ≠ 0 ∧ P (adjoinInv (Y.chart2 b) s)} = ⊤ := by
    intro b
    by_contra hNonzero
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ hNonzero
    obtain ⟨s, hs, hPs⟩ := hP b ⟨q, hq.isPrime⟩ hq
    refine hs (hle (Ideal.subset_span ⟨fun h0 => hs ?_, hPs⟩))
    rw [show s = 0 from Subtype.ext h0]
    exact q.zero_mem
  choose F hSubset hDegreeThreshold using fun b => (Ideal.span_eq_top_iff_finite _).1 (htop b)
  choose deg hIndexWeightEq using fun b (t : Y.chart2 b) => eventually_pow_mul_mem_span Y b t.2
  set E := ∑ b, ∑ t ∈ F b, deg b t
  have hDegLe : ∀ b, ∀ t ∈ F b, deg b t ≤ E := fun b t ht =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht).trans
      (Finset.single_le_sum (f := fun b => ∑ t ∈ F b, deg b t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b))
  let J := Σ b, {t // t ∈ F b}
  let w := monomialsWithScaledGenerators Y.x (E + 1) (fun j : J => j.1) fun j => (j.2.1 : K)
  have hNonzero : ∀ j : J, (j.2.1 : K) ≠ 0 := fun j => (hSubset j.1 j.2.2).1
  have hAdjoinEq : ∀ j : J,
      Algebra.adjoin k (range fun i => w i / w (Sum.inr j)) = adjoinInv (Y.chart2 j.1) j.2.1 :=
    fun j => adjoin_ratios_eq_localization Y _ _ (fun j => hIndexWeightEq _ _ _ (hDegLe _ _ j.2.2)) j (hNonzero j)
  have hσ : ∀ j : J, w (Sum.inr j) ≠ 0 := fun j => mul_ne_zero (pow_ne_zero _ (Y.x_ne _)) (hNonzero j)
  obtain ⟨M', τ, hτ⟩ := exists_fin_equiv_sending_to_zero (ι := (Fin (E + 1) → Fin (Y.M + 1)) ⊕ J)
    (Sum.inl fun _ => 0)
  have hSymmApply : ∀ j, τ.symm (τ (Sum.inr j)) = Sum.inr j := fun j => τ.symm_apply_apply _
  refine ⟨M', Fintype.card J, w ∘ τ.symm, fun j => τ (Sum.inr ((Fintype.equivFin J).symm j)),
    ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, ← hτ, τ.symm_apply_apply]
    simp [w, monomialsWithScaledGenerators, Y.x_zero]
  · have hrange : range (w ∘ τ.symm) = range w := EquivLike.range_comp w τ.symm
    rw [hrange, eq_top_iff, ← Y.coordinatesGenerateField]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨Sum.inl (Fin.cons i fun _ => 0), ?_⟩
    simp [w, monomialsWithScaledGenerators, Fin.prod_univ_succ, Y.x_zero]
  · intro i O hO
    obtain ⟨b, t, ht, hsub⟩ := exists_localization_le_valuation_ring Y F hDegreeThreshold O hO
    refine ⟨Fintype.equivFin J ⟨b, t, ht⟩, ?_⟩
    simp only [Function.comp_apply, Equiv.symm_apply_apply, hSymmApply]
    refine valuation_le_of_div_mem2 O (hσ _) (hsub _ ?_)
    rw [← hAdjoinEq ⟨b, t, ht⟩]
    exact Algebra.subset_adjoin ⟨τ.symm i, rfl⟩
  · intro j
    simp only [Function.comp_apply, hSymmApply]
    refine ⟨hσ _, ?_⟩
    have hr : ratioAlgebra2 k (w ∘ τ.symm) (w (Sum.inr ((Fintype.equivFin J).symm j))) =
        Algebra.adjoin k (range fun i => w i / w (Sum.inr ((Fintype.equivFin J).symm j))) := by
      rw [ratioAlgebra2]
      congr 1
      exact EquivLike.range_comp (fun i => w i / w (Sum.inr ((Fintype.equivFin J).symm j))) τ.symm
    rw [hr, hAdjoinEq]
    exact (hSubset _ ((Fintype.equivFin J).symm j).2.2).2

end ArithmeticCore.MilnorWood2.ArithmeticModel
