/- Reading edition
Evaluates dot products of list-encoded polynomials and constructs syntactic certificates
for ideal membership over triangular relations and for integral polynomial identities
arising from valuation-subring covers.
-/

module

public import P.Vojta.P.PolynomialEncodingAndValuationCover

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.SchemeSetting2.CertificateExistence

open MvPolynomial Encodable ArithmeticCore.V.Vojta

section Reduction14

lemma rename_fin_val_supported {N : ℕ} (b : MvPolynomial (Fin N) ℤ) :
    rename (Fin.val : Fin N → ℕ) b ∈ supported ℤ (Set.Iio N) := by
  rw [mem_supported]
  refine (Finset.coe_subset.2 (vars_rename _ _)).trans ?_
  intro t ht
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ht
  obtain ⟨i, -, rfl⟩ := ht
  exact i.2

lemma exists_list_zip_all_of_forall {α β : Type} (p : β → α → Bool) (l : List α)
    (h : ∀ x ∈ l, ∃ y, p y x = true) :
    ∃ cutAtSix : List β, cutAtSix.length = l.length ∧ (cutAtSix.zip l).all (fun q => p q.1 q.2) = true := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨cutAtSix, hlen, imported_bound_spec⟩ := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    exact ⟨y :: cutAtSix, by simp [hlen], by simp [hy, imported_bound_spec]⟩

variable (hL : SignedPolynomialCorrectness)
include hL

lemma poly_val_dot_product (p q : List SearchProcedure2) :
    toPolynomial4 (SearchProcedure2.dotProduct2 p q) = (List.zipWith (fun r s => toPolynomial4 r * toPolynomial4 s) p q).sum := by
  induction p generalizing q with
  | nil => simp [SearchProcedure2.dotProduct2, SearchProcedure2.val]
  | cons r p ih =>
    cases q with
    | nil => simp [SearchProcedure2.dotProduct2, SearchProcedure2.val]
    | cons s q =>
      have := ih q
      simp only [SearchProcedure2.dotProduct2] at this ⊢
      rw [List.zipWith_cons_cons, List.flatten_cons, to_polynomial_append hL, to_polynomial_mul hL, this,
        List.zipWith_cons_cons, List.sum_cons]

lemma poly_val_dot_product_of_fn {m : ℕ} (c d : Fin m → SearchProcedure2) :
    toPolynomial4 (SearchProcedure2.dotProduct2 (List.ofFn c) (List.ofFn d)) = ∑ i, toPolynomial4 (c i) * toPolynomial4 (d i) := by
  rw [poly_val_dot_product hL]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
      ih]


lemma poly_val_dot_product_of_fn_left {m : ℕ} (c : Fin m → SearchProcedure2) (q : List SearchProcedure2) (hq : q.length = m) :
    toPolynomial4 (SearchProcedure2.dotProduct2 (List.ofFn c) q) =
      ∑ i : Fin m, toPolynomial4 (c i) * toPolynomial4 (q[(i : ℕ)]'(by omega)) := by
  rw [poly_val_dot_product hL]
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    cases q with
    | nil => simp at hq
    | cons s q =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hq
      rw [List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
        ih (fun i => c i.succ) q hq]
      rfl

lemma exists_ideal_membership_cert {K : Type} [Field K] (N : ℕ) (ζ : ℕ → K) (W : SearchProcedure2)
    (fr : List (SearchProcedure2 × SearchProcedure2))
    (hD : ∀ d : Fin fr.length, toPolynomial4 fr[d].1 ∈ supported ℤ (Set.Iio N))
    (hp : ∀ d : Fin fr.length, toPolynomial4 fr[d].2 ∈ supported ℤ (Set.Iio (N + 1)))
    (hDerivAlg : ∀ d : Fin fr.length, aeval ζ (toPolynomial4 fr[d].1) ≠ 0) (hWNeZero : aeval ζ (toPolynomial4 W) = 0)
    (hζ : ∀ d : Fin fr.length,
      aeval ζ (toPolynomial4 fr[d].1) * ζ (N + 1 + d) = aeval ζ (toPolynomial4 fr[d].2))
    (hKernelEq : ∀ f ∈ supported ℤ (Set.Iio (N + 1)), aeval ζ f = 0 → toPolynomial4 W ∣ f)
    (q : SearchProcedure2) (hq : toPolynomial4 q ∈ supported ℤ (Set.Iio (N + 1 + fr.length)))
    (hqPos2 : aeval ζ (toPolynomial4 q) = 0) :
    ∃ cert : SearchProcedure2 × List SearchProcedure2, cert.1.isNonzeroBelow N = true ∧
      ((cert.1.mul q).sub2 (SearchProcedure2.dotProduct2 cert.2
        (FactorCertificate.equations (W, fr, [], [], []) N))).isZero2 = true := by
  classical
  obtain ⟨E, hE, hEmb3, hmem⟩ := exists_mul_mem_span_of_relations N fr.length ζ (toPolynomial4 W)
    (fun d => toPolynomial4 fr[d].1) (fun d => toPolynomial4 fr[d].2) hD hp hDerivAlg hWNeZero hζ hKernelEq _ hq hqPos2
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
  obtain ⟨hEvenRename, hEstimateAux2, hRenameSpec⟩ := exists_encode_vars_bounded hL E N [] (by
    intro i hi
    left
    have := (mem_supported.1 hE) hi
    simpa using this)
  choose rc hrc using fun i => exists_representation_with_support hL (c i)
  refine ⟨(hEvenRename, List.ofFn rc), ?_, ?_⟩
  · simp only [SearchProcedure2.isNonzeroBelow, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨hRenameSpec, ?_⟩
    have : ¬ hEvenRename.isZero2 = true := by
      rw [is_zero_iff_polynomial_eq_zero2 hL, hEstimateAux2]
      rintro rfl
      simp at hEmb3
    simpa using this
  · rw [is_zero_iff_polynomial_eq_zero2 hL, to_polynomial_sub hL, to_polynomial_mul hL, sub_eq_zero, hEstimateAux2, ← hc]
    rw [poly_val_dot_product_of_fn_left hL rc _ (by simp [FactorCertificate.equations])]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    congr 1
    · simp [FactorCertificate.equations, (hrc 0).1]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have heq : (FactorCertificate.equations (W, fr, [], [], []) N)[(d.succ : ℕ)]'(by
          simp [FactorCertificate.equations]) = (fr[d].1.mul [(false, [N + 1 + (d : ℕ)])]).sub2 fr[d].2 := by
        simp [FactorCertificate.equations]
      have hX : toPolynomial4 [(false, [N + 1 + (d : ℕ)])] = X (N + 1 + d) := by simp [SearchProcedure2.val]
      rw [heq, (hrc d.succ).1, Fin.cons_succ, to_polynomial_sub hL, to_polynomial_mul hL, hX]

lemma exists_valuation_cover_cert {K : Type} [Field K] [CharZero K] (a B : ℕ) (ζ : ℕ → K)
    (ch : List ℕ) (hch : ∀ i ∈ ch, a ≤ i ∧ i < B) (haLe2 : a ≤ B) (x : Fin ch.length → K)
    (hxz : ∀ j, x j * ζ ch[j] = 1)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) → ∃ j, x j ∈ O) :
    ∃ e P : SearchProcedure2, e.isNonzeroBelow a = true ∧ P.usesAllowedVariables a ch = true ∧
      P.all (fun m => m.2.any (a ≤ ·)) = true ∧
      toPolynomial4 (e.sub2 P) ∈ supported ℤ (Set.Iio B) ∧ aeval ζ (toPolynomial4 (e.sub2 P)) = 0 := by
  classical
  obtain ⟨e₀, he₀, g, hg, hControl4⟩ := exists_valuation_cover_relation (fun i : Fin a => ζ i) x
    (fun j => ζ ch[j]) hxz hcov
  set ι : Fin a ⊕ Fin ch.length → ℕ := Sum.elim (fun i => (i : ℕ)) fun j => ch[j]
  have hι : ζ ∘ ι = Sum.elim (fun i : Fin a => ζ i) fun j => ζ ch[j] := by
    funext i
    rcases i with i | i <;> rfl
  have hVarsSub : ∀ i ∈ (rename ι g).vars, i < a ∨ i ∈ ch := by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (vars_rename ι g hi)
    rcases k with k | k
    · exact Or.inl k.2
    · exact Or.inr (List.getElem_mem _)
  obtain ⟨re, hTailBound, hReSpec⟩ := exists_encode_vars_bounded hL (rename (Fin.val : Fin a → ℕ) e₀) a [] (by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ e₀ hi)
    exact Or.inl k.2)
  obtain ⟨hLowerAux5, hrAux2, hRenameAux2⟩ := exists_representation_with_support hL (rename ι g)
  have hAevalRe : aeval ζ (toPolynomial4 re) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [hTailBound, aeval_rename]
    rfl
  have hAevalAux : aeval ζ (toPolynomial4 hLowerAux5) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [hrAux2, aeval_rename, hι, hControl4]
  have hSpan : rename ι g ∈ Ideal.span (X '' Set.range fun j : Fin ch.length => ch[j]) := by
    have := Ideal.mem_map_of_mem (rename ι : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ) hg
    rw [Ideal.map_span] at this
    convert this using 2
    ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_and_eq_and, rename_X]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, rfl⟩, rfl⟩
  refine ⟨re, hLowerAux5, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SearchProcedure2.isNonzeroBelow, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨hReSpec, ?_⟩
    have : ¬ re.isZero2 = true := by
      rw [is_zero_iff_polynomial_eq_zero2 hL]
      intro h0
      rw [h0, map_zero] at hAevalRe
      exact he₀ hAevalRe.symm
    simpa using this
  · simp only [SearchProcedure2.usesAllowedVariables, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem]
    intro m hm i hi
    refine hVarsSub i ((mem_vars_iff_mem_support i).2 ⟨_, hRenameAux2 m hm, ?_⟩)
    simpa [Multiset.toFinsupp_support] using hi
  · simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    intro m hm
    obtain ⟨i, hi, hmi⟩ := (mem_ideal_span_X_image.1 hSpan) _ (hRenameAux2 m hm)
    obtain ⟨j, rfl⟩ := hi
    refine ⟨ch[j], ?_, (hch _ (List.getElem_mem _)).1⟩
    have : (m.2 : Multiset ℕ).count ch[j] ≠ 0 := by simpa [Multiset.toFinsupp_apply] using hmi
    simpa using Multiset.count_ne_zero.1 this
  · rw [to_polynomial_sub hL]
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [hTailBound]
      exact supported_mono (Set.Iio_subset_Iio haLe2) (rename_fin_val_supported e₀)
    · rw [hrAux2, mem_supported]
      intro i hi
      rcases hVarsSub i hi with h | h
      · exact lt_of_lt_of_le h haLe2
      · exact (hch i h).2
  · rw [to_polynomial_sub hL, map_sub, hAevalRe, hAevalAux, sub_self]

end Reduction14

end ArithmeticCore.V.SchemeSetting2.CertificateExistence
