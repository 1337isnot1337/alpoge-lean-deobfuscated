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
    ∃ rest2 : List β, rest2.length = l.length ∧ (rest2.zip l).all (fun q => p q.1 q.2) = true := by
  induction l with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x l ih =>
    obtain ⟨y, hy⟩ := h x List.mem_cons_self
    obtain ⟨rest2, hlen, hTailSpec⟩ := ih fun x' hx' => h x' (List.mem_cons_of_mem _ hx')
    exact ⟨y :: rest2, by simp [hlen], by simp [hy, hTailSpec]⟩

variable (hL : SignedPolynomialCorrectness)
include hL

lemma poly_val_dot_product (p q : List SignedPolynomialCode) :
    toPolynomial4 (SignedPolynomialCode.dotProduct2 p q) = (List.zipWith (fun r s => toPolynomial4 r * toPolynomial4 s) p q).sum := by
  induction p generalizing q with
  | nil => simp [SignedPolynomialCode.dotProduct2, SignedPolynomialCode.val]
  | cons r p ih =>
    cases q with
    | nil => simp [SignedPolynomialCode.dotProduct2, SignedPolynomialCode.val]
    | cons s q =>
      have := ih q
      simp only [SignedPolynomialCode.dotProduct2] at this ⊢
      rw [List.zipWith_cons_cons, List.flatten_cons, to_polynomial_append hL, to_polynomial_mul hL, this,
        List.zipWith_cons_cons, List.sum_cons]

lemma poly_val_dot_product_of_fn {m : ℕ} (c d : Fin m → SignedPolynomialCode) :
    toPolynomial4 (SignedPolynomialCode.dotProduct2 (List.ofFn c) (List.ofFn d)) = ∑ i, toPolynomial4 (c i) * toPolynomial4 (d i) := by
  rw [poly_val_dot_product hL]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
      ih]


lemma poly_val_dot_product_of_fn_left {m : ℕ} (c : Fin m → SignedPolynomialCode) (q : List SignedPolynomialCode) (hq : q.length = m) :
    toPolynomial4 (SignedPolynomialCode.dotProduct2 (List.ofFn c) q) =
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

lemma exists_ideal_membership_cert {K : Type} [Field K] (N : ℕ) (ζ : ℕ → K) (W : SignedPolynomialCode)
    (fr : List (SignedPolynomialCode × SignedPolynomialCode))
    (hD : ∀ d : Fin fr.length, toPolynomial4 fr[d].1 ∈ supported ℤ (Set.Iio N))
    (hp : ∀ d : Fin fr.length, toPolynomial4 fr[d].2 ∈ supported ℤ (Set.Iio (N + 1)))
    (hFirstEvalNeZero : ∀ d : Fin fr.length, aeval ζ (toPolynomial4 fr[d].1) ≠ 0) (hWEvalZero5 : aeval ζ (toPolynomial4 W) = 0)
    (hζ : ∀ d : Fin fr.length,
      aeval ζ (toPolynomial4 fr[d].1) * ζ (N + 1 + d) = aeval ζ (toPolynomial4 fr[d].2))
    (hKernelEq : ∀ f ∈ supported ℤ (Set.Iio (N + 1)), aeval ζ f = 0 → toPolynomial4 W ∣ f)
    (q : SignedPolynomialCode) (hq : toPolynomial4 q ∈ supported ℤ (Set.Iio (N + 1 + fr.length)))
    (hEvalZero93 : aeval ζ (toPolynomial4 q) = 0) :
    ∃ cert : SignedPolynomialCode × List SignedPolynomialCode, cert.1.isNonzeroBelow N = true ∧
      ((cert.1.mul q).sub2 (SignedPolynomialCode.dotProduct2 cert.2
        (FactorAtlasCertificate.equations (W, fr, [], [], []) N))).isZero2 = true := by
  classical
  obtain ⟨E, hE, hEmb3, hmem⟩ := exists_mul_mem_span_of_relations N fr.length ζ (toPolynomial4 W)
    (fun d => toPolynomial4 fr[d].1) (fun d => toPolynomial4 fr[d].2) hD hp hFirstEvalNeZero hWEvalZero5 hζ hKernelEq _ hq hEvalZero93
  obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hmem
  obtain ⟨encoding, hBounded, hRenameSpec⟩ := exists_encode_vars_bounded hL E N [] (by
    intro i hi
    left
    have := (mem_supported.1 hE) hi
    simpa using this)
  choose rc hrc using fun i => exists_representation_with_support hL (c i)
  refine ⟨(encoding, List.ofFn rc), ?_, ?_⟩
  · simp only [SignedPolynomialCode.isNonzeroBelow, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨hRenameSpec, ?_⟩
    have : ¬ encoding.isZero2 = true := by
      rw [is_zero_iff_polynomial_eq_zero2 hL, hBounded]
      rintro rfl
      simp at hEmb3
    simpa using this
  · rw [is_zero_iff_polynomial_eq_zero2 hL, to_polynomial_sub hL, to_polynomial_mul hL, sub_eq_zero, hBounded, ← hc]
    rw [poly_val_dot_product_of_fn_left hL rc _ (by simp [FactorAtlasCertificate.equations])]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    congr 1
    · simp [FactorAtlasCertificate.equations, (hrc 0).1]
    · refine Finset.sum_congr rfl fun d _ => ?_
      have heq : (FactorAtlasCertificate.equations (W, fr, [], [], []) N)[(d.succ : ℕ)]'(by
          simp [FactorAtlasCertificate.equations]) = (fr[d].1.mul [(false, [N + 1 + (d : ℕ)])]).sub2 fr[d].2 := by
        simp [FactorAtlasCertificate.equations]
      have hX : toPolynomial4 [(false, [N + 1 + (d : ℕ)])] = X (N + 1 + d) := by simp [SignedPolynomialCode.val]
      rw [heq, (hrc d.succ).1, Fin.cons_succ, to_polynomial_sub hL, to_polynomial_mul hL, hX]

lemma exists_valuation_cover_cert {K : Type} [Field K] [CharZero K] (a B : ℕ) (ζ : ℕ → K)
    (ch : List ℕ) (hch : ∀ i ∈ ch, a ≤ i ∧ i < B) (hALeB3 : a ≤ B) (x : Fin ch.length → K)
    (hxz : ∀ j, x j * ζ ch[j] = 1)
    (hcov : ∀ O : ValuationSubring K, (∀ c ∈ gen fun i : Fin a => ζ i, c ∈ O) → ∃ j, x j ∈ O) :
    ∃ e P : SignedPolynomialCode, e.isNonzeroBelow a = true ∧ P.usesAllowedVariables a ch = true ∧
      P.all (fun m => m.2.any (a ≤ ·)) = true ∧
      toPolynomial4 (e.sub2 P) ∈ supported ℤ (Set.Iio B) ∧ aeval ζ (toPolynomial4 (e.sub2 P)) = 0 := by
  classical
  obtain ⟨e₀, he₀, g, hg, hgSpec⟩ := exists_valuation_cover_relation (fun i : Fin a => ζ i) x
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
  obtain ⟨re, hreSpec, hReSpec⟩ := exists_encode_vars_bounded hL (rename (Fin.val : Fin a → ℕ) e₀) a [] (by
    intro i hi
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (vars_rename _ e₀ hi)
    exact Or.inl k.2)
  obtain ⟨encoded, hEncodeBound, hRenameAux2⟩ := exists_representation_with_support hL (rename ι g)
  have hAevalRe : aeval ζ (toPolynomial4 re) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [hreSpec, aeval_rename]
    rfl
  have hAevalAux : aeval ζ (toPolynomial4 encoded) = aeval (fun i : Fin a => ζ i) e₀ := by
    rw [hEncodeBound, aeval_rename, hι, hgSpec]
  have hRenameMem : rename ι g ∈ Ideal.span (X '' Set.range fun j : Fin ch.length => ch[j]) := by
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
  refine ⟨re, encoded, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SignedPolynomialCode.isNonzeroBelow, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨hReSpec, ?_⟩
    have : ¬ re.isZero2 = true := by
      rw [is_zero_iff_polynomial_eq_zero2 hL]
      intro h0
      rw [h0, map_zero] at hAevalRe
      exact he₀ hAevalRe.symm
    simpa using this
  · simp only [SignedPolynomialCode.usesAllowedVariables, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      List.contains_iff_mem]
    intro m hm i hi
    refine hVarsSub i ((mem_vars_iff_mem_support i).2 ⟨_, hRenameAux2 m hm, ?_⟩)
    simpa [Multiset.toFinsupp_support] using hi
  · simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
    intro m hm
    obtain ⟨i, hi, hmi⟩ := (mem_ideal_span_X_image.1 hRenameMem) _ (hRenameAux2 m hm)
    obtain ⟨j, rfl⟩ := hi
    refine ⟨ch[j], ?_, (hch _ (List.getElem_mem _)).1⟩
    have : (m.2 : Multiset ℕ).count ch[j] ≠ 0 := by simpa [Multiset.toFinsupp_apply] using hmi
    simpa using Multiset.count_ne_zero.1 this
  · rw [to_polynomial_sub hL]
    refine Subalgebra.sub_mem _ ?_ ?_
    · rw [hreSpec]
      exact supported_mono (Set.Iio_subset_Iio hALeB3) (rename_fin_val_supported e₀)
    · rw [hEncodeBound, mem_supported]
      intro i hi
      rcases hVarsSub i hi with h | h
      · exact lt_of_lt_of_le h hALeB3
      · exact (hch i h).2
  · rw [to_polynomial_sub hL, map_sub, hAevalRe, hAevalAux, sub_self]

end Reduction14

end ArithmeticCore.V.SchemeSetting2.CertificateExistence
