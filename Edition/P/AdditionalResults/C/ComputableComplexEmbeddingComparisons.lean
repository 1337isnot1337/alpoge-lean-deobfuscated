/- Reading edition
Uses a computable complex conjugation on algebraic numbers to show that vanishing
imaginary part, positivity of real part, and order comparisons of real parts and absolute
values are computable predicates.
-/

import P.AdditionalResults.C.ComputableComplexEmbedding

namespace Computable2

open Complex ComplexConjugate

variable [Primcodable AlgNumbers] [tailComplementSum.ComputableArith] {A : Type} [Primcodable A] {e : AlgNumbers →+* ℂ}

theorem exists_computable_embedding : ∃ e : AlgNumbers →+* ℂ, KernelTestBounds e :=
  exists_computable_embedding2

theorem KernelTestBounds.curve_valuation_ratio_cases (he : KernelTestBounds e) {f : A → ℂ} (h : KernelTestBounds f) {b : A → ℕ} (hb : Computable b)
    (k : ∀ a, ∃ z ∈ boundedAlgebraics2 (b a), e z = f a) : ∃ x : A → AlgNumbers, Computable x ∧ ∀ a, e (x a) = f a := by
  obtain ⟨R, r1, r2⟩ := GaloisConjugacy.exists_computable_bounded_root_enum
  obtain ⟨x, x1, hxSpec⟩ := ComputableAlg.rePred_exists_computable_choice (r := fun y : A × AlgNumbers =>
      ∀ z ∈ R (b y.1), z = y.2 ∨ e z ≠ f y.1)
    (ComputableAlg.re_pred_forall_mem_list (p := fun y : (A × AlgNumbers) × AlgNumbers => y.2 = y.1.2 ∨ e y.2 ≠ f y.1.1)
      (ComputableAlg.rePred_or (tailComplementSum.pred_eq (by fun_prop) (by fun_prop)).to_re
        ((he.comp Computable.snd).rePred_ne (h.comp (by fun_prop)))) (by fun_prop)) fun a => by
      obtain ⟨z, -, hz⟩ := k a
      exact ⟨z, fun y _ => or_iff_not_imp_left.2 fun hy h0 => hy (e.injective (h0.trans hz.symm))⟩
  refine ⟨x, x1, fun a => ?_⟩
  obtain ⟨z, hzRel, hzEq⟩ := k a
  rw [← hzEq, (hxSpec a z ((r2 _ _).2 hzRel)).resolve_right (not_not.2 hzEq)]

theorem exists_computable_conj (he : KernelTestBounds e) : ∃ c : AlgNumbers → AlgNumbers, Computable c ∧ ∀ z, e (c z) = conj (e z) := by
  obtain ⟨S, s1, s2⟩ := GaloisConjugacy.exists_computable_conjugate_closure
  refine he.curve_valuation_ratio_cases he.conj (b := fun z => (S [z]).2) (by fun_prop) fun z => ?_
  obtain ⟨σ, hσ⟩ := embeddings_differ_by_aut e ((starRingEnd ℂ).comp e)
  exact ⟨σ z, tailComplementSum.shortAlgebraic_galois_stable σ (((s2 [z]).2 z).1 ((s2 [z]).1 z (by simp))), (hσ z).symm⟩

variable {x y : A → AlgNumbers}

theorem computable_im_eq_zero (he : KernelTestBounds e) (hx : Computable x) : ComputablePred fun a => (e (x a)).im = 0 := by
  obtain ⟨c, c1, c2⟩ := exists_computable_conj he
  exact (tailComplementSum.pred_eq (c1.comp hx) hx).of_eq fun a => by
    rw [← e.injective.eq_iff, c2, conj_eq_iff_im]

theorem computable_re_pos (he : KernelTestBounds e) (hx : Computable x) : ComputablePred fun a => 0 < (e (x a)).re := by
  obtain ⟨c, c1, c2⟩ := exists_computable_conj he
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨re_pos_semidecidable (he.comp hx), (ComputableAlg.rePred_or
    (tailComplementSum.pred_eq (tailComplementSum.computable_add7 hx (c1.comp hx)) (.const 0)).to_re (re_pos_semidecidable (he.comp hx).neg2)).of_eq fun a => ?_⟩
  rw [← e.injective.eq_iff, map_add, c2, add_conj, map_zero, ofReal_eq_zero, neg_re, not_lt]
  constructor
  · rintro (h | h) <;> linarith
  · exact fun h => h.eq_or_lt.imp (fun h => by linarith) fun h => by linarith

theorem computable_re_lt (he : KernelTestBounds e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => (e (x a)).re < (e (y a)).re :=
  (computable_re_pos he (tailComplementSum.computable_sub6 hy hx)).of_eq fun a => by rw [map_sub, sub_re, sub_pos]

theorem computable_re_le (he : KernelTestBounds e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => (e (x a)).re ≤ (e (y a)).re :=
  (computable_re_lt he hy hx).not.of_eq fun _ => not_lt

theorem computable_norm_lt (he : KernelTestBounds e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ‖e (x a)‖ < ‖e (y a)‖ := by
  obtain ⟨c, c1, c2⟩ := exists_computable_conj he
  refine (computable_re_lt he (tailComplementSum.computable_mul9 hx (c1.comp hx)) (tailComplementSum.computable_mul9 hy (c1.comp hy))).of_eq fun a => ?_
  rw [map_mul, map_mul, c2, c2, mul_conj, mul_conj, ofReal_re, ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq, sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]

theorem computable_norm_le (he : KernelTestBounds e) (hx : Computable x) (hy : Computable y) :
    ComputablePred fun a => ‖e (x a)‖ ≤ ‖e (y a)‖ :=
  (computable_norm_lt he hy hx).not.of_eq fun _ => not_lt

theorem exists_computable_embedding_images (e : AlgNumbers →+* ℂ) : ∃ I : List AlgNumbers → List (List AlgNumbers), Computable I ∧
    ∀ xs (P : List ℂ → Prop), (∀ target7 ∈ I xs, P (target7.map e)) ↔ ∀ e' : AlgNumbers →+* ℂ, P (xs.map e') := by
  obtain ⟨J, hJComputable, hJSpec⟩ := GaloisConjugacy.exists_computable_fixing_conjugates listConjugacy_decidable
  refine ⟨fun xs => J ([], xs), by fun_prop, fun xs P => ⟨fun h e' => ?_, fun h target7 hy => ?_⟩⟩
  · obtain ⟨σ, hσ⟩ := embeddings_differ_by_aut e e'
    have := h _ ((hJSpec _ _ _).2 ⟨σ, by simp, rfl⟩)
    rwa [List.map_map, show (e ∘ σ : AlgNumbers → ℂ) = e' from funext fun z => (hσ z).symm] at this
  · obtain ⟨σ, -, rfl⟩ := (hJSpec _ _ _).1 hy
    rw [List.map_map]
    exact h (e.comp (σ : AlgNumbers →+* AlgNumbers))

end Computable2
