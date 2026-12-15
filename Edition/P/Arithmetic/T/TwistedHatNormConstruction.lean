/- Reading edition
Builds a family of twisted hat norms on a second function field by transporting through a
field isomorphism, then verifies the required structural properties under the library
hypotheses.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.C.ConjugateFrameAgreementSets

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module IntermediateField ArithmeticCore.ValuedFunctionFields ConjugateFrameTransport
open scoped NNReal Classical

theorem twisted_hat_norm_construction : ConjugateTransportReduction := by
  intro hL hA generatedFamily hG hGen hProjection8 hPL hPG L Ω F _ _ _ _ _ _ t hB hg C σ F' _ _ j hUnfold hj
  refine ⟨transportedHatNorm C σ j, fun n hn r e hli hR hinv =>
    ⟨semilinear_graph_data_of_invariant_sections C σ j hA generatedFamily hB hg hUnfold hj hn e hli hR hinv, mem_intermediate_span_iff_mem_span_and_fixed C hB e hli hinv⟩, ?_⟩
  intro r e U a hli hR hinv hU hTransfer27
  have hDegree := hA.degree L Ω t hB (F × F') (F × F') (F × F')
  have hSpanLe : Submodule.span Ω (Set.range e) ≤ C.X.R 2 0 :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr hR)
  have hMemR : ∀ p ∈ U, p.1 ∈ C.X.R 2 0 ∧ j.symm p.2 ∈ C.X.R 2 0 := fun p hp => by
    have h := Submodule.mem_prod.mp (hU hp)
    exact ⟨hSpanLe h.1, hSpanLe (symm_mem_span_of_mem_comp σ j hj e h.2)⟩
  have hRes := semilinear_graph_data_of_invariant_sections C σ j hA generatedFamily hB hg hUnfold hj le_rfl e hli hR hinv
  have hSubBound4 := hDegree.sub _ _ _ (hPG L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e hRes).1 hU
  have key : ∀ n : ℕ, ∀ m : ℤ, m = 2 * ((n : ℤ) + 1) → ∀ (s : ℕ) (f : Fin s → F), LinearIndependent Ω f →
      Submodule.span Ω (Set.range f) = C.X.R m 0 → (∀ γ i, C.ρ γ (f i) = f i) →
      U ^ (n + 1) ≤ both Ω j.toAddEquiv f ∧
        IsSlopeBounded (pairTensorNorm C.N σ j.toAddEquiv (C.hat m) (transportedHatNorm C σ j m) f) (U ^ (n + 1)) ((n + 1) * a) := by
    intro n
    induction n with
    | zero =>
      intro m hm s f hfSpec14 hs hFlatAux
      obtain rfl : m = 2 := by simpa using hm
      simp only [zero_add, pow_one, Nat.cast_zero, one_mul]
      have hfMem22 : ∀ i, f i ∈ C.X.R 2 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
      have hUf : U ≤ both Ω j.toAddEquiv f := fun p hp => (mem_both_iff_mem_graded_piece C σ j hj f hs p).mpr (hMemR p hp)
      have hConj16 := semilinear_graph_data_of_invariant_sections C σ j hA generatedFamily hB hg hUnfold hj le_rfl f hfSpec14 hfMem22 hFlatAux
      refine ⟨hUf, (hGen L Ω t hB (F × F') _ U hSubBound4).2.1 _ a
        (hDegree.sub _ _ _ (hPG L Ω t hB C.N σ F F' s j.toAddEquiv _ _ f hConj16).1 hUf) (fun b v hWitness => ?_) hTransfer27⟩
      have hv' : v ∈ Submodule.span Ω (graphBallUnion C.N σ j.toAddEquiv (C.hat 2) (transportedHatNorm C σ j 2) e b) := by
        rw [(hPL L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e hRes b).1]
        exact hU hWitness
      exact (hG Ω (F × F') (F × F') (F × F') b.1 _).2.2.1 _
        (agreeSet_mono_basis C σ j hB hj e f hR hinv hfSpec14 hs hFlatAux b) v hv'
    | succ n ih =>
      intro m hm s f'' hfSpec7 hs'' hInvDoublePrime
      obtain rfl : m = 2 * ((n : ℤ) + 1) + 2 := by rw [hm]; push_cast; ring
      have hm0 : (2 : ℤ) ≤ 2 * ((n : ℤ) + 1) := by omega
      obtain ⟨s', f, hs, hfSpec14, hFlatAux, -, -⟩ := (generatedFamily L Ω F t hB hg C _ hm0).2.2.1
      obtain ⟨ih1, ih2⟩ := ih _ rfl s' f hfSpec14 hs hFlatAux
      have hfMem22 : ∀ i, f i ∈ C.X.R (2 * ((n : ℤ) + 1)) 0 := fun i => hs ▸ Submodule.subset_span ⟨i, rfl⟩
      have hfMem7 : ∀ i, f'' i ∈ C.X.R (2 * ((n : ℤ) + 1) + 2) 0 :=
        fun i => hs'' ▸ Submodule.subset_span ⟨i, rfl⟩
      have hConj16 := semilinear_graph_data_of_invariant_sections C σ j hA generatedFamily hB hg hUnfold hj hm0 f hfSpec14 hfMem22 hFlatAux
      have hFamilyBound13 := semilinear_graph_data_of_invariant_sections C σ j hA generatedFamily hB hg hUnfold hj (by omega) f'' hfSpec7 hfMem7 hInvDoublePrime
      have hle : U ^ (n + 1 + 1) ≤ both Ω j.toAddEquiv f'' := by
        rw [pow_succ]
        refine Submodule.mul_le.mpr fun p hp p' hp' => ?_
        obtain ⟨x1, hx1Spec⟩ := (mem_both_iff_mem_graded_piece C σ j hj f hs p).mp (ih1 hp)
        obtain ⟨hy1, y2⟩ := hMemR p' hp'
        refine (mem_both_iff_mem_graded_piece C σ j hj f'' hs'' _).mpr ⟨mul_mem_graded_piece2 hL C.X x1 hy1, ?_⟩
        rw [Prod.snd_mul, map_mul]
        exact mul_mem_graded_piece2 hL C.X hx1Spec y2
      refine ⟨hle, ?_⟩
      have hHatBound : HasGaloisOrthonormalBasis (pairTensorNorm C.N σ j.toAddEquiv (C.hat (2 * ((n : ℤ) + 1) + 2))
          (transportedHatNorm C σ j (2 * ((n : ℤ) + 1) + 2)) f'')
          (Submodule.map₂ (LinearMap.mul Ω (F × F')) (U ^ (n + 1)) U) := by
        rw [← Submodule.mul_eq_map₂, ← pow_succ]
        exact hDegree.sub _ _ _ (hPG L Ω t hB C.N σ F F' s j.toAddEquiv _ _ f'' hFamilyBound13).1 hle
      have h := hDegree.tensor _ _ _ (LinearMap.mul Ω (F × F')) (U ^ (n + 1)) U ((n + 1) * a) a
        (hDegree.sub _ _ _ (hPG L Ω t hB C.N σ F F' s' j.toAddEquiv _ _ f hConj16).1 ih1) hSubBound4 hHatBound
        (fun b v hWitness v' hv' => ?_) ih2 hTransfer27
      · rw [pow_succ, Submodule.mul_eq_map₂]
        convert h using 1
        push_cast
        ring
      · have hvSpan2 : v ∈ Submodule.span Ω
            (graphBallUnion C.N σ j.toAddEquiv (C.hat (2 * ((n : ℤ) + 1))) (transportedHatNorm C σ j (2 * ((n : ℤ) + 1))) f b) := by
          rw [(hPL L Ω t hB C.N σ F F' s' j.toAddEquiv _ _ f hConj16 b).1]
          exact ih1 hWitness
        have hvSpan : v' ∈ Submodule.span Ω (graphBallUnion C.N σ j.toAddEquiv (C.hat 2) (transportedHatNorm C σ j 2) e b) := by
          rw [(hPL L Ω t hB C.N σ F F' r j.toAddEquiv _ _ e hRes b).1]
          exact hU hv'
        exact (hG Ω (F × F') (F × F') (F × F') b.1 _).2.2.2 _ _ (LinearMap.mul Ω (F × F'))
          (fun w hw w' hw' => mul_mem_agreeSet C σ j hL generatedFamily hB hg hj hm0 le_rfl f e f'' hfMem22 hR hFlatAux hinv
            hfSpec7 hs'' hInvDoublePrime b hw hw') v hvSpan2 v' hvSpan
  intro n
  have hm : (2 : ℤ) ≤ 2 * ((n : ℤ) + 1) := by omega
  obtain ⟨s, f, hs, hfSpec14, hFlatAux, -, -⟩ := (generatedFamily L Ω F t hB hg C _ hm).2.2.1
  obtain ⟨h1, h2⟩ := key n _ rfl s f hfSpec14 hs hFlatAux
  exact ⟨s, f, hfSpec14, hs, hFlatAux, h1, h2⟩

end ArithmeticCore.ValuedFunctionFields.Pair
