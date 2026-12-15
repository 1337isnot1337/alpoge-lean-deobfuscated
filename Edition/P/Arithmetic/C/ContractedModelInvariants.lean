/- Reading edition
Shows that a model contracted along contractible components satisfies the Witt weight
bound and the orthogonal core condition, using short chain slope and integrality results
-/

import P.Arithmetic.C.ContractionOfRationalSubcomponents

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.SemistableReduction2

open scoped Classical

open Contraction in
theorem contracted_model_invariants : ContractedModelStep := by
  intro _ _ hStruct hSM L Ω F _ _ _ _ _ _ t hB X b S M hM T D sp p hT _ hOver
  have hOrderCongr : ∀ (f : F) (γ γ' : S.ComponentPlace), γ = γ' → γ.2.order3 (M.red γ.1 f) = γ'.2.order3 (M.red γ'.1 f) := by
    rintro f _ _ rfl; rfl
  have hValLeTwo : ∀ β : D.toSkeleton.ComponentPlace, (S.other4 (S.includeComplementPlace T β)).1 ∈ T → S.val (S.other4 (S.includeComplementPlace T β)).1 ≤ 2 := by
    intro β hj
    have := (hT.small _ hj).2
    omega
  refine ⟨fun β a c c' h1 h2 => ?_, fun w hw => ?_⟩
  · have hs : S.includeComplementPlace T (D.other4 β) = S.next T (S.includeComplementPlace T β) := D.spec β
    have h2' : M.v (S.includeComplementPlace T (D.other4 β)).1 (c' • a) = 1 := h2
    by_cases hj : (S.other4 (S.includeComplementPlace T β)).1 ∈ T
    · have hf : S.includeComplementPlace T (D.other4 β) = S.proximity2 (S.includeComplementPlace T β) := hs.trans (next_of_partner_mem hj)
      rw [hf] at h2'
      have hsum : (∑ᶠ (x) (_ : (M.exists_conjugating D sp p).Over x β), x.order3 a) =
          ∑ᶠ (x) (_ : M.SpecializesToComponent (S.other4 (S.includeComplementPlace T β)).1 x), x.order3 a :=
        finsum_congr fun x => by rw [propext ((hOver β x).trans (iff_of_eq (if_pos hj)))]
      have hn : β ∈ D.toSkeleton.nodeSupport2 ↔ S.proximity2 (S.includeComplementPlace T β) ≠ S.includeComplementPlace T β := by
        rw [D.toSkeleton.mem_int_image_iff]
        constructor
        · intro h e; apply h; apply outside_inclusion_injective; exact hf.trans e
        · intro h e; apply h; rw [← hf]; exact congrArg (S.includeComplementPlace T) e
      rw [hsum, hStruct L Ω F t hB X b S M hM _ (mem_nodes_of_partner_mem (η := S.includeComplementPlace T β) β.1.2 hj) (hValLeTwo β hj) a c c' h1 h2']
      refine congrArg₂ (· + ·) rfl ?_
      by_cases hb : β ∈ D.toSkeleton.nodeSupport2
      · rw [if_pos hb, if_pos (hn.mp hb)]
        exact (hOrderCongr _ _ _ hf).symm
      · rw [if_neg hb, if_neg fun h => hb (hn.mpr h)]
    · have hf : S.includeComplementPlace T (D.other4 β) = S.other4 (S.includeComplementPlace T β) := hs.trans (next_of_partner_not_mem hj)
      rw [hf] at h2'
      have hsum : (∑ᶠ (x) (_ : (M.exists_conjugating D sp p).Over x β), x.order3 a) =
          ∑ᶠ (x) (_ : M.Over x (S.includeComplementPlace T β)), x.order3 a :=
        finsum_congr fun x => by rw [propext ((hOver β x).trans (iff_of_eq (if_neg hj)))]
      have hn : β ∈ D.toSkeleton.nodeSupport2 ↔ S.includeComplementPlace T β ∈ S.nodeSupport2 := by
        rw [D.toSkeleton.mem_int_image_iff, S.mem_int_image_iff]
        constructor
        · intro h e; apply h; apply outside_inclusion_injective; exact hf.trans e
        · intro h e; apply h; rw [← hf]; exact congrArg (S.includeComplementPlace T) e
      rw [hsum, hM.slope (S.includeComplementPlace T β) a c c' h1 h2']
      refine congrArg₂ (· + ·) rfl ?_
      by_cases hb : β ∈ D.toSkeleton.nodeSupport2
      · rw [if_pos hb, if_pos (hn.mp hb)]
        exact (hOrderCongr _ _ _ hf).symm
      · rw [if_neg hb, if_neg fun h => hb (hn.mpr h)]
  · obtain ⟨γ, hγ⟩ := hM.centre w hw
    have hWeightLeOne : ∀ beta6 : S.ComponentPlace, beta6.1 ∈ T → M.CoordPolynomial beta6 = M.CoordPolynomial γ → ∃ β, ∀ a ∈ (M.exists_conjugating D sp p).CoordPolynomial β, w a ≤ 1 := by
      intro beta6 h0 hO
      obtain ⟨δ, hδ, hDeltaEq⟩ := exists_branch_of_mem_contraction hT h0
      have hDeltaMem : δ.1 ∈ T := by rw [hDeltaEq]; exact h0
      refine ⟨compat6 (γ := S.other4 δ) (hT.hInjective41 δ hδ hDeltaMem), fun a ha => ?_⟩
      obtain ⟨haMem35, haMid2, haValLe⟩ := ha
      have hj : (S.other4 (S.other4 δ)).1 ∈ T := by rw [S.mapEq]; exact hDeltaMem
      have hj' : (S.other4 (S.includeComplementPlace T (compat6 (γ := S.other4 δ) (hT.hInjective41 δ hδ hDeltaMem)))).1 ∈ T := hj
      have hf : S.includeComplementPlace T (D.other4 (compat6 (γ := S.other4 δ) (hT.hInjective41 δ hδ hDeltaMem))) = S.proximity2 (S.other4 δ) :=
        (D.spec _).trans (next_of_partner_mem hj')
      have hValLeOne15 : M.v (S.proximity2 (S.other4 δ)).1 a ≤ 1 := by
        have := haValLe
        change M.v (S.includeComplementPlace T (D.other4 (compat6 (γ := S.other4 δ) (hT.hInjective41 δ hδ hDeltaMem)))).1 a ≤ 1 at this
        rwa [hf] at this
      have hHigherZero : ∀ x, M.SpecializesToComponent (S.other4 (S.other4 δ)).1 x → x.OrderAtLeast3 0 a := fun x hx =>
        haMem35 x (((hOver _ x).trans (iff_of_eq (if_pos hj'))).mpr hx)
      have hmem := hSM L Ω F t hB X b S M hM (S.other4 δ) (S.swap_mem_branches_iff.mpr hδ) (hValLeTwo _ hj') a hHigherZero haMid2 hValLeOne15 beta6
        (by rw [S.mapEq, hDeltaEq])
      rw [hO] at hmem
      exact hγ a hmem
    by_cases h1 : γ.1 ∈ T
    · exact hWeightLeOne γ h1 rfl
    by_cases h2 : (S.other4 γ).1 ∈ T
    · exact hWeightLeOne (S.other4 γ) h2 (M.local_ring_swap_eq γ)
    refine ⟨compat6 (γ := γ) h1, fun a ha => ?_⟩
    obtain ⟨haMem35, haMid2, haValLe⟩ := ha
    have h2' : (S.other4 (S.includeComplementPlace T (compat6 (γ := γ) h1))).1 ∉ T := h2
    have hf : S.includeComplementPlace T (D.other4 (compat6 (γ := γ) h1)) = S.other4 γ := (D.spec _).trans (next_of_partner_not_mem h2')
    have hValLeOne15 : M.v (S.other4 γ).1 a ≤ 1 := by
      have := haValLe
      change M.v (S.includeComplementPlace T (D.other4 (compat6 (γ := γ) h1))).1 a ≤ 1 at this
      rwa [hf] at this
    exact hγ a ⟨fun x hx => haMem35 x (((hOver _ x).trans (iff_of_eq (if_neg h2'))).mpr hx), haMid2, hValLeOne15⟩

end ArithmeticCore.ValuedFunctionFields.SemistableReduction2
