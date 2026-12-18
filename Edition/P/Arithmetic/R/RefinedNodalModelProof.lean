/- Reading edition
Proves that a filtered chart tree refines to a nodal reduction model with the same
valuations, whose glued branch pairs carry radial parameters given by shifted coordinates.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module
open scoped NNReal Classical

private theorem val_zero2 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (cl : FunctionFieldInputs)
    (P : Place5 k F) : P.val 0 = 0 := (P.val_eq_zero_iff cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem ne_zero_of_order_ne_zero2 {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    {P : Place5 k F} {a : F} (h : P.order3 a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.valuation_order_zero

theorem refined_nodal_model_exists : RefinedNodalModelStep := by
  intro hC hA L Ω F _ _ _ _ _ _ b S V hb hV X B f hT
  obtain ⟨witness, R, ⟨hreg, hap⟩, hR⟩ := hA L Ω F b S V hb hV X B f hT
  have ex : ∀ β, ∃ β', (∀ γ, γ ≠ β → (V.Auxiliary3 Ω f β γ ↔ γ = β')) ∧ (β' ≠ β → (S.branchCanonicalOrder β ≠ 0 ∨ S.branchCanonicalOrder β' ≠ 0) ∧
      ∃ a : Ω, V.ValuationSeparation2 β β' (V.Compatibility2 b f β) (X.x - algebraMap Ω F a)) := fun β => by
    by_cases h : V.IsRegular3 f β
    · rcases witness β h with h | ⟨β', -, h1, h2⟩
      · exact ⟨β, fun γ hγ => ⟨h γ, fun e => absurd e hγ⟩, fun h => absurd rfl h⟩
      · exact ⟨β', fun γ hγ => by rw [h1]; simp [hγ], fun _ => h2⟩
    · exact ⟨β, fun γ hγ => ⟨fun hg => absurd hg.1 h, fun e => absurd e hγ⟩, fun h => absurd rfl h⟩
  choose o spec more using ex
  have glue : ∀ β, o β ≠ β → V.Auxiliary3 Ω f β (o β) := fun β h => (spec β _ h).2 rfl
  have hInvol : ∀ β, o (o β) = β := fun β => by
    by_cases h : o β = β
    · rw [h, h]
    · exact ((spec _ _ (Ne.symm h)).1 (branch_rel_symm (glue β h))).symm
  let W : Finset S.ComponentPlace := Finset.univ.sigma fun i => (S.X i).K.support
  have hW : ∀ γ, γ ∈ W ↔ S.branchCanonicalOrder γ ≠ 0 := fun γ => by simp [W, NodalConfiguration.branchCanonicalOrder]
  have fin : {β | o β ≠ β}.Finite := (W ∪ W.image o).finite_toSet.subset fun β h => by
    rcases (more β h).1 with h | h
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ ((hW _).2 h))
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, (hW _).2 h, hInvol β⟩))
  have other : ∀ β, o β ≠ β → (o β).1 ≠ β.1 := fun β h e => by
    obtain ⟨a, -, ha⟩ := (more β h).2
    exact ha (by rw [e])
  let S' : NodalConfiguration L := { S with other4 := o, mapEq := hInvol, fin := fin, other := other }
  have nodes : ∀ β : S.ComponentPlace, β ∈ fin.toFinset ↔ o β ≠ β := fun β => fin.mem_toFinset
  refine ⟨S', ⟨V.v, V.red, V.z⟩, ⟨hV.ext, hV.inj, hV.mulLe, hV.addLe, hV.chartRegular, hV.regularMem, hV.evaluate3,
    hV.frame⟩, ⟨hT.full, fun β hβ => glue β ((nodes β).1 hβ), ?_⟩, rfl, fun β hβ => (more β ((nodes β).1 hβ)).2⟩
  change 2 * (genus2 Ω F + S.n) ≤ 2 * ∑ i, genus2 L (S.K i) + fin.toFinset.card + 2
  have h1 : ∑ β ∈ R, ((V.identifiedPlaceCount Ω f β : ℤ) - 1) ≤ (R.filter fun β => o β ≠ β).card := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun β _ => ?_
    have : V.identifiedPlaceCount Ω f β ≤ ({β, o β} : Finset S.ComponentPlace).card := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun γ hγ => ?_) (Finset.finite_toSet _)
      by_cases h : γ = β
      · simp [h]
      · simp [(spec β γ h).1 hγ]
    by_cases h : o β = β
    · rw [h, Finset.pair_eq_singleton, Finset.card_singleton] at this
      rw [if_neg (not_not.2 h)]
      omega
    · have := this.trans Finset.card_le_two
      rw [if_pos h]
      omega
  have h2 : (R.filter fun β => o β ≠ β).card + (R.filter fun β => o β ≠ β).card ≤ fin.toFinset.card := by
    nth_rewrite 2 [← Finset.card_image_of_injective _ (Function.LeftInverse.injective hInvol)]
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun γ h h' => ?_)]
    · refine Finset.card_le_card fun γ hγ => (nodes γ).2 ?_
      rcases Finset.mem_union.1 hγ with h | h
      · exact (Finset.mem_filter.1 h).2
      · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 h
        rw [hInvol]
        exact (Finset.mem_filter.1 hβ).2.symm
    · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 h'
      obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hβ
      exact h4 (hap _ h3 _ (Finset.mem_filter.1 h).1 (glue β h4)).symm
  rw [← Nat.cast_sum] at hR
  omega

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
