/- Reading edition
Assembles many supplied inputs, including derivation, norm and cover data, and weight step
hypotheses, into a main reduction theorem for the valued function field setting.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem main_reduction_assembly2 : NodalReductionStatementStep := by
  intro hC hCover hDerivationAux hRK hDA hNO hNorm hCoverData
  intro L Ω F _ _ _ _ _ _ b S V hb hV
  intro f X hN hNorm2
  have hK : V.GaloisBasis b := hRK L Ω F b S V hb hV
  obtain ⟨sp, hSp, hSpec, hLoc⟩ := hCoverData L Ω F b S V hb hV f hN
  obtain ⟨hOther, -, -⟩ := hNO L Ω F b S V hb hV f hN
  have hFiberEq3 : ∀ β : S.ComponentPlace, (fun x => sp x = S.other4 β ∨ sp x = S.other4 (S.other4 β)) =
      fun x => sp x = β ∨ sp x = S.other4 β := fun β => by
    funext x
    rw [S.mapEq]
    exact propext or_comm
  have hSwapNe : ∀ β ∈ S.nodeSupport2, S.other4 β ≠ β := by
    intro β hβ
    unfold NodalConfiguration.nodeSupport2 at hβ
    rw [Set.Finite.mem_toFinset] at hβ
    exact hβ
  have hBranchClosed : ∀ β ∈ S.nodeSupport2, S.other4 β ∈ S.nodeSupport2 := by
    intro β hβ
    unfold NodalConfiguration.nodeSupport2
    rw [Set.Finite.mem_toFinset]
    show S.other4 (S.other4 β) ≠ S.other4 β
    rw [S.mapEq]
    exact fun h => hSwapNe β hβ h.symm
  have hExistsLoc : ∀ β ∈ S.nodeSupport2, ∃ x ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.other4 β),
      ∃ y ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.other4 β), β.2.order3 (V.red β.1 x) = 1 ∧
      (S.other4 β).2.order3 (V.red (S.other4 β).1 y) = 1 ∧ ∃ c, c ≠ 0 ∧ b c < 1 ∧ x * y = algebraMap Ω F c := by
    intro β hβ
    obtain ⟨t, ht⟩ := hNorm2 β hβ
    have hC' : (fun x => sp x = β ∨ sp x = S.other4 β) = V.Compatibility2 b f β := funext fun x => propext (hSpec β hβ x)
    have hg2 : V.Germ b (S.other4 β) (fun x => sp x = β ∨ sp x = S.other4 β) := by
      rw [← hFiberEq3 β]
      exact hSp (S.other4 β)
    exact hNorm L Ω F b S V hb hV β hβ _ t (hSp β) hg2 (by rw [hC']; exact ht)
  have hlift : ∀ β : S.ComponentPlace, ∃ a ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.other4 β),
      β.2.order3 (V.red β.1 a) = 1 := by
    intro β
    have hp := β.2.order_uniformizer hC.valNeZero
    obtain ⟨a, ha, hr, -⟩ := (hSp β).lift β.2.uniformizer5 (Or.inr (by rw [hp]; norm_num))
    exact ⟨a, ha, by rw [hr]; exact hp⟩
  choose P hP1 hP2 using hlift
  choose! leftParent hX1 rightParent hRightProp2 hX2 hRightIn hc using hExistsLoc
  let o := Fintype.equivFin S.ι
  obtain ⟨par, hpd⟩ : ∃ par : S.ComponentPlace → F, ∀ β, par β = if β ∈ S.nodeSupport2 then
      (if o β.1 < o (S.other4 β).1 then leftParent β else rightParent (S.other4 β)) else P β := ⟨_, fun _ => rfl⟩
  refine ⟨sp, par,
    { toIsReductionModel := hV
      group := fun i a => (hK.valuationCondition i).2 a
      exists_dualising_nodal_derivation2 := ?_
      exists_gauss_norm_eq_weighted_coeff := fun β => (hSp β).exists_gauss_norm_eq_weighted_coeff
      value := fun β a ha => (hSp β).value a ha
      lift := fun β y hy => (hSp β).lift y hy
      slope := ?_
      par := ?_
      centre := hLoc
      count := hOther
      dim := hDA L Ω F b S V hb hV }⟩
  · intro i a h1 h2 g
    have hz := hK.parameterCondition i
    have hnc := ((hCover L Ω F b hb (V.v i) (V.z i)).2 hz).2.2.1
    exact hDerivationAux L Ω F b hb (V.v i) (V.z i) a hz (hC.poleDegree Ω F (V.z i) hnc).1 h1 h2 g
  · intro β a c c' h1 h2
    have ha : a ≠ 0 := by
      rintro rfl
      simp at h1
    refine Eq.trans ((hSp β).slope a ha) ?_
    dsimp only
    rw [hK.reduceUnit β a c h1]
    split_ifs with hβ
    · rw [hK.reduceUnit (S.other4 β) a c' h2]
    · rfl
  · intro β
    dsimp only
    by_cases hβ : β ∈ S.nodeSupport2
    · have hβ' := hBranchClosed β hβ
      have hFstNe : β.1 ≠ (S.other4 β).1 := (S.other β (hSwapNe β hβ)).symm
      have hne' : o β.1 ≠ o (S.other4 β).1 := fun h => hFstNe (o.injective h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have e1 : par β = leftParent β := by rw [hpd, if_pos hβ, if_pos hlt]
        have e2 : par (S.other4 β) = rightParent β := by
          rw [hpd, if_pos hβ', S.mapEq,  if_neg (not_lt.2 hlt.le)]
        obtain ⟨c, hc0, hc1, hxy⟩ := hc    β hβ
        refine ⟨?_, ?_, fun _ => ⟨c, hc0,  hc1, ?_⟩⟩
        · rw [e1]
          exact hX1 β hβ
        · rw [e1]
          exact hX2 β hβ
        · rw [e1, e2]
          exact hxy
      · have e1 : par β = rightParent (S.other4 β) := by rw [hpd, if_pos hβ, if_neg (not_lt.2 hlt.le)]
        have e2 : par (S.other4 β) = leftParent (S.other4 β) := by
          rw [hpd, if_pos hβ', S.mapEq, if_pos       hlt]
        obtain ⟨c, hc0, hc1, hxy⟩ := hc (S.other4     β) hβ'
        refine ⟨?_, ?_, fun _ => ⟨c, hc0, hc1,         ?_⟩⟩
        · rw [e1]
          have h := hRightProp2 (S.other4 β) hβ'
          rw [hFiberEq3 β, loc_partner_eq] at h
          exact h
        · rw [e1]
          have h := hRightIn (S.other4 β) hβ'
          rw [S.mapEq] at h
          exact h
        · rw [e1, e2, mul_comm]
          exact hxy
    · have e1 : par β = P β := by rw [hpd, if_neg hβ]
      refine ⟨?_, ?_, fun h => absurd h hβ⟩
      · rw [e1]
        exact hP1 β
      · rw [e1]
        exact hP2 β

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
