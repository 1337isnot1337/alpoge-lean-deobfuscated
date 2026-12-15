/- Reading edition
Defines point indicator divisors on the branch curves, proves they are nonnegative of
degree at most one, and computes node divisors to assemble the projective line index
statement.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace projective_line_index_holds

variable {L : Type} [Field L] {S : NodalConfiguration L}

def point2 (β : S.ComponentPlace) (i : S.ι) : Divisor2 L (S.K i) :=
  Divisor2.ofFunctionOrZero fun P => if (⟨i, P⟩ : S.ComponentPlace) = β then 1 else 0

theorem point_to_model_apply (β : S.ComponentPlace) (i : S.ι) (P : Place5 L (S.K i)) :
    point2 β i P = if (⟨i, P⟩ : S.ComponentPlace) = β then 1 else 0 := by
  unfold point2
  rw [Divisor2.assemble_apply]
  refine Set.Subsingleton.finite ?_
  intro P hP Q hQ
  have hP' : (⟨i, P⟩ : S.ComponentPlace) = β := by
    by_contra h
    exact hP (if_neg h)
  have hQ' : (⟨i, Q⟩ : S.ComponentPlace) = β := by
    by_contra h
    exact hQ (if_neg h)
  exact eq_of_heq (Sigma.mk.inj (hP'.trans hQ'.symm)).2

theorem pointToModel_self (β : S.ComponentPlace) : point2 β β.1 β.2 = 1 := by
  rw [point_to_model_apply]
  exact if_pos rfl

theorem pointToModel_nonneg (β : S.ComponentPlace) (i : S.ι) : 0 ≤ point2 β i := by
  intro P
  rw [point_to_model_apply]
  split_ifs <;> simp

theorem pointToModel_degree_le_one (β : S.ComponentPlace) (i : S.ι) : (point2 β i).indexWeight ≤ 1 := by
  obtain ⟨j, Q⟩ := β
  by_cases h : i = j
  · subst h
    have e : point2 ⟨i, Q⟩ i = Finsupp.single Q 1 := by
      ext P
      rw [point_to_model_apply, Finsupp.single_apply]
      by_cases hP : P = Q
      · subst hP
        simp
      · have h1 : ¬((⟨i, P⟩ : S.ComponentPlace) = ⟨i, Q⟩) :=
          fun h' => hP (eq_of_heq (Sigma.mk.inj h').2)
        have h2 : ¬(Q = P) := fun h' => hP h'.symm
        rw [if_neg h1, if_neg h2]
    rw [e, Divisor2.indexWeight, Finsupp.sum_single_index rfl]
  · have e : point2 ⟨j, Q⟩ i = 0 := by
      ext P
      have h1 : ¬((⟨i, P⟩ : S.ComponentPlace) = ⟨j, Q⟩) := fun h' => h (congrArg Sigma.fst h')
      rw [point_to_model_apply, if_neg h1]
      rfl
    rw [e, Divisor2.indexWeight, Finsupp.sum_zero_index]
    norm_num

theorem nodeDivisor_nonneg (i : S.ι) (P : Place5 L (S.K i)) : 0 ≤ S.indicatorDivisor i P := by
  unfold NodalConfiguration.indicatorDivisor
  by_cases h : (Function.support fun P : Place5 L (S.K i) =>
      (if (⟨i, P⟩ : S.ComponentPlace) ∈ S.nodeSupport2 then (1 : ℤ) else 0)).Finite
  · rw [Divisor2.assemble_apply _ h]
    split_ifs <;> simp
  · unfold Divisor2.ofFunctionOrZero
    rw [dif_neg h]
    simp

theorem nodeDivisor_at_node {β : S.ComponentPlace} (hβ : β ∈ S.nodeSupport2) : S.indicatorDivisor β.1 β.2 = 1 := by
  unfold NodalConfiguration.indicatorDivisor
  rw [Divisor2.assemble_apply]
  · exact if_pos hβ
  · refine (Set.Finite.preimage sigma_mk_injective.injOn S.nodeSupport2.finite_toSet).subset ?_
    intro Q hQ
    by_contra h
    exact hQ (if_neg h)

end projective_line_index_holds

theorem projective_line_index_holds : CommonConditionReduction := by
  intro k hR hO hInput L Ω F _ _ _ _ _ _ t hB X b S M hM G hG β
  have hC : FunctionFieldInputs := k.saturated_of_lift_base
  have hMod : IsAdaptedModel X b.1 M := k.frame_property_of_model hB X hM
  have hV := hM.toIsReductionModel
  have hGNe := hG.ne β
  have hGNeAlt := hG.ne (S.other4 β)
  have hRatioMem6 : G β / G (S.other4 β) ∈ M.CoordPolynomial (S.other4 β) := by
    have h := hG.other4 (S.other4 β)
    rwa [S.mapEq] at h
  have hA : ∀ c ∈ M.CoordPolynomial β, ∀ γ : S.ComponentPlace,
      (if γ = β ∨ γ = S.other4 β then c * G β else 0) / G γ ∈ M.CoordPolynomial γ ∧
      (if S.other4 γ = β ∨ S.other4 γ = S.other4 β then c * G β else 0) =
        (if γ = β ∨ γ = S.other4 β then c * G β else 0) := by
    intro c hc γ
    have hsym : (S.other4 γ = β ∨ S.other4 γ = S.other4 β) ↔ (γ = β ∨ γ = S.other4 β) := by
      constructor
      · rintro (h | h)
        · right
          rw [← h, S.mapEq]
        · left
          exact S.swap_injective2 h
      · rintro (h | h)
        · right
          rw [h]
        · left
          rw [h, S.mapEq]
    by_cases h : γ = β ∨ γ = S.other4 β
    · rw [if_pos h, if_pos (hsym.mpr h)]
      refine ⟨?_, rfl⟩
      rcases h with rfl | rfl
      · rw [mul_div_assoc, div_self hGNe, mul_one]
        exact hc
      · rw [mul_div_assoc]
        exact (M.ring hC (S.other4 β)).mul_mem
          (show c ∈ M.CoordPolynomial (S.other4 β) by rw [M.local_ring_swap_eq]; exact hc) hRatioMem6
    · rw [if_neg h, if_neg (mt hsym.mp h), zero_div]
      exact ⟨(M.ring hC γ).zero_mem, rfl⟩
  constructor
  · intro hd
    obtain ⟨φ, hφ, hPhiBeta⟩ := hInput L Ω F t hB X b S M hM G (projective_line_index_holds.point2 β)
      (fun γ => if γ = β ∨ γ = S.other4 β then 1 * G β else 0) hG
      (fun i => ⟨projective_line_index_holds.pointToModel_nonneg β i, by
        have h1 := projective_line_index_holds.pointToModel_degree_le_one β i
        have h2 := hd i
        omega⟩)
      (hA 1 ((M.ring hC β).one_mem))
    refine ⟨φ, hφ, ?_⟩
    have h1 := hPhiBeta β
    simp only [true_or, if_true, one_mul] at h1
    rw [sub_div, div_self hGNe] at h1
    have hi : (1 : ℤ) ≤ projective_line_index_holds.point2 β β.1 β.2 + S.indicatorDivisor β.1 β.2 := by
      have := projective_line_index_holds.nodeDivisor_nonneg β.1 β.2
      rw [projective_line_index_holds.pointToModel_self]
      omega
    show β.2.val (M.red β.1 (φ / G β)) = 1
    apply β.2.val_eq_measure hC.existence3 hC.dualSpan hC.valZero hC.valMul
    rw [map_one, ← hV.red_one β.1, ← hV.red_sub (hφ β).2.1 (by simp)]
    exact β.2.bounded_mono232 hi h1
  · intro hd
    have hPar := hM.par β
    obtain ⟨φ, hφ, hPhiBeta⟩ := hInput L Ω F t hB X b S M hM G
      (fun i => projective_line_index_holds.point2 β i + projective_line_index_holds.point2 (S.other4 β) i)
      (fun γ => if γ = β ∨ γ = S.other4 β then M.par β * G β else 0) hG
      (fun i => ⟨add_nonneg (projective_line_index_holds.pointToModel_nonneg β i) (projective_line_index_holds.pointToModel_nonneg _ i), by
        have h1 := projective_line_index_holds.pointToModel_degree_le_one β i
        have h2 := projective_line_index_holds.pointToModel_degree_le_one (S.other4 β) i
        have h3 := hd i
        show S.d i + (projective_line_index_holds.point2 β i + projective_line_index_holds.point2 (S.other4 β) i).indexWeight < componentDegree M G i
        rw [Divisor2.degree_add3]
        omega⟩)
      (hA _ hPar.1)
    refine ⟨φ, hφ, ?_, ?_⟩
    · have h1 := hPhiBeta β
      simp only [true_or, if_true, Finsupp.coe_add, Pi.add_apply] at h1
      have hi : (2 : ℤ) ≤
          projective_line_index_holds.point2 β β.1 β.2 + projective_line_index_holds.point2 (S.other4 β) β.1 β.2 + S.indicatorDivisor β.1 β.2 := by
        have e1 := projective_line_index_holds.pointToModel_self β
        have e2 := projective_line_index_holds.pointToModel_nonneg (S.other4 β) β.1 β.2
        have hFact := projective_line_index_holds.nodeDivisor_nonneg β.1 β.2
        by_cases hn : β ∈ S.nodeSupport2
        · have hNodeDiv := projective_line_index_holds.nodeDivisor_at_node hn
          simp only [Finsupp.coe_zero, Pi.zero_apply] at e2
          omega
        · have ho : S.other4 β = β := S.not_mem_branches_iff.mp hn
          rw [ho, e1]
          omega
      rw [sub_div, mul_div_assoc, div_self hGNe, mul_one,
        hV.red_sub (hφ β).2.1 hPar.1.2.1] at h1
      have hRed := β.2.bounded_mono232 hi h1
      have hp1 : β.2.OrderAtLeast3 1 (M.red β.1 (M.par β)) := Or.inr hPar.2.1.ge
      have hs1 : β.2.OrderAtLeast3 1 (M.red β.1 (φ / G β)) := by
        have h := hC.dualSpan _ _ β.2 1 _ _ (β.2.bounded_mono232 (by norm_num) hRed) hp1
        rwa [sub_add_cancel] at h
      have hp0 : M.red β.1 (M.par β) ≠ 0 := by
        intro h
        have h' := hPar.2.1
        rw [h, Place5.valuation_order_zero] at h'
        norm_num at h'
      by_contra hNonzero
      have hRedTwo : β.2.OrderAtLeast3 2 (M.red β.1 (φ / G β)) := by
        rcases hs1 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      have h := β.2.bounded_sub8 hC.existence3 hC.dualSpan hRedTwo hRed
      rw [sub_sub_cancel] at h
      rcases h with h | h
      · exact hp0 h
      · have h' := hPar.2.1
        omega
    · intro hn
      obtain ⟨c, hc0, hcb, hcSpec⟩ := hPar.2.2 hn
      have hpo := hM.par (S.other4 β)
      have hvo : M.v (S.other4 β).1 (M.par (S.other4 β)) = 1 := by
        have hle := hpo.1.2.1
        rcases hle.lt_or_eq with h | h
        · exfalso
          have h0 := (hV.regularMem _ _ hle).mpr h
          have h' := hpo.2.1
          rw [h0, Place5.valuation_order_zero] at h'
          norm_num at h'
        · exact h
      have hvp : M.v (S.other4 β).1 (M.par β) < 1 := by
        have h := congrArg (M.v (S.other4 β).1) hcSpec
        rw [Valuation.map_mul, hvo, mul_one, hV.ext] at h
        rw [h]
        exact hcb
      have h2 := hPhiBeta (S.other4 β)
      simp only [or_true, if_true, Finsupp.coe_add, Pi.add_apply] at h2
      have hi : (2 : ℤ) ≤ projective_line_index_holds.point2 β (S.other4 β).1 (S.other4 β).2 +
          projective_line_index_holds.point2 (S.other4 β) (S.other4 β).1 (S.other4 β).2 + S.indicatorDivisor (S.other4 β).1 (S.other4 β).2 := by
        have e1 := projective_line_index_holds.pointToModel_self (S.other4 β)
        have e2 := projective_line_index_holds.pointToModel_nonneg β (S.other4 β).1 (S.other4 β).2
        have hNodeDiv := projective_line_index_holds.nodeDivisor_at_node (S.swap_mem_branches_iff.mpr hn)
        simp only [Finsupp.coe_zero, Pi.zero_apply] at e2
        omega
      have hq : M.v (S.other4 β).1 ((φ - M.par β * G β) / G (S.other4 β)) ≤ 1 := by
        rw [sub_div, mul_div_assoc]
        exact hV.val_sub_le_one2 (hφ (S.other4 β)).2.1 (hV.val_mul_le_one2 hPar.1.2.2 hRatioMem6.2.1)
      have hu : M.v (S.other4 β).1 (G (S.other4 β) / G β) ≤ 1 := (hG.other4 β).2.2
      have hRatioMem : G (S.other4 β) / G β ∈ M.CoordPolynomial (S.other4 β) := by
        rw [M.local_ring_swap_eq]
        exact hG.other4 β
      have heq : φ / G β =
          M.par β + (φ - M.par β * G β) / G (S.other4 β) * (G (S.other4 β) / G β) := by
        field_simp
        ring
      rw [heq, hV.mulLe _ _ _ hPar.1.2.2 (hV.val_mul_le_one2 hq hu), hV.addLe _ _ _ hq hu,
        (hV.regularMem _ _ hvp.le).mpr hvp, zero_add]
      have h := (S.other4 β).2.bounded_mul67 hC.existence3 ((S.other4 β).2.bounded_mono232 hi h2)
        (hMod.value (S.other4 β) _ hRatioMem).1
      rwa [add_zero] at h

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
