/- Reading edition
Combines a standard filtration, coordinate and coefficient bounds, and an order hypothesis
to bound points in a fibre for a function, place and value.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra
import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.U.UpperTailOrderAtPlaces

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem point_fibre_count_bound : LocalBumpFunctionsStep := by
  intro hC hK hLAux hO L Ω F _ _ _ _ _ _ b S V hb hV f β y hn hβ hy
  have k := hK L Ω F b S V hb hV
  have ch := hLAux L Ω F b S V hb hV f hn.full
  have hOSpec := (hO L Ω F b S V hb hV f hn).2.1
  let Y : ∀ i, S.K i := Function.update (fun i => algebraMap L _ (β.2.val y)) β.1 y
  have hYSelf : Y β.1 = y := Function.update_self ..
  have hYOther : ∀ i, i ≠ β.1 → Y i = algebraMap L _ (β.2.val y) := fun i h => Function.update_of_ne h ..
  have hYGamma : ∀ γ : S.ComponentPlace, γ = β ∨ γ = S.other4 β → γ.2.OrderAtLeast3 0 (Y γ.1) ∧ γ.2.val (Y γ.1) = β.2.val y := by
    have h0 : β.2.OrderAtLeast3 0 (Y β.1) ∧ β.2.val (Y β.1) = β.2.val y := by rw [hYSelf]; exact ⟨hy, rfl⟩
    rintro γ (rfl | rfl)
    · exact h0
    · by_cases h : S.other4 β = β
      · rw [h]; exact h0
      · rw [hYOther _ (S.other β h)]
        exact ⟨Place5.ordGe_zero_algebraMap _ hC.valZero _, Place5.valuation_algebraMap_eq_one3 _ hC.existence3 hC.dualSpan hC.valZero hC.valMul _⟩
  let χ : S.ComponentPlace → L := fun γ => if γ = β ∨ γ = S.other4 β then 1 else 0
  have : ∀ i, ∃ q : S.K i, (i ≠ β.1 → i ≠ (S.other4 β).1 → q = 0) ∧ ∀ P, V.IsRegular3 f ⟨i, P⟩ → P.OrderAtLeast3 0 q ∧ P.OrderAtLeast3 0 (Y i * q) ∧
      (⟨i, P⟩ ∈ insert β S.nodeSupport2 → P.val q = χ ⟨i, P⟩ ∧ P.val (Y i * q) = β.2.val y * χ ⟨i, P⟩) := fun i => by
    by_cases hi : i ≠ β.1 ∧ i ≠ (S.other4 β).1
    · have v0 : ∀ P : Place5 L (S.K i), P.val 0 = 0 := fun P => (P.val_eq_zero_iff hC (Or.inl rfl)).2 (Or.inl rfl)
      refine ⟨0, fun _ _ => rfl, fun P _ => ⟨Or.inl rfl, Or.inl (mul_zero _), fun _ => ?_⟩⟩
      have : χ ⟨i, P⟩ = 0 := if_neg fun h => h.elim (fun h => hi.1 (congrArg Sigma.fst h)) fun h =>
        hi.2 (congrArg Sigma.fst h)
      simp [this, v0]
    obtain ⟨Q, hQ⟩ := exists_pole_of_nonconstant hC ((k.taylorGaussNorm i f).1 (ch.taylorGaussNorm i)).2
    have fin : {P : Place5 L (S.K i) | V.IsRegular3 f ⟨i, P⟩ ∧ (⟨i, P⟩ ∈ insert β S.nodeSupport2 ∨ ¬P.OrderAtLeast3 0 (Y i))}.Finite := by
      refine (((insert β S.nodeSupport2).finite_toSet.preimage
        (sigma_mk_injective (β := fun i => Place5 L (S.K i)) (i := i)).injOn).union
        (t := {P : Place5 L (S.K i) | ¬P.OrderAtLeast3 0 (Y i)}) ?_).subset fun P h => h.2.imp Finset.mem_coe.2 id
      by_cases h0 : Y i = 0
      · simp [h0, Place5.OrderAtLeast3]
      · exact (hC.finiteSupport2 _ _ _ h0).subset fun x h h1 => h (Or.inr h1.ge)
    obtain ⟨q, hqMem, hqEval⟩ := hC.weightEnergy L (S.K i) fin.toFinset Q (fun P => algebraMap L _ (χ ⟨i, P⟩))
      (fun P => 1 + |P.order3 (Y i)|) fun hh => hQ (fin.mem_toFinset.1 hh).1
    refine ⟨q, fun h1 h2 => absurd ⟨h1, h2⟩ hi, fun P hP => ?_⟩
    by_cases hT : P ∈ fin.toFinset
    · have h1 := (order_sub_const_ge_one_iff hC P _ _).1 (P.bounded_mono232 (le_add_of_nonneg_right (abs_nonneg _)) (hqMem P hT))
      suffices P.OrderAtLeast3 0 (Y i * q) ∧ P.val (Y i * q) = β.2.val y * χ ⟨i, P⟩ from ⟨h1.1, this.1, fun _ => ⟨h1.2, this.2⟩⟩
      by_cases h : (⟨i, P⟩ : S.ComponentPlace) = β ∨ ⟨i, P⟩ = S.other4 β
      · have h2 := hYGamma _ h
        exact ⟨by simpa using P.bounded_mul67 hC.existence3 h2.1 h1.1, by
          rw [P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul h2.1 h1.1, h1.2, ← h2.2]⟩
      · have h2 := P.bounded_mul67 hC.existence3 (Or.inr (le_refl (P.order3 (Y i)))) (hqMem P hT)
        rw [← order_sub_const_ge_one_iff hC]
        simp only [χ, if_neg h, map_zero, sub_zero, mul_zero] at h2 ⊢
        exact P.bounded_mono232 (by have := neg_abs_le (P.order3 (Y i)); omega) h2
    · have h1 := hqEval P hT (by rintro rfl; exact hQ hP)
      have h2 := not_or.1 fun h => hT (fin.mem_toFinset.2 ⟨hP, h⟩)
      exact ⟨h1, by simpa using P.bounded_mul67 hC.existence3 (not_not.1 h2.2) h1, fun h => absurd h h2.1⟩
  choose q q0 hq using this
  have sym : ∀ γ, χ γ = χ (S.other4 γ) := fun γ => by
    refine if_congr (or_comm.trans (or_congr ?_ S.swap_injective2.eq_iff.symm)) rfl rfl
    exact ⟨fun h => by rw [h]; exact S.mapEq β, fun h => by rw [← h]; exact (S.mapEq γ).symm⟩
  have nd := fun γ (hγ : γ ∈ S.nodeSupport2) => (hq γ.1 γ.2 (hn.glue γ hγ).1).2.2 (Finset.mem_insert_of_mem hγ)
  obtain ⟨s, hs, e1⟩ := hOSpec q (fun γ hγ => (hq _ _ hγ).1) fun γ hγ => by
    rw [(nd γ hγ).1, (nd _ (S.swap_mem_branches_iff.2 hγ)).1]; exact sym γ
  obtain ⟨a, ha, e2⟩ := hOSpec (fun i => Y i * q i) (fun γ hγ => (hq _ _ hγ).2.1) fun γ hγ => by
    rw [(nd γ hγ).2, (nd _ (S.swap_mem_branches_iff.2 hγ)).2]; exact congrArg _ (sym γ)
  refine ⟨s, hs, a, ha, ?_, fun i h1 h2 => (hV.regularMem _ _ (hs.2 i)).1 (by rw [e1, q0 i h1 h2]), by rw [e1, e2, hYSelf],
    fun h => by rw [e1, e2, hYOther _ (S.other β (S.mem_int_image_iff.1 h)), Algebra.smul_def]⟩
  unfold ReductionData5.ev
  rw [e1, ((hq β.1 β.2 hβ).2.2 (Finset.mem_insert_self _ _)).1]
  exact if_pos (Or.inl rfl)

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
