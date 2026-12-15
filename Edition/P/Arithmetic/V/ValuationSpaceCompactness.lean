/- Reading edition
Encodes valuation subrings of a field as Boolean indicator functions in a compact product
space, proves that the indicator locus is closed, and deduces finite subcover compactness
for families of valuation subring conditions.
-/

import P.Arithmetic.H.HeightBoundReductionChain

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.ValuationCompactness3

variable {K : Type} [Field K]

def IsValuationIndicator (f : K → Bool) : Prop :=
  f 0 = true ∧ f 1 = true ∧ (∀ x y, f x = true → f y = true → f (x + y) = true) ∧
    (∀ x y, f x = true → f y = true → f (x * y) = true) ∧ (∀ x, f x = true → f (-x) = true) ∧
      ∀ x, f x = true ∨ f x⁻¹ = true

def toValuationSubring3 (f : K → Bool) (hf : IsValuationIndicator f) : ValuationSubring K where
  carrier := {x | f x = true}
  zero_mem' := hf.1
  one_mem' := hf.2.1
  add_mem' := fun {a b} ha hb => hf.2.2.1 a b ha hb
  mul_mem' := fun {a b} ha hb => hf.2.2.2.1 a b ha hb
  neg_mem' := fun {a} ha => hf.2.2.2.2.1 a ha
  mem_or_inv_mem' := hf.2.2.2.2.2

theorem mem_to_valuation_subring (f : K → Bool) (hf : IsValuationIndicator f) (x : K) :
    x ∈ toValuationSubring3 f hf ↔ f x = true :=
  Iff.rfl

noncomputable def indicator3 (O : ValuationSubring K) : K → Bool := fun x => @decide (x ∈ O) (Classical.dec _)

theorem indicator_eq_true_iff (O : ValuationSubring K) (x : K) : indicator3 O x = true ↔ x ∈ O := by
  simp [indicator3]

theorem indicator_eq_false_iff (O : ValuationSubring K) (x : K) : indicator3 O x = false ↔ x ∉ O := by
  simp [indicator3]

theorem indicator_is_valuation_indicator (O : ValuationSubring K) : IsValuationIndicator (indicator3 O) := by
  simp only [IsValuationIndicator, indicator_eq_true_iff]
  exact ⟨O.zero_mem, O.one_mem, fun x y => O.add_mem x y, fun x y => O.mul_mem x y, fun x => O.neg_mem x, O.mem_or_inv_mem⟩

theorem valuation_lt_one_iff_zero_or_inv_not_mem (O : ValuationSubring K) (b : K) : O.valuation b < 1 ↔ b = 0 ∨ b⁻¹ ∉ O := by
  by_cases hb : b = 0
  · simp [hb]
  rw [← O.valuation_le_one_iff, map_inv₀]
  have h0 : 0 < O.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hb)
  simp only [hb, false_or, inv_le_one₀ h0, not_le]

theorem is_closed_valuation_indicators : IsClosed {f : K → Bool | IsValuationIndicator f} := by
  have hc : ∀ x : K, Continuous fun f : K → Bool => f x := fun x => continuous_apply x
  simp only [IsValuationIndicator, Set.ofPred_and, Set.ofPred_forall, Set.ofPred_or]
  refine (isClosed_discrete {true} |>.preimage (hc 0)).inter
    ((isClosed_discrete {true} |>.preimage (hc 1)).inter
    ((isClosed_iInter fun x => isClosed_iInter fun y => ?_).inter
    ((isClosed_iInter fun x => isClosed_iInter fun y => ?_).inter
    ((isClosed_iInter fun x => ?_).inter (isClosed_iInter fun x => ?_)))))
  · exact (isClosed_discrete {t : Bool × Bool × Bool | t.1 = true → t.2.1 = true → t.2.2 = true}).preimage
      ((hc x).prodMk ((hc y).prodMk (hc (x + y))))
  · exact (isClosed_discrete {t : Bool × Bool × Bool | t.1 = true → t.2.1 = true → t.2.2 = true}).preimage
      ((hc x).prodMk ((hc y).prodMk (hc (x * y))))
  · exact (isClosed_discrete {t : Bool × Bool | t.1 = true → t.2 = true}).preimage ((hc x).prodMk (hc (-x)))
  · exact ((isClosed_discrete {true}).preimage (hc x)).union ((isClosed_discrete {true}).preimage (hc x⁻¹))

end ArithmeticCore.ImportedLogarithmicSpecialAck.ValuationCompactness3

namespace ArithmeticCore.ImportedLogarithmicSpecialAck

open ValuationCompactness3 in
theorem valuation_cover_compactness : ValuationCoverCompactness := by
  intro K ι _ A B h
  let U : ι → Set (K → Bool) := fun i =>
    (⋂ a ∈ A i, {f | f a = true}) ∩ ⋂ b ∈ B i, {f | b = 0 ∨ f b⁻¹ = false}
  have hc : ∀ x : K, Continuous fun f : K → Bool => f x := fun x => continuous_apply x
  have hU : ∀ i, IsOpen (U i) := fun i =>
    (isOpen_biInter_finset fun a _ => (isOpen_discrete {true}).preimage (hc a)).inter
      (isOpen_biInter_finset fun b _ => (isOpen_discrete {t : Bool | b = 0 ∨ t = false}).preimage (hc b⁻¹))
  have hcov : {f : K → Bool | IsValuationIndicator f} ⊆ ⋃ i, U i := by
    intro f hf
    obtain ⟨i, hA, hB⟩ := h (toValuationSubring3 f hf)
    refine Set.mem_iUnion.2 ⟨i, Set.mem_iInter₂.2 fun a ha => hA a ha, Set.mem_iInter₂.2 fun b hb => ?_⟩
    have := (valuation_lt_one_iff_zero_or_inv_not_mem _ b).1 (hB b hb)
    simpa [mem_to_valuation_subring] using this
  obtain ⟨s, hs⟩ := is_closed_valuation_indicators.isCompact.elim_finite_subcover U hU hcov
  refine ⟨s, fun O => ?_⟩
  obtain ⟨i, hi, hf⟩ := Set.mem_iUnion₂.1 (hs (indicator_is_valuation_indicator O))
  refine ⟨i, hi, fun a ha => (indicator_eq_true_iff O a).1 (Set.mem_iInter₂.1 hf.1 a ha), fun b hb => ?_⟩
  rw [valuation_lt_one_iff_zero_or_inv_not_mem]
  have := Set.mem_iInter₂.1 hf.2 b hb
  simpa [indicator_eq_false_iff] using this

end ArithmeticCore.ImportedLogarithmicSpecialAck
