/- Reading edition
Transfers bounded valuation representations to a binary valuation and constructs
integer-valued representations for scaled rational evaluations under explicit exponent and
size bounds.
-/

module
public import P.Auxiliary.F.FamilySizeWithAdviceClosure
import P.Auxiliary.V.ValuationSimulationByTableLookup
import P.Auxiliary.S.SubringCountingInvariantLossWeights

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

@[reducible] def Val.binaryValuation (r b D : ℕ) : Val := ⟨b + 2, Fin r, Fin.val, fun _ v =>
  (if v 0 = 0 then 0 else if v 1 = 0 then 1 else -1, (binaryEncode (fun k : Fin b => v k.succ.succ) : ℤ) - D)⟩

theorem representable_by_binary_valuation {V : Val} {T s α r b D : ℕ} {ι I : Type} {Φ : I → (BinaryVector T → ι → F) → LaurentPoly} (hV : V.withinBounds D 0 r)
    (h1 : card V.Index7 * 2 ^ V.a ≤ 2 ^ b) (h2 : 2 * D < 2 ^ b) (h : @hasFamilySizeWithAdvice V _ _ _ s α Φ) :
    @hasFamilySizeWithAdvice (Val.binaryValuation r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ :=
  hasFamilySizeWithAdvice.change_valuation (W := Val.binaryValuation r b D) (V := V) (K := Fin (b + 2))
    (dec := @Val.φ (Val.binaryValuation (r + 1) b D) (0 : Fin (r + 1))) (enc := encodeSignedExponent b D)
    ⟨fun t => ⟨⟨V.var t, (hV t).2.1⟩, Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => decode_encodeSignedExponent h2 ((hV t).2.2 v)⟩ h1 (by simp) h

private lemma exists_binary_relation_decomposition {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @LocalRelation (Val.binaryValuation (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      hasPlainSizeBound 1 (fun x => (sg x : LaurentPoly)) ∧
      (∀ k, hasPlainSizeBound 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => indicator2 (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, binaryEncode (nb x) ≤ 2 ^ b) ∧ ∀ x, @LocalRelation.ev (Val.binaryValuation (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((binaryEncode (nb x) : ℤ) - D)) (sg x : ℤ) := by
  have hDecodeEncode : binaryEncode (binaryDecode (b + 1) D) = D := binaryEncode_binaryDecode (by have := Nat.one_le_two_pow (n := b); rw [pow_succ]; omega)
  have hc : ∀ c : SignType, (c : LaurentPoly) = AddMonoidAlgebra.single 0 (c : ℤ) := by
    intro c; cases c <;> simp [AddMonoidAlgebra.one_def]
  rcases f with s | ⟨t, gt, lits⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => binaryDecode (b + 1) D, ?_, fun k => ?_,
      fun _ => (le_of_eq hDecodeEncode).trans h4, fun x => ?_⟩
    · exact congr_fun2 (V₀ := Val.empty2) (hasSizeBound.val (V₀ := Val.empty2) (ι := Fin 3 ⊕ Fin (b + 2)) (DependsOnOneCoord.coord3 (.inl 0))
        (DependsOnOneCoord.coord3 (.inl 1)) (DependsOnOneCoord.coord3 (.inl 2)) fun a b c => ((s ![a, b, c] : SignType) : LaurentPoly)) fun x =>
          congrArg (fun v => ((s v : SignType) : LaurentPoly)) (funext fun i => by fin_cases i <;> rfl)
    · exact atom_relation (V₀ := Val.empty2) (ι := (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit) (DependsOnOneCoord.coord3 (.inr ()))
        (DependsOnOneCoord.coord3 (.inr ())) (DependsOnOneCoord.coord3 (.inr ())) fun a _ _ => a = binaryDecode (b + 1) D k
    · show ((s _ : SignType) : LaurentPoly) = _
      rw [hDecodeEncode, sub_self, Finsupp.single_zero, hc]
  · let signOf2 : F → F → F → SignType := fun a c d =>
      if gt a = 1 then (if lits 0 c = 0 then 0 else if lits 1 d = 0 then 1 else -1) else 1
    let bits : (Fin 3 ⊕ Fin (b + 2) → F) → Fin b → F := fun y i => lits i.succ.succ (y (.inr i.succ.succ))
    refine ⟨t, fun y => signOf2 (y (.inl 0)) (y (.inr 0)) (y (.inr 1)),
      fun y k => if gt (y (.inl 0)) = 1 then tensorPow_regroup (b + 1) (bits y) k else binaryDecode (b + 1) D k, ?_, fun k => ?_,
      fun y => ?_, fun y => ?_⟩
    · exact hasSizeBound.val (V₀ := Val.empty2) (ι := Fin 3 ⊕ Fin (b + 2)) (DependsOnOneCoord.coord3 (.inl 0)) (DependsOnOneCoord.coord3 (.inr 0))
        (DependsOnOneCoord.coord3 (.inr 1)) fun a c d => ((signOf2 a c d : SignType) : LaurentPoly)
    · exact atom_relation (V₀ := Val.empty2) (ι := (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit) (DependsOnOneCoord.coord3 (.inr ()))
        (DependsOnOneCoord.coord3 (.inl (.inl 0)))
        (@dependsOnOneCoord_padTo Val.empty2 _ _ _ _ (fun x i => bits (fun t => x (.inl t)) i)
          (fun i => (DependsOnOneCoord.coord3 (Sum.inl (Sum.inr i.succ.succ))).map (lits i.succ.succ)) k)
        fun a g c => a = if gt g = 1 then c else binaryDecode (b + 1) D k
    · by_cases hg : gt (y (.inl 0)) = 1
      · simp only [hg, ite_true]
        rw [@binaryEncode_padTo Val.empty2 _ _ (by omega)]
        exact (binaryEncode_lt_two_pow _).le
      · simp only [hg, ite_false]
        exact (le_of_eq hDecodeEncode).trans h4
    · by_cases hg : gt (y (.inl 0)) = 1
      · simp only [hg, ite_true]
        rw [@binaryEncode_padTo Val.empty2 _ _ (by omega)]
        simp only [LocalRelation.ev, Sum.elim_inr, hg, ite_true, mono, signOf2]
        rfl
      · simp only [hg, ite_false]
        rw [hDecodeEncode, sub_self, Finsupp.single_zero]
        simp only [LocalRelation.ev, Sum.elim_inr, hg, ite_false, signOf2]
        simp [AddMonoidAlgebra.one_def]

theorem exists_scaled_integer_representation {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I → (BinaryVector T → ι → F) → LaurentPoly} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @hasFamilySizeWithAdvice (Val.binaryValuation r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (BinaryVector T → ι → F) → ℤ, @hasFamilySizeWithAdvice Val.empty2 _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : LaurentPoly)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * frameEval H r (monomialOf (Finsupp.single 0 (H 0)) * Φ i x) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  choose j sg nb hsg hnb hle hFactorSpec6 using fun f => exists_binary_relation_decomposition (r := r) h4 f
  let K : Encoder.SignedClauseFamily (@LocalRelation (Val.binaryValuation (r + 1) b D)) (@RelationInput (Val.binaryValuation (r + 1) b D)) (r + 1) (b + 1) (2 ^ b) :=
    ⟨j, sg, nb, hsg, hnb, hle⟩
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have := h2 0; simp at this; omega
    · exact hw
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    have : 2 ^ T * (s * 2 ^ b) = s * 2 ^ (b + T) := by rw [pow_add]; ring
    rw [this]; nlinarith [Nat.one_le_two_pow (n := b + T)]
  obtain ⟨Ψ, hΨ, e⟩ := Encoder.exists_integer_family_with_advice (V := Val.binaryValuation (r + 1) b D) (w := w) h1 h0 hw hm h4 K hFactorSpec6 h
  refine ⟨Ψ, hasFamilySizeWithAdvice.mono (V := Val.empty2) hΨ ?_ le_rfl fun _ _ => rfl, e⟩
  have e1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by nlinarith
  have e2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    have : T + r + 5 ≤ 3 * (T + (r + 1) + 1) := by omega
    calc (r + 1) * (T + r + 5) * (w + 1) ≤ (r + 1) * (3 * (T + (r + 1) + 1)) * (w + (r + 1) + 1) := by gcongr; omega
      _ = _ := by ring
  omega

end
end AuxiliaryTheory.SignedSumProduct
