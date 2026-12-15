/- Reading edition
Translates expression trees and formulas in both directions while preserving codes,
evaluations and satisfaction, transferring effective arithmetic data to the target
formulation.
-/

import P.AdditionalResults.C.ComputableDefiningMatrixConditions
import P.AdditionalResults.C.ComputableAlgebraicNumbersAndPadicFormulas

private theorem exists_arithmetic_tree_equiv (t : Computable2.FieldTerm) : ∃ s : AbelianVarietyArithmetic.FieldTerm, s.centeredMatrixOfCode = t.centeredMatrixOfCode ∧
    ∀ (Ω : Type) [Field Ω] (v : ℕ → Ω), s.eval v = t.eval v := by
  induction t with
  | var i => exact ⟨.var i, rfl, fun _ _ _ => rfl⟩
  | nat i => exact ⟨.nat i, rfl, fun _ _ _ => rfl⟩
  | add a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.add a b, by simp only [Computable2.FieldTerm.centeredMatrixOfCode, AbelianVarietyArithmetic.FieldTerm.centeredMatrixOfCode, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | mul a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.mul a b, by simp only [Computable2.FieldTerm.centeredMatrixOfCode, AbelianVarietyArithmetic.FieldTerm.centeredMatrixOfCode, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | neg a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.neg a, by simp only [Computable2.FieldTerm.centeredMatrixOfCode, AbelianVarietyArithmetic.FieldTerm.centeredMatrixOfCode, h], fun _ _ _ => congrArg _ (h' ..)⟩
  | inv a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.inv a, by simp only [Computable2.FieldTerm.centeredMatrixOfCode, AbelianVarietyArithmetic.FieldTerm.centeredMatrixOfCode, h], fun _ _ _ => congrArg _ (h' ..)⟩

private theorem exists_arithmetic_formula_equiv (φ : Computable2.ValuedFieldFormula) : ∃ ψ : AbelianVarietyArithmetic.ValuedFieldFormula, ψ.centeredMatrixOfCode = φ.centeredMatrixOfCode ∧
    ∀ (p : ℕ) [Fact p.Prime] v, ψ.realizePadic p v ↔ φ.realizePadic p v := by
  induction φ with
  | eq a b =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro (exists_arithmetic_tree_equiv a) (exists_arithmetic_tree_equiv b)
    exact ⟨.eq a b, by simp only [Computable2.ValuedFieldFormula.centeredMatrixOfCode, AbelianVarietyArithmetic.ValuedFieldFormula.centeredMatrixOfCode, h, k],
      fun _ _ _ => by simp only [Computable2.ValuedFieldFormula.realizePadic, AbelianVarietyArithmetic.ValuedFieldFormula.realizePadic, h', k']⟩
  | base a =>
    obtain ⟨a, h, h'⟩ := exists_arithmetic_tree_equiv a
    exact ⟨.base a, by simp only [Computable2.ValuedFieldFormula.centeredMatrixOfCode, AbelianVarietyArithmetic.ValuedFieldFormula.centeredMatrixOfCode, h],
      fun _ _ _ => by simp only [Computable2.ValuedFieldFormula.realizePadic, AbelianVarietyArithmetic.ValuedFieldFormula.realizePadic, h']⟩
  | int a =>
    obtain ⟨a, h, h'⟩ := exists_arithmetic_tree_equiv a
    exact ⟨.int a, by simp only [Computable2.ValuedFieldFormula.centeredMatrixOfCode, AbelianVarietyArithmetic.ValuedFieldFormula.centeredMatrixOfCode, h],
      fun _ _ _ => by simp only [Computable2.ValuedFieldFormula.realizePadic, AbelianVarietyArithmetic.ValuedFieldFormula.realizePadic, h']⟩
  | not a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.not a, by simp only [Computable2.ValuedFieldFormula.centeredMatrixOfCode, AbelianVarietyArithmetic.ValuedFieldFormula.centeredMatrixOfCode, h],
      fun _ _ _ => by simp only [Computable2.ValuedFieldFormula.realizePadic, AbelianVarietyArithmetic.ValuedFieldFormula.realizePadic, h']⟩
  | and a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.and a b, by simp only [Computable2.ValuedFieldFormula.centeredMatrixOfCode, AbelianVarietyArithmetic.ValuedFieldFormula.centeredMatrixOfCode, h, k],
      fun _ _ _ => by simp only [Computable2.ValuedFieldFormula.realizePadic, AbelianVarietyArithmetic.ValuedFieldFormula.realizePadic, h', k']⟩
  | ex a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.ex a, by simp only [Computable2.ValuedFieldFormula.centeredMatrixOfCode, AbelianVarietyArithmetic.ValuedFieldFormula.centeredMatrixOfCode, h],
      fun _ _ _ => by simp only [Computable2.ValuedFieldFormula.realizePadic, AbelianVarietyArithmetic.ValuedFieldFormula.realizePadic, h']⟩
  | reindex2 l a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.reindex2 l a, by simp only [Computable2.ValuedFieldFormula.centeredMatrixOfCode, AbelianVarietyArithmetic.ValuedFieldFormula.centeredMatrixOfCode, h],
      fun _ _ _ => by simp only [Computable2.ValuedFieldFormula.realizePadic, AbelianVarietyArithmetic.ValuedFieldFormula.realizePadic, h']⟩

private theorem exists_square_slot_tree_equiv (t : AbelianVarietyArithmetic.FieldTerm) : ∃ s : Computable2.FieldTerm, s.centeredMatrixOfCode = t.centeredMatrixOfCode ∧
    ∀ (Ω : Type) [Field Ω] (v : ℕ → Ω), s.eval v = t.eval v := by
  induction t with
  | var i => exact ⟨.var i, rfl, fun _ _ _ => rfl⟩
  | nat i => exact ⟨.nat i, rfl, fun _ _ _ => rfl⟩
  | add a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.add a b, by simp only [AbelianVarietyArithmetic.FieldTerm.centeredMatrixOfCode, Computable2.FieldTerm.centeredMatrixOfCode, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | mul a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.mul a b, by simp only [AbelianVarietyArithmetic.FieldTerm.centeredMatrixOfCode, Computable2.FieldTerm.centeredMatrixOfCode, h, k], fun _ _ _ => congrArg₂ _ (h' ..) (k' ..)⟩
  | neg a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.neg a, by simp only [AbelianVarietyArithmetic.FieldTerm.centeredMatrixOfCode, Computable2.FieldTerm.centeredMatrixOfCode, h], fun _ _ _ => congrArg _ (h' ..)⟩
  | inv a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.inv a, by simp only [AbelianVarietyArithmetic.FieldTerm.centeredMatrixOfCode, Computable2.FieldTerm.centeredMatrixOfCode, h], fun _ _ _ => congrArg _ (h' ..)⟩

private theorem exists_square_slot_formula_equiv (φ : AbelianVarietyArithmetic.ValuedFieldFormula) : ∃ ψ : Computable2.ValuedFieldFormula, ψ.centeredMatrixOfCode = φ.centeredMatrixOfCode ∧
    ∀ (p : ℕ) [Fact p.Prime] v, ψ.realizePadic p v ↔ φ.realizePadic p v := by
  induction φ with
  | eq a b =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro (exists_square_slot_tree_equiv a) (exists_square_slot_tree_equiv b)
    exact ⟨.eq a b, by simp only [AbelianVarietyArithmetic.ValuedFieldFormula.centeredMatrixOfCode, Computable2.ValuedFieldFormula.centeredMatrixOfCode, h, k],
      fun _ _ _ => by simp only [AbelianVarietyArithmetic.ValuedFieldFormula.realizePadic, Computable2.ValuedFieldFormula.realizePadic, h', k']⟩
  | base a =>
    obtain ⟨a, h, h'⟩ := exists_square_slot_tree_equiv a
    exact ⟨.base a, by simp only [AbelianVarietyArithmetic.ValuedFieldFormula.centeredMatrixOfCode, Computable2.ValuedFieldFormula.centeredMatrixOfCode, h],
      fun _ _ _ => by simp only [AbelianVarietyArithmetic.ValuedFieldFormula.realizePadic, Computable2.ValuedFieldFormula.realizePadic, h']⟩
  | int a =>
    obtain ⟨a, h, h'⟩ := exists_square_slot_tree_equiv a
    exact ⟨.int a, by simp only [AbelianVarietyArithmetic.ValuedFieldFormula.centeredMatrixOfCode, Computable2.ValuedFieldFormula.centeredMatrixOfCode, h],
      fun _ _ _ => by simp only [AbelianVarietyArithmetic.ValuedFieldFormula.realizePadic, Computable2.ValuedFieldFormula.realizePadic, h']⟩
  | not a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.not a, by simp only [AbelianVarietyArithmetic.ValuedFieldFormula.centeredMatrixOfCode, Computable2.ValuedFieldFormula.centeredMatrixOfCode, h],
      fun _ _ _ => by simp only [AbelianVarietyArithmetic.ValuedFieldFormula.realizePadic, Computable2.ValuedFieldFormula.realizePadic, h']⟩
  | and a b h k =>
    obtain ⟨⟨a, h, h'⟩, b, k, k'⟩ := And.intro h k
    exact ⟨.and a b, by simp only [AbelianVarietyArithmetic.ValuedFieldFormula.centeredMatrixOfCode, Computable2.ValuedFieldFormula.centeredMatrixOfCode, h, k],
      fun _ _ _ => by simp only [AbelianVarietyArithmetic.ValuedFieldFormula.realizePadic, Computable2.ValuedFieldFormula.realizePadic, h', k']⟩
  | ex a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.ex a, by simp only [AbelianVarietyArithmetic.ValuedFieldFormula.centeredMatrixOfCode, Computable2.ValuedFieldFormula.centeredMatrixOfCode, h],
      fun _ _ _ => by simp only [AbelianVarietyArithmetic.ValuedFieldFormula.realizePadic, Computable2.ValuedFieldFormula.realizePadic, h']⟩
  | reindex2 l a h =>
    obtain ⟨a, h, h'⟩ := h
    exact ⟨.reindex2 l a, by simp only [AbelianVarietyArithmetic.ValuedFieldFormula.centeredMatrixOfCode, Computable2.ValuedFieldFormula.centeredMatrixOfCode, h],
      fun _ _ _ => by simp only [AbelianVarietyArithmetic.ValuedFieldFormula.realizePadic, Computable2.ValuedFieldFormula.realizePadic, h']⟩

theorem Computable2.Vojta.to_computable_arithmetic_data [Primcodable AbelianVarietyArithmetic.AlgNumbers] {e : AbelianVarietyArithmetic.PadicEmbeddings} (h : Computable2.Vojta e) : AbelianVarietyArithmetic.EffectiveEmbedding e :=
  ⟨h.add, h.mul, h.sat.of_eq fun _ => exists_congr fun _ =>
    ⟨fun ⟨φ, a, b⟩ => (exists_arithmetic_formula_equiv φ).imp fun _ k => ⟨k.1.trans a, (k.2 ..).2 b⟩,
      fun ⟨φ, a, b⟩ => (exists_square_slot_formula_equiv φ).imp fun _ k => ⟨k.1.trans a, (k.2 ..).2 b⟩⟩⟩
