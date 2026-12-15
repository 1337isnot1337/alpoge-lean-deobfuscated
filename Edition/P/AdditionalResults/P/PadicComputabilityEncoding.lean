/- Reading edition
Provides encoding lemmas for list entries, prefix invariance of a saturation predicate
over p-adic closures, and a computable decode with default used to index algebraic
numbers.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.A.AnalyticThetaArithmeticModel
import P.AdditionalResults.D.DiophantineRelationClosure
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

namespace Transcendence.IsKeyConsistent

open AbelianVarietyArithmetic

theorem eval_congr {Ω : Type} [Field Ω] {v v' : ℕ → Ω} (t : FieldTerm)
    (h : ∀ i ≤ t.centeredMatrixOfCode, v i = v' i) : t.eval v = t.eval v' := by
  induction t with
  | var i => exact h i (Nat.right_le_pair _ _)
  | nat n => rfl
  | add a b ia ib =>
    simp only [FieldTerm.eval]
    rw [ia fun i hi => h i (hi.trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))),
      ib fun i hi => h i (hi.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))]
  | mul a b ia ib =>
    simp only [FieldTerm.eval]
    rw [ia fun i hi => h i (hi.trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))),
      ib fun i hi => h i (hi.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))]
  | neg a ia =>
    simp only [FieldTerm.eval]
    rw [ia fun i hi => h i (hi.trans (Nat.right_le_pair _ _))]
  | inv a ia =>
    simp only [FieldTerm.eval]
    rw [ia fun i hi => h i (hi.trans (Nat.right_le_pair _ _))]

theorem getD_le_encode (L : List ℕ) (i : ℕ) : L.getD i 0 ≤ Encodable.encode L := by
  induction L generalizing i with
  | nil => simp
  | cons a L ih =>
    rw [Encodable.encode_list_cons]
    cases i with
    | zero => exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    | succ i => exact ((ih i).trans (Nat.right_le_pair _ _)).trans (Nat.le_succ _)

theorem isSaturated_congr_prefix {p : ℕ} [Fact p.Prime] (φ : ValuedFieldFormula) {v v' : ℕ → PadicAlgCl p}
    (h : ∀ i ≤ φ.centeredMatrixOfCode, v i = v' i) : φ.realizePadic p v ↔ φ.realizePadic p v' := by
  have l := @Nat.left_le_pair
  have r := @Nat.right_le_pair
  induction φ generalizing v v' with
  | eq a b =>
    simp only [ValuedFieldFormula.realizePadic]
    rw [eval_congr a fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      eval_congr b fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | base a => simp only [ValuedFieldFormula.realizePadic]; rw [eval_congr a fun i hi => h i (hi.trans (r _ _))]
  | int a => simp only [ValuedFieldFormula.realizePadic]; rw [eval_congr a fun i hi => h i (hi.trans (r _ _))]
  | not φ ih => exact not_congr (ih fun i hi => h i (hi.trans (r _ _)))
  | and φ ψ hfApply2 alpha_add_three_le_two_pow_I_two =>
    exact and_congr (hfApply2 fun i hi => h i (hi.trans ((l _ _).trans (r _ _))))
      (alpha_add_three_le_two_pow_I_two fun i hi => h i (hi.trans ((r _ _).trans (r _ _))))
  | ex φ ih =>
    refine exists_congr fun x => ih fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i ((Nat.le_succ i).trans (hi.trans (r _ _)))
  | reindex2 L φ _ =>
    simp only [ValuedFieldFormula.realizePadic]
    rw [show (fun i => v (L.getD i 0)) = fun i => v' (L.getD i 0) from
      funext fun i => h _ ((getD_le_encode L i).trans ((l _ _).trans (r _ _)))]

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem comp_index {Q : PadicRel A} (h : ComputablyDefinable Q) {r : A → ℕ → ℕ}
    (hr : Computable fun x : A × ℕ => r x.1 x.2) :
    ComputablyDefinable fun a p _ v => Q a p fun i => v (r a i) := by
  obtain ⟨φ, hφ, h⟩ := h
  have h0 : ComputablyDefinable fun a p _ v => (φ a).realizePadic p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  refine (h0.comp Computable.id (l := fun a => (List.range ((φ a).centeredMatrixOfCode + 1)).map (r a))
    (tailComplementSum.map (tailComplementSum.computable_list_range4 (tailComplementSum.computable_succ hφ)) hr)).of_iff fun a p _ v => ?_
  rw [h]
  refine isSaturated_congr_prefix _ fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp

def decodeOrDefault (B : Type) [Primcodable B] [Inhabited B] (n : ℕ) : B :=
  (Encodable.decode n : Option B).getD default

theorem decodeOrDefault_encode [Inhabited B] (b : B) : decodeOrDefault B (Encodable.encode b) = b := by simp [decodeOrDefault]

@[fun_prop] theorem computable_decodeOrDefault [Inhabited B] {f : A → ℕ} (hf : Computable f) :
    Computable fun a => decodeOrDefault B (f a) :=
  Computable.option_getD (Computable.decode.comp hf) (Computable.const _)

variable {l : ℕ} [Fact l.Prime] [Primcodable AlgNumbers] (e : AlgNumbers →+* PadicAlgCl l)

abbrev PadicDoubleSequence (l : ℕ) [Fact l.Prime] := ℕ → ℕ → PadicAlgCl l

noncomputable def pairedSequence (V : PadicDoubleSequence l) (n : ℕ) : PadicAlgCl l :=
  Nat.casesOn n.unpair.1 (e (decodeOrDefault AlgNumbers n.unpair.2)) fun s => V s n.unpair.2

variable {e} {P Q : A → PadicDoubleSequence l → Prop} {F G : A → PadicDoubleSequence l → PadicAlgCl l}
  {Z Z' : A → PadicDoubleSequence l → List (PadicAlgCl l)}
end Transcendence.IsKeyConsistent
