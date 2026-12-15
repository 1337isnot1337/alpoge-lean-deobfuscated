/- Reading edition
Establishes closure properties of predicates and functions uniformly computable over
algebraically closed p-adic fields, including Boolean connectives, bounded quantifiers,
and decidability when the encoding is computable.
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
import P.AdditionalResults.P.PadicComputabilityEncoding

namespace DefinableSets.U

open AbelianVarietyArithmetic
open Transcendence.IsKeyConsistent (PadicDoubleSequence pairedSequence decodeOrDefault decodeOrDefault_encode isSaturated_congr_prefix comp_index)
variable {A B : Type} [Primcodable A] [Primcodable B] [Primcodable AlgNumbers] (e : PadicEmbeddings)

abbrev PadicPredicate (A : Type) := A → ∀ (l : ℕ) [Fact l.Prime], PadicDoubleSequence l → Prop

abbrev PadicFunctional (A : Type) := A → ∀ (l : ℕ) [Fact l.Prime], PadicDoubleSequence l → PadicAlgCl l

def IsComputablePredicate (P : PadicPredicate A) : Prop :=
  ∃ Q : PadicRel A, ComputablyDefinable Q ∧ ∀ a l [Fact l.Prime] V, P a l V ↔ Q a l (pairedSequence (e l) V)

def IsUniformlyComputable (F : PadicFunctional A) : Prop :=
  ∃ G : PadicFunctionFamily (A × ℕ), IsTermDefinable G ∧ ∀ a k l [Fact l.Prime] V,
    F a l (fun s => V (s + k)) = G (a, k) l (pairedSequence (e l) V)

variable {e} {P Q : PadicPredicate A} {F G : PadicFunctional A}
namespace IsUniformlyComputable

theorem coord3 (s : ℕ) {i : A → ℕ} (hi : Computable i) : IsUniformlyComputable e fun a _ _ V => V s (i a) :=
  ⟨_, IsTermDefinable.coord3 (i := fun x : A × ℕ => Nat.pair (s + x.2 + 1) (i x.1)) (by fun_prop),
    fun a k l _ V => by simp [pairedSequence]⟩

theorem const {c : A → AlgNumbers} (hc : Computable c) : IsUniformlyComputable e fun a l _ _ => e l (c a) :=
  ⟨_, IsTermDefinable.coord3 (i := fun x : A × ℕ => Nat.pair 0 (Encodable.encode (c x.1))) (by fun_prop),
    fun a k l _ V => by simp [pairedSequence, decodeOrDefault_encode]⟩

theorem computable_zero : IsUniformlyComputable e fun (_ : A) _ _ _ => 0 := ⟨_, IsTermDefinable.computable_zero, fun _ _ _ _ _ => rfl⟩

theorem mul (h : IsUniformlyComputable e F) (h' : IsUniformlyComputable e G) : IsUniformlyComputable e fun a l _ V => F a l V * G a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, hf.mul hg, fun a k l _ V => by simp only [h, h']⟩

theorem list_sum {F : PadicFunctional (A × B)} (h : IsUniformlyComputable e F) {L : A → List B}
    (hL : Computable L) : IsUniformlyComputable e fun a l _ V => ((L a).map fun b => F (a, b) l V).sum := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, IsTermDefinable.list_sum (hf.comp (g := fun x : (A × ℕ) × B => ((x.1.1, x.2), x.1.2))
    (by fun_prop)) (l := fun x => L x.1) (by fun_prop), fun a k l _ V => by simp only [h]⟩

theorem computable_list_prod {F : PadicFunctional (A × B)} (h : IsUniformlyComputable e F) {L : A → List B}
    (hL : Computable L) : IsUniformlyComputable e fun a l _ V => ((L a).map fun b => F (a, b) l V).prod := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, IsTermDefinable.computable_list_prod (hf.comp (g := fun x : (A × ℕ) × B => ((x.1.1, x.2), x.1.2))
    (by fun_prop)) (l := fun x => L x.1) (by fun_prop), fun a k l _ V => by simp only [h]⟩

theorem eq (h : IsUniformlyComputable e F) (h' : IsUniformlyComputable e G) : IsComputablePredicate e fun a l _ V => F a l V = G a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, (hf.eq hg).index (g := fun a : A => (a, 0)) (by fun_prop), fun a l _ V => by
    rw [← h, ← h']; rfl⟩

end IsUniformlyComputable

namespace IsComputablePredicate

theorem of_iff (h : IsComputablePredicate e P) (h' : ∀ a l [Fact l.Prime] V, P a l V ↔ Q a l V) : IsComputablePredicate e Q := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hg, fun a l _ V => (h' _ _ _).symm.trans (h a l V)⟩

theorem comp (h : IsComputablePredicate e P) {g : B → A} (hg : Computable g) : IsComputablePredicate e fun b l _ V => P (g b) l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.index hg, fun a l _ V => h _ l V⟩

theorem not2 (h : IsComputablePredicate e P) : IsComputablePredicate e fun a l _ V => ¬ P a l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.not2, fun a l _ V => by simp only [h]⟩

theorem conj2 (h : IsComputablePredicate e P) (h' : IsComputablePredicate e Q) : IsComputablePredicate e fun a l _ V => P a l V ∧ Q a l V := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨_, hf.conj2 hg, fun a l _ V => by simp only [h, h']⟩

theorem imp3 (h : IsComputablePredicate e P) (h' : IsComputablePredicate e Q) : IsComputablePredicate e fun a l _ V => P a l V → Q a l V :=
  (h.conj2 h'.not2).not2.of_iff fun _ _ _ _ => by tauto

theorem const {q : A → Prop} (hq : ComputablePred q) : IsComputablePredicate e fun a _ _ _ => q a :=
  ⟨_, ComputablyDefinable.const hq, fun _ _ _ _ => Iff.rfl⟩

theorem forall_mem_list2 {R : A → PadicPredicate B} {L : A → List B} (hL : Computable L)
    (h : IsComputablePredicate e fun (x : A × B) l _ V => R x.1 x.2 l V) :
    IsComputablePredicate e fun a l _ V => ∀ b ∈ L a, R a b l V := by
  obtain ⟨f, hf, h⟩ := h
  exact ⟨_, hf.forall_mem_list2 hL, fun a l _ V => forall₂_congr fun b _ => h (a, b) l V⟩

theorem exists_mem_list2 {R : A → PadicPredicate B} {L : A → List B} (hL : Computable L)
    (h : IsComputablePredicate e fun (x : A × B) l _ V => R x.1 x.2 l V) : IsComputablePredicate e fun a l _ V => ∃ b ∈ L a, R a b l V :=
  (forall_mem_list2 (R := fun a b l _ V => ¬ R a b l V) hL h.not2).not2.of_iff fun _ _ _ _ => by simp

theorem forall_lt2 {R : A → PadicPredicate ℕ} {n : A → ℕ} (hn : Computable n)
    (h : IsComputablePredicate e fun (x : A × ℕ) l _ V => R x.1 x.2 l V) : IsComputablePredicate e fun a l _ V => ∀ b < n a, R a b l V :=
  (forall_mem_list2 (tailComplementSum.computable_list_range4 hn) h).of_iff fun _ _ _ _ => by simp

theorem exists_lt2 {R : A → PadicPredicate ℕ} {n : A → ℕ} (hn : Computable n)
    (h : IsComputablePredicate e fun (x : A × ℕ) l _ V => R x.1 x.2 l V) : IsComputablePredicate e fun a l _ V => ∃ b < n a, R a b l V :=
  (exists_mem_list2 (tailComplementSum.computable_list_range4 hn) h).of_iff fun _ _ _ _ => by simp

theorem ex {R : A → ∀ (l : ℕ) [Fact l.Prime], (ℕ → PadicAlgCl l) → PadicDoubleSequence l → Prop}
    (h : IsComputablePredicate e fun a l _ V => R a l (V 0) fun s => V (s + 1)) :
    IsComputablePredicate e fun a l _ V => ∃ w, R a l w V := by
  obtain ⟨_, ⟨φ, hφ, h0⟩, h⟩ := h
  have h1 : ComputablyDefinable fun a p _ v => (φ a).realizePadic p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  let r : A → ℕ → ℕ := fun a i => if i.unpair.1 = 1 then i.unpair.2 else (φ a).centeredMatrixOfCode + 1 +
    if i.unpair.1 = 0 then i else Nat.pair (i.unpair.1 - 1) i.unpair.2
  have hr : Computable fun x : A × ℕ => r x.1 x.2 :=
    tailComplementSum.ite_guard (tailComplementSum.pred_eq (by fun_prop) (by fun_prop)) (by fun_prop) (tailComplementSum.add (tailComplementSum.computable_succ (hφ.comp Computable.fst))
      (tailComplementSum.ite_guard (tailComplementSum.pred_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)))
  refine ⟨_, (comp_index h1 hr).exists_list (tailComplementSum.computable_succ hφ), fun a l _ V => ?_⟩
  have key : ∀ (w : ℕ → PadicAlgCl l) (wl : List (PadicAlgCl l)), wl.length = (φ a).centeredMatrixOfCode + 1 →
      (∀ i ≤ (φ a).centeredMatrixOfCode, wl.getD i 0 = w i) →
      (R a l w V ↔ (φ a).realizePadic l fun i => coordinate4 wl (pairedSequence (e l) V) (r a i)) := by
    intro w wl h2 h3
    refine ((h a l fun s => Nat.casesOn s w V).trans (h0 _ _ _)).trans (isSaturated_congr_prefix _ fun i hi => ?_)
    have h4 := (Nat.unpair_right_le i).trans hi
    simp only [r]
    rcases h5 : i.unpair.1 with _ | _ | s
    · simp only [zero_ne_one, if_false, if_true, prepend_apply_length_add h2, pairedSequence, h5]
      rfl
    · rw [if_pos (by rfl), prependVals_of_lt _ (by omega), ← List.getD_eq_getElem _ 0, h3 _ h4]
      simp only [pairedSequence, h5]
      rfl
    · rw [if_neg (by omega), if_neg (by omega), prepend_apply_length_add h2]
      simp [pairedSequence, h5]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨(List.range ((φ a).centeredMatrixOfCode + 1)).map w, by simp, (key w _ (by simp) fun i hi => ?_).mp hw⟩
    rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
    simp
  · rintro ⟨wl, h2, h3⟩
    exact ⟨_, (key (fun i => wl.getD i 0) wl h2 fun _ _ => rfl).mpr h3⟩

theorem all {R : A → ∀ (l : ℕ) [Fact l.Prime], (ℕ → PadicAlgCl l) → PadicDoubleSequence l → Prop}
    (h : IsComputablePredicate e fun a l _ V => R a l (V 0) fun s => V (s + 1)) :
    IsComputablePredicate e fun a l _ V => ∀ w, R a l w V :=
  (ex (R := fun a l _ w V => ¬ R a l w V) h.not2).not2.of_iff fun _ _ _ _ => by simp

theorem computablePred_of_effective (he : EffectiveEmbedding e) (h : IsComputablePredicate e P) :
    ComputablePred fun x : A × ℕ => ∃ _ : Fact x.2.Prime, P x.1 x.2 fun _ _ => 0 := by
  obtain ⟨_, ⟨φ, hφ, h0⟩, h⟩ := h
  have h1 : ComputablyDefinable fun a p _ v => (φ a).realizePadic p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  refine (tailComplementSum.pred_comp (h1.computablePred_eval he) (g := fun x : A × ℕ => (x.1, x.2,
    (List.range ((φ x.1).centeredMatrixOfCode + 1)).map fun i => if i.unpair.1 = 0 then decodeOrDefault AlgNumbers i.unpair.2 else 0))
    (Computable.fst.pair (Computable.snd.pair (tailComplementSum.map (tailComplementSum.computable_list_range4 (tailComplementSum.computable_succ (hφ.comp Computable.fst)))
      (tailComplementSum.ite_guard (tailComplementSum.pred_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)))))).of_eq
    fun x => ?_
  obtain ⟨a, l⟩ := x
  refine exists_congr fun _ => ?_
  refine (isSaturated_congr_prefix _ fun i hi => ?_).trans ((h a l fun _ _ => 0).trans (h0 _ _ _)).symm
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp only [List.getElem_map, List.getElem_range, pairedSequence]
  rcases i.unpair.1 with _ | s <;> simp

end IsComputablePredicate

end DefinableSets.U
