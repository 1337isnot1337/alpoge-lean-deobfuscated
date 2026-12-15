/- Reading edition
Packs active flags, tags and values into one coordinate function and bounds the auxiliary
size of the pair-consistency, scattered-output and lead-output indicators, assuming
coordinatewise dependence, plus a bucket-coloring existence claim.
-/

module

public import P.Auxiliary.P.PartnerLeaderPairingLemmas
public import P.Auxiliary.S.SignedReductionsAndSortingChecks

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.PairingNetwork
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {ι I J S N T V R NameIndex CodeBit leftConstraintExpr : Type}

def packPairData (fa isAscending : N → F) (tg : N → T → F) (evalCoeffs : N → V → F) (p : N × ((Bool ⊕ T) ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (isAscending p.1)) (tg p.1)) (evalCoeffs p.1)
lemma pairConsistency_packPairData (fa isAscending : N → F) (tg : N → T → F) (evalCoeffs : N → V → F) :
    pairConsistencyIndicator (packPairData fa isAscending tg evalCoeffs) = indicator2 (TaggedPairing (fun n => fa n = 1) isAscending tg evalCoeffs) := pairing_indicator_eq _
lemma dependsOnOneCoord_packPairData {fa isAscending : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {evalCoeffs : (ι → F) → N → V → F}
    (h1 : ∀ n, DependsOnOneCoord (fa · n)) (h2 : ∀ n, DependsOnOneCoord (isAscending · n)) (h3 : ∀ n k, DependsOnOneCoord (tg · n k)) (h4 : ∀ n k, DependsOnOneCoord (evalCoeffs · n k)) (p) :
    DependsOnOneCoord fun x => packPairData (fa x) (isAscending x) (tg x) (evalCoeffs x) p := by
  rcases p with ⟨n, ((_ | _) | k) | k⟩
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype NameIndex] [Fintype CodeBit]
  [Fintype leftConstraintExpr] {M k b : ℕ}

lemma auxSpace_pairConsistency_bound {fa isAscending : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {evalCoeffs : (ι → F) → N → V → F}
    (h1 : ∀ n, DependsOnOneCoord (fa · n)) (h2 : ∀ n, DependsOnOneCoord (isAscending · n)) (h3 : ∀ n k, DependsOnOneCoord (tg · n k)) (h4 : ∀ n k, DependsOnOneCoord (evalCoeffs · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    hasSizeBound (1002 * (M * b ^ 3)) fun x => indicator2 (TaggedPairing (fun n => fa x n = 1) (isAscending x) (tg x) (evalCoeffs x)) := by
  refine ((flagged_consistency_cost_bound hN hM hb).comp (dependsOnOneCoord_packPairData h1 h2 h3 h4)).mono ?_ fun x => pairConsistency_packPairData ..
  have : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 1002 * (M * b * (k + 1) ^ 2) ≤ 1002 * (M * b * b ^ 2) := by gcongr
    _ = _ := by ring

lemma card_mul_le_mul_pow_three (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 :=
  Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by omega) b))

def optionValOrOne (v : R → F) (o : Option R) : F := o.elim 1 v

def IsScatteredOutput (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → NameIndex → F) (out : S → Option R → F) : Prop :=
  TaggedPairing (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma isScatteredOutput_iff {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → NameIndex → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    IsScatteredOutput act ν val nm out ↔ out = activeFiberValue (act · = 1) ν fun i => optionValOrOne (val i) := by
  have hOfOutNone := fun hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s =>
    two_sided_pairing_iff (G := Unit) (ac := (act · = 1)) (fun _ => ()) id ν (fa := fun _ => act) (fb := fun _ s => out s none)
      (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val) (vb := fun _ s r => out s (some r))
      (by simp) (by simpa using hb) (fun _ _ => rfl) fun i j a b _ e => hν i j a b (hn e)
  constructor
  · rintro ⟨H, Z⟩
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => by
      constructor
      · intro a
        obtain ⟨i | s', b, e, r, -⟩ := H (.inr s) a
        exacts [⟨i, b, hn e.symm⟩, absurd rfl r]
      · rintro ⟨i, a, rfl⟩
        obtain ⟨i' | s', b, e, r, -⟩ := H (.inl i) a
        exacts [absurd rfl r, hn e ▸ b]
    refine (eq_scatter_iff hν).2 ⟨fun i a => funext ?_, fun s a => funext ?_⟩
    · rintro (_ | r)
      exacts [(hb _).2 ⟨i, a, rfl⟩, (congrFun ((hOfOutNone hb).1 (fun _ => H) i a) r).symm]
    · rintro (_ | r)
      exacts [(zmod2_eq_zero_or_one _).resolve_right (a ∘ (hb s).1), Z s r (a ∘ (hb s).1)]
  · intro e
    have hb : ∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s := fun s => e ▸ scatter_flag_eq_one_iff (r := none) (fun _ => rfl) s
    obtain ⟨e1, e2⟩ := (eq_scatter_iff hν).1 e
    exact ⟨(hOfOutNone hb).2 (fun i a => funext fun r => (congrFun (e1 i a) (some r)).symm) (),
      fun s r a => congrFun (e2 s (a ∘ (hb s).2)) _⟩

lemma auxSpace_isScatteredOutput_bound [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → NameIndex → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, DependsOnOneCoord (act · i))
    (h2 : ∀ i t, DependsOnOneCoord fun x => nm (ν x i) t) (h3 : ∀ i r, DependsOnOneCoord (val · i r)) (h4 : ∀ s o, DependsOnOneCoord (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card NameIndex + card R + 2 * k + 4 ≤ b) :
    hasSizeBound (1003 * (M * b ^ 3)) fun x => indicator2 (IsScatteredOutput (act x) (ν x) (val x) nm (out x)) := by
  refine of_size_le (indicator_and (auxSpace_pairConsistency_bound (fa := fun x => Sum.elim (act x) fun s => out x s none) ?_ ?_ ?_ ?_ (by simpa) hM hb)
    (indicator_forall fun s => indicator_forall fun r => atom_relation (h4 s none) (h4 s (some r)) (h4 s none) fun a b _ => a ≠ 1 → b = 0)) ?_
  · rintro (i | s)
    exacts [h1 i, h4 s none]
  · rintro (i | s) <;> exact .const _
  · rintro (i | s) t
    exacts [h2 i t, .const _]
  · rintro (i | s) r
    exacts [h3 i r, h4 s _]
  · have := card_mul_le_mul_pow_three (N := S) (M := M) (b := b) (a := card R * 1) (by omega) (by omega)
    omega

def IsLeadOutput (c : J → Bool ⊕ CodeBit → F) (component2 w : J → leftConstraintExpr → F) : Prop :=
  TaggedPairing (GroupAction2 c) (pairLabel c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ GroupAction2 c j → w j t = 0) ∧ (GroupAction2 c j → (pairLabel c j = 0 → w j t = component2 j t))

lemma isLeadOutput_iff {c : J → Bool ⊕ CodeBit → F} {component2 w : J → leftConstraintExpr → F} : IsLeadOutput c component2 w ↔ w = lead c component2 ∧ hasOppositePairs c := by
  rw [IsLeadOutput, pairing_iff_opposite_pairs]
  constructor
  · rintro ⟨⟨h, H⟩, Z⟩
    refine ⟨funext₂ fun j t => ?_, h⟩
    by_cases a : GroupAction2 c j
    · rw [lead, ite_eq_left a, ← (Z _ t).2 (active_leader h a) (leader_label_eq_zero h a)]
      rcases leader_cases (c := c) j with e | e <;> rw [e]
      exact congrFun (H j a) t
    · rw [lead, ite_eq_right a]
      exact (Z j t).1 a
  · rintro ⟨rfl, h⟩
    refine ⟨⟨h, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · simp only [lead, ite_eq_left a, ite_eq_left (active_partner h a), leader_partner h a]
    · simp only [lead, ite_eq_right a, Pi.zero_apply]
    · simp only [lead, ite_eq_left a, routedValue, ite_eq_left r]

lemma auxSpace_isLeadOutput_bound {c : (ι → F) → J → Bool ⊕ CodeBit → F} {component2 w : (ι → F) → J → leftConstraintExpr → F} (h1 : ∀ j t, DependsOnOneCoord (c · j t))
    (h2 : ∀ j t, DependsOnOneCoord (component2 · j t)) (h3 : ∀ j t, DependsOnOneCoord (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card CodeBit + card leftConstraintExpr + 2 * k + 4 ≤ b) :
    hasSizeBound (1131 * (M * b ^ 3)) fun x => indicator2 (IsLeadOutput (c x) (component2 x) (w x)) := by
  refine of_size_le (indicator_and (auxSpace_pairConsistency_bound (fun j => h1 j _) (fun j => h1 j _) (fun j t => h1 j _) h3 hN hM hb)
    (indicator_forall fun j => indicator_forall fun t => indicator_and
      (atom_relation (h1 j (.inl true)) (h3 j t) (h3 j t) fun a b _ => ¬ a = 1 → b = 0)
      (circuit_four_input_pred (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t) fun a r p q => a = 1 → (r = 0 → p = q)))) ?_
  have := card_mul_le_mul_pow_three (N := J) (M := M) (b := b) (a := card leftConstraintExpr) hN (by omega)
  rw [← mul_assoc (card J)]
  omega

def BucketColoringClaim : Prop := ∀ (J CodeBit Kg : Type) [Fintype J] [Fintype CodeBit] [Fintype Kg] (σ η : ℕ), card J ≤ 2 ^ σ → η ≤ σ →
    ∃ col : (J × ((Bool ⊕ CodeBit) ⊕ Kg) → F) → J × Fin η → F,
      hasGraphSizeBound (10 ^ 12 * card J * (card CodeBit + card Kg + σ + 1) ^ 5) col ∧ ∀ c, hasOppositePairs (fun j k => c (j, .inl k)) →
        (∀ i j, sameActiveKey (fun j k => c (j, .inl k)) i j → ∀ t, col c (i, t) = col c (j, t)) ∧
        ∀ (γ : Kg → F) (m : Fin η → F) (ρ : F),
          2 ^ η * #{j | (c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t) ∧
            ∀ t, col c (j, t) = m t} <
          #{j | c (j, .inl (.inl true)) = 1 ∧ c (j, .inl (.inl false)) = ρ ∧ ∀ t, c (j, .inr t) = γ t} + 2 ^ η

def EncodesPermutation {A B : Type} (c : J → Bool ⊕ CodeBit → F) (γ : J → A) (nm : J → B) : Prop :=
  ∀ i j, GroupAction2 c i → GroupAction2 c j → γ i = γ j → pairLabel c i = pairLabel c j → nm i = nm j → i = j

lemma eq_of_mul_card_lt_add {η : ℕ} {A B : Finset J} (nm : J → BinaryVector η) (h : 2 ^ η * #A < #B + 2 ^ η)
    (hn : ∀ i ∈ B, ∀ j ∈ B, nm i = nm j → i = j) {i j : J} (hi : i ∈ A) (hj : j ∈ A) : i = j := by
  have k : #B ≤ 2 ^ η := (card_le_card_of_injOn nm (fun _ _ => mem_univ _) hn).trans (by simp)
  have := Nat.lt_of_mul_lt_mul_left (h.trans_le (show _ ≤ 2 ^ η * 2 by omega))
  exact card_le_one.1 (Nat.le_of_lt_succ this) i hi j hj

lemma exists_coloring_of_claim (hc : BucketColoringClaim) (J CodeBit Kg : Type) [Fintype J] [Fintype CodeBit] [Fintype Kg] {σ η : ℕ}
    (hIndexJ : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ CodeBit → F) → (J → Kg → F) → J → BinaryVector η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ CodeBit → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → BinaryVector η),
        (∀ j t, DependsOnOneCoord (c · j t)) → (∀ j t, DependsOnOneCoord (γ · j t)) → (∀ j t, DependsOnOneCoord (o · j t)) →
        hasSizeBound (10 ^ 12 * card J * (card CodeBit + card Kg + σ + 1) ^ 5) fun x => indicator2 (o x = col (c x) (γ x))) ∧
      ∀ c γ, hasOppositePairs c → (∀ i, GroupAction2 c i → col c γ (partner c i) = col c γ i) ∧
        ∀ nm : J → BinaryVector η, EncodesPermutation c γ nm → EncodesPermutation c γ (col c γ) := by
  obtain ⟨col, h1, h2⟩ := hc J CodeBit Kg σ η hIndexJ hη
  refine ⟨fun c γ j t => col (fun p => p.2.elim (c p.1) (γ p.1)) (j, t), fun ι c γ o l1 hLine hLineAux => ?_, fun c γ h => ?_⟩
  · refine (hasSizeBound.comp h1 (g := fun x => Sum.elim (fun p => p.2.elim (c x p.1) (γ x p.1)) fun p => o x p.1 p.2) ?_).mono
      le_rfl fun x => bool_indicator_congr ?_
    · rintro (⟨j, t | t⟩ | ⟨j, t⟩)
      exacts [l1 j t, hLine j t, hLineAux j t]
    · simp only [Sum.elim_inl, Sum.elim_inr, funext_iff, Prod.forall]
  · obtain ⟨colorWitness, hColorWitness⟩ := h2 (fun p => p.2.elim (c p.1) (γ p.1)) h
    refine ⟨fun i a => funext fun t => (colorWitness i _ (same_key_partner h a) t).symm, fun nm hn i j a b e r m => ?_⟩
    refine eq_of_mul_card_lt_add nm (hColorWitness (γ i) (fun t => col (fun p => p.2.elim (c p.1) (γ p.1)) (i, t)) (pairLabel c i))
      (fun p hp q hq e => ?_) (mem_filter.2 ⟨mem_univ _, ⟨a, rfl, fun _ => rfl⟩, fun _ => rfl⟩)
      (mem_filter.2 ⟨mem_univ _, ⟨b, r.symm, fun t => (congrFun e t).symm⟩, fun t => (congrFun m t).symm⟩)
    obtain ⟨-, p1, p2, hPPointwiseEq⟩ := mem_filter.1 hp
    obtain ⟨-, hQGap, hQValueEq, hQPointwiseEq⟩ := mem_filter.1 hq
    exact hn p q p1 hQGap (funext fun t => (hPPointwiseEq t).trans (hQPointwiseEq t).symm) (p2.trans hQValueEq.symm) e

def packNameTriple {a η : ℕ} (s : BinaryVector a × F × BinaryVector η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma packNameTriple_injective {a η : ℕ} : Function.Injective (packNameTriple (a := a) (η := η)) := fun s s' e =>
  Prod.ext (funext fun t => congrFun e (.inl t))
    (Prod.ext (congrFun e (.inr (.inl ()))) (funext fun t => congrFun e (.inr (.inr t))))
lemma dependsOnOneCoord_packNameTriple {a η : ℕ} {g : (ι → F) → BinaryVector a} {r : (ι → F) → F} {m : (ι → F) → BinaryVector η} (hg : ∀ t, DependsOnOneCoord (g · t))
    (hr : DependsOnOneCoord r) (hm : ∀ t, DependsOnOneCoord (m · t)) (t) : DependsOnOneCoord fun x => packNameTriple (g x, r x, m x) t := by
  rcases t with t | t | t
  exacts [hg t, hr, hm t]

def selectNameOrWord {η : ℕ} (nm w : BinaryVector η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma dependsOnOneCoord_selectName {η : ℕ} {nm w : (ι → F) → BinaryVector η} (hn : ∀ t, DependsOnOneCoord (nm · t)) (hw : ∀ t, DependsOnOneCoord (w · t)) (r) :
    DependsOnOneCoord fun x => selectNameOrWord (nm x) (w x) r := by
  rcases r with ⟨_ | _, t⟩
  exacts [hn t, hw t]

end
end AuxiliaryTheory.SignedSumProduct.PairingNetwork
