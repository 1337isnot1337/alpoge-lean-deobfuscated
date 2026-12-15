/- Reading edition
Packs pairing data into vectors, bounds indicator sizes for tagged pairings, scattered
outputs and lead outputs, and states the bucket coloring claim used to separate names
among active nodes.
-/

module
public import P.Auxiliary.P.PartnerPairingAndRouting
public import P.Auxiliary.S.SignMatrixAndSortingCircuits

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.MainStep2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {ι I J S N T V R NameIndex2 CodeBit WitnessIndex : Type}

def packPairData (fa isAscending : N → F) (tg : N → T → F) (valueMap3 : N → V → F) (p : N × ((Bool ⊕ T) ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => cond b (fa p.1) (isAscending p.1)) (tg p.1)) (valueMap3 p.1)
lemma pairConsistency_packPairData (fa isAscending : N → F) (tg : N → T → F) (valueMap3 : N → V → F) :
    pairConsistencyIndicator (packPairData fa isAscending tg valueMap3) = indicator2 (TaggedPairing (fun n => fa n = 1) isAscending tg valueMap3) := by
  exact pairing_indicator_eq _
lemma dependsOnOneCoord_packPairData {fa isAscending : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {valueMap3 : (ι → F) → N → V → F}
    (h1 : ∀ n, DependsOnOneCoord (fa · n)) (h2 : ∀ n, DependsOnOneCoord (isAscending · n)) (h3 : ∀ n k, DependsOnOneCoord (tg · n k)) (h4 : ∀ n k, DependsOnOneCoord (valueMap3 · n k)) (p) :
    DependsOnOneCoord fun x => packPairData (fa x) (isAscending x) (tg x) (valueMap3 x) p := by
  obtain ⟨n, ((_ | _) | k) | k⟩ := p
  exacts [h2 n, h1 n, h3 n k, h4 n k]

variable [Fintype I] [Fintype J] [Fintype S] [Fintype N] [Fintype T] [Fintype V] [Fintype R] [Fintype NameIndex2] [Fintype CodeBit]
  [Fintype WitnessIndex] {M k b : ℕ}

lemma auxSpace_pairConsistency_bound {fa isAscending : (ι → F) → N → F} {tg : (ι → F) → N → T → F} {valueMap3 : (ι → F) → N → V → F}
    (h1 : ∀ n, DependsOnOneCoord (fa · n)) (h2 : ∀ n, DependsOnOneCoord (isAscending · n)) (h3 : ∀ n k, DependsOnOneCoord (tg · n k)) (h4 : ∀ n k, DependsOnOneCoord (valueMap3 · n k))
    (hN : card N ≤ M) (hM : M ≤ 2 ^ k) (hb : card T + card V + 2 * k + 4 ≤ b) :
    hasSizeBound (1002 * (M * b ^ 3)) fun x => indicator2 (TaggedPairing (fun n => fa x n = 1) (isAscending x) (tg x) (valueMap3 x)) := by
  have hk : (k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hs : M * b * (k + 1) ^ 2 ≤ M * b ^ 3 :=
    calc M * b * (k + 1) ^ 2 ≤ M * b * b ^ 2 := Nat.mul_le_mul_left _ hk
      _ = M * b ^ 3 := by ring
  exact ((flagged_consistency_cost_bound (J := N) (CodeBit := T) (Kv := V) hN hM hb).comp (g := fun x => packPairData (fa x) (isAscending x) (tg x) (valueMap3 x))
    (dependsOnOneCoord_packPairData h1 h2 h3 h4)).mono (Nat.mul_le_mul_left 1002 hs) fun x => pairConsistency_packPairData _ _ _ _

lemma card_mul_le_mul_pow_three (h1 : card N ≤ M) {a : ℕ} (h : a ≤ b) : card N * a ≤ M * b ^ 3 := by
  exact Nat.mul_le_mul h1 (h.trans (Nat.le_self_pow (by norm_num) b))

private lemma depends_on_one_coord_const [Nonempty ι] (a : F) : DependsOnOneCoord fun _ : ι → F => a :=
  ⟨Classical.arbitrary ι, fun _ => a, fun _ => rfl⟩

def optionValOrOne (v : R → F) (o : Option R) : F := o.elim 1 v

def IsScatteredOutput (act : I → F) (ν : I → S) (val : I → R → F) (nm : S → NameIndex2 → F) (out : S → Option R → F) : Prop :=
  TaggedPairing (fun n => Sum.elim act (fun s => out s none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
    (Sum.elim (fun i => nm (ν i)) nm) (Sum.elim val fun s r => out s (some r)) ∧
  ∀ s r, out s none ≠ 1 → out s (some r) = 0

lemma isScatteredOutput_iff {act : I → F} {ν : I → S} {val : I → R → F} {nm : S → NameIndex2 → F} {out : S → Option R → F}
    (hn : nm.Injective) (hν : ∀ i j, act i = 1 → act j = 1 → ν i = ν j → i = j) :
    IsScatteredOutput act ν val nm out ↔ out = activeFiberValue (act · = 1) ν fun i => optionValOrOne (val i) := by
  have key : (∀ s, out s none = 1 ↔ ∃ i, act i = 1 ∧ ν i = s) →
      (IsScatteredOutput act ν val nm out ↔ out = activeFiberValue (act · = 1) ν fun i => optionValOrOne (val i)) := by
    intro hb
    have hp := two_sided_pairing_iff (ac := fun i => act i = 1) (G := Unit) (fun _ => ()) id ν (fa := fun _ => act)
      (fb := fun _ s => out s none) (ta := fun _ i => nm (ν i)) (tb := fun _ => nm) (va := fun _ => val)
      (vb := fun _ s r => out s (some r)) (fun _ n => by simp) (fun _ s => by simpa using hb s) (fun _ _ => rfl)
      (fun i j hi hj _ e => hν i j hi hj (hn e))
    rw [eq_scatter_iff hν]
    constructor
    · rintro ⟨hP, hDataZ⟩
      have h := hp.1 fun _ => hP
      refine ⟨fun i hi => funext fun o => ?_, fun s hs => funext fun o => ?_⟩
      · cases o with
        | none => exact (hb _).2 ⟨i, hi, rfl⟩
        | some r => exact (congrFun (h i hi) r).symm
      · have h1 : out s none ≠ 1 := fun e => hs ((hb s).1 e)
        cases o with
        | none => exact (zmod2_eq_zero_or_one _).resolve_right h1
        | some r => exact hDataZ s r h1
    · rintro ⟨h1, h2⟩
      refine ⟨hp.2 (fun i hi => funext fun r => (congrFun (h1 i hi) (some r)).symm) (), fun s r hs => ?_⟩
      exact congrFun (h2 s fun ⟨i, hi, e⟩ => hs ((hb s).2 ⟨i, hi, e⟩)) (some r)
  constructor
  · intro h
    refine (key fun s => ?_).1 h
    obtain ⟨hP, -⟩ := h
    constructor
    · intro hs
      obtain ⟨j, hj, ht, hr, -, -⟩ := hP (.inr s) hs
      rcases j with i | s'
      · exact ⟨i, hj, hn ht.symm⟩
      · exact absurd rfl hr
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨j, hj, ht, hr, -, -⟩ := hP (.inl i) hi
      rcases j with i' | s'
      · exact absurd rfl hr
      · obtain rfl : s' = ν i := hn ht.symm
        exact hj
  · intro h
    refine (key fun s => ?_).2 h
    rw [h]
    exact scatter_flag_eq_one_iff (ac := fun i => act i = 1) (v := fun i => optionValOrOne (val i)) (fun _ => rfl) s

lemma auxSpace_isScatteredOutput_bound [Nonempty ι] {act : (ι → F) → I → F} {ν : (ι → F) → I → S} {val : (ι → F) → I → R → F}
    (nm : S → NameIndex2 → F) {out : (ι → F) → S → Option R → F} (h1 : ∀ i, DependsOnOneCoord (act · i))
    (h2 : ∀ i t, DependsOnOneCoord fun x => nm (ν x i) t) (h3 : ∀ i r, DependsOnOneCoord (val · i r)) (h4 : ∀ s o, DependsOnOneCoord (out · s o))
    (hN : card I + card S ≤ M) (hM : M ≤ 2 ^ k) (hb : card NameIndex2 + card R + 2 * k + 4 ≤ b) :
    hasSizeBound (1003 * (M * b ^ 3)) fun x => indicator2 (IsScatteredOutput (act x) (ν x) (val x) nm (out x)) := by
  have hP := auxSpace_pairConsistency_bound (N := I ⊕ S) (T := NameIndex2) (V := R) (M := M) (k := k) (b := b)
    (fa := fun x => Sum.elim (act x) fun s => out x s none) (isAscending := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun x => Sum.elim (fun i => nm (ν x i)) nm) (valueMap3 := fun x => Sum.elim (val x) fun s r => out x s (some r))
    (by rintro (i | s); exacts [h1 i, h4 s none]) (by rintro (i | s); exacts [depends_on_one_coord_const _, depends_on_one_coord_const _])
    (by rintro (i | s) t; exacts [h2 i t, depends_on_one_coord_const _]) (by rintro (i | s) r; exacts [h3 i r, h4 s (some r)])
    (by rw [Fintype.card_sum]; exact hN) hM hb
  have hDataZ : hasSizeBound (card S * (card R * 1)) fun x => indicator2 (∀ s r, out x s none ≠ 1 → out x s (some r) = 0) :=
    indicator_forall fun s => indicator_forall fun r => atom_relation (h4 s none) (h4 s (some r)) (h4 s none) fun a v _ => a ≠ 1 → v = 0
  have hc := card_mul_le_mul_pow_three (N := S) (M := M) (b := b) (a := card R) (by omega) (by omega)
  exact (indicator_and hP hDataZ).mono (by nlinarith) fun x => rfl

def IsLeadOutput (c : J → Bool ⊕ CodeBit → F) (component2 w : J → WitnessIndex → F) : Prop :=
  TaggedPairing (GroupAction2 c) (pairLabel c) (fun j k => c j (.inr k)) w ∧
    ∀ j t, (¬ GroupAction2 c j → w j t = 0) ∧ (GroupAction2 c j → (pairLabel c j = 0 → w j t = component2 j t))

lemma isLeadOutput_iff {c : J → Bool ⊕ CodeBit → F} {component2 w : J → WitnessIndex → F} : IsLeadOutput c component2 w ↔ w = lead c component2 ∧ hasOppositePairs c := by
  rw [IsLeadOutput, pairing_iff_opposite_pairs]
  constructor
  · rintro ⟨⟨hWitness, hm⟩, h⟩
    refine ⟨funext fun j => funext fun t => ?_, hWitness⟩
    by_cases a : GroupAction2 c j
    · rw [lead, ite_eq_left a]
      have e : w j = w (routedValue c j) := by
        rcases leader_cases (c := c) j with e | e <;> rw [e]
        exact hm j a
      rw [e]
      exact (h _ t).2 (active_leader hWitness a) (leader_label_eq_zero hWitness a)
    · rw [lead, ite_eq_right a]
      exact (h j t).1 a
  · rintro ⟨rfl, hWitness⟩
    refine ⟨⟨hWitness, fun i a => ?_⟩, fun j t => ⟨fun a => ?_, fun a r => ?_⟩⟩
    · rw [lead, lead, ite_eq_left a, ite_eq_left (active_partner hWitness a), leader_partner hWitness a]
    · rw [lead, ite_eq_right a]
      rfl
    · rw [lead, ite_eq_left a, routedValue, ite_eq_left r]

lemma auxSpace_isLeadOutput_bound {c : (ι → F) → J → Bool ⊕ CodeBit → F} {component2 w : (ι → F) → J → WitnessIndex → F} (h1 : ∀ j t, DependsOnOneCoord (c · j t))
    (h2 : ∀ j t, DependsOnOneCoord (component2 · j t)) (h3 : ∀ j t, DependsOnOneCoord (w · j t)) (hN : card J ≤ M) (hM : M ≤ 2 ^ k)
    (hb : card CodeBit + card WitnessIndex + 2 * k + 4 ≤ b) :
    hasSizeBound (1131 * (M * b ^ 3)) fun x => indicator2 (IsLeadOutput (c x) (component2 x) (w x)) := by
  have hP := auxSpace_pairConsistency_bound (N := J) (T := CodeBit) (V := WitnessIndex) (M := M) (k := k) (b := b) (fa := fun x j => c x j (.inl true))
    (isAscending := fun x j => c x j (.inl false)) (tg := fun x j t => c x j (.inr t)) (valueMap3 := w) (fun j => h1 j _)
    (fun j => h1 j _) (fun j t => h1 j _) (fun j t => h3 j t) hN hM hb
  have hDataZ : hasSizeBound (card J * (card WitnessIndex * 128)) fun x => indicator2 (∀ j t, (¬GroupAction2 (c x) j → w x j t = 0) ∧
      (GroupAction2 (c x) j → (pairLabel (c x) j = 0 → w x j t = component2 x j t))) :=
    indicator_forall fun j => indicator_forall fun t => circuit_four_input_pred (h1 j (.inl true)) (h1 j (.inl false)) (h3 j t) (h2 j t)
      fun a r v l => (¬a = 1 → v = 0) ∧ (a = 1 → (r = 0 → v = l))
  have hc := card_mul_le_mul_pow_three (N := J) (M := M) (b := b) (a := card WitnessIndex) hN (by omega)
  exact (indicator_and hP hDataZ).mono (by nlinarith) fun x => rfl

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
  have hB : #B ≤ 2 ^ η := by
    have h' := Finset.card_le_card_of_injOn nm (t := Finset.univ) (by intro a _; simp)
      fun a ha b hb e => hn a ha b hb e
    simpa [Fintype.card_fun, ZMod.card] using h'
  have hA : #A ≤ 1 := by
    by_contra hc
    have : 2 ^ η * 2 ≤ 2 ^ η * #A := Nat.mul_le_mul_left _ (by omega)
    linarith
  exact Finset.card_le_one.1 hA i hi j hj

private def mergeAssignments {Kg : Type} (c : J → Bool ⊕ CodeBit → F) (γ : J → Kg → F) (p : J × ((Bool ⊕ CodeBit) ⊕ Kg)) : F :=
  Sum.elim (c p.1) (γ p.1) p.2

lemma exists_coloring_of_claim (hc : BucketColoringClaim) (J CodeBit Kg : Type) [Fintype J] [Fintype CodeBit] [Fintype Kg] {σ η : ℕ}
    (hIndexJ : card J ≤ 2 ^ σ) (hη : η ≤ σ) : ∃ col : (J → Bool ⊕ CodeBit → F) → (J → Kg → F) → J → BinaryVector η,
      (∀ (ι : Type) (c : (ι → F) → J → Bool ⊕ CodeBit → F) (γ : (ι → F) → J → Kg → F) (o : (ι → F) → J → BinaryVector η),
        (∀ j t, DependsOnOneCoord (c · j t)) → (∀ j t, DependsOnOneCoord (γ · j t)) → (∀ j t, DependsOnOneCoord (o · j t)) →
        hasSizeBound (10 ^ 12 * card J * (card CodeBit + card Kg + σ + 1) ^ 5) fun x => indicator2 (o x = col (c x) (γ x))) ∧
      ∀ c γ, hasOppositePairs c → (∀ i, GroupAction2 c i → col c γ (partner c i) = col c γ i) ∧
        ∀ nm : J → BinaryVector η, EncodesPermutation c γ nm → EncodesPermutation c γ (col c γ) := by
  obtain ⟨C, hF, hC⟩ := hc J CodeBit Kg σ η hIndexJ hη
  refine ⟨fun c γ j t => C (mergeAssignments c γ) (j, t), ?_, ?_⟩
  · intro ι c γ o h1 h2 h3
    unfold hasGraphSizeBound at hF
    refine (hasSizeBound.comp hF (g := fun x => Sum.elim (mergeAssignments (c x) (γ x)) fun p => o x p.1 p.2) ?_).mono le_rfl fun x =>
      congrArg indicator2 (propext ⟨fun h => funext fun j => funext fun t => congrFun h (j, t),
        fun h => funext fun p => congrFun (congrFun h p.1) p.2⟩)
    rintro (⟨j, k | k⟩ | ⟨j, t⟩)
    exacts [h1 j k, h2 j k, h3 j t]
  · intro c γ hWitness
    obtain ⟨hm, hk⟩ := hC (mergeAssignments c γ) hWitness
    refine ⟨fun i a => funext fun t => (hm i (partner c i) (same_key_partner hWitness a) t).symm, fun nm hn i j hIndexI hIndexJ2 hg hr hcol => ?_⟩
    refine eq_of_mul_card_lt_add nm (hk (γ i) (fun t => C (mergeAssignments c γ) (i, t)) (pairLabel c i)) ?_
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hIndexI, rfl, fun t => rfl⟩, fun t => rfl⟩)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hIndexJ2, hr.symm, fun t => congrFun hg.symm t⟩, fun t => congrFun hcol.symm t⟩)
    intro a ha b hb e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact hn a b ha.1 hb.1 (funext fun t => (ha.2.2 t).trans (hb.2.2 t).symm) (ha.2.1.trans hb.2.1.symm) e

def packNameTriple {a η : ℕ} (s : BinaryVector a × F × BinaryVector η) : Fin a ⊕ Unit ⊕ Fin η → F :=
  Sum.elim s.1 (Sum.elim (fun _ => s.2.1) s.2.2)
lemma packNameTriple_injective {a η : ℕ} : Function.Injective (packNameTriple (a := a) (η := η)) := by
  rintro ⟨g, r, m⟩ ⟨g', r', m'⟩ e
  have h1 : g = g' := funext fun t => congrFun e (.inl t)
  have h2 : r = r' := congrFun e (.inr (.inl ()))
  have h3 : m = m' := funext fun t => congrFun e (.inr (.inr t))
  subst h1 h2 h3
  rfl
lemma dependsOnOneCoord_packNameTriple {a η : ℕ} {g : (ι → F) → BinaryVector a} {r : (ι → F) → F} {m : (ι → F) → BinaryVector η} (hg : ∀ t, DependsOnOneCoord (g · t))
    (hr : DependsOnOneCoord r) (hm : ∀ t, DependsOnOneCoord (m · t)) (t) : DependsOnOneCoord fun x => packNameTriple (g x, r x, m x) t := by
  rcases t with t | u | t
  exacts [hg t, hr, hm t]

def selectVectorBit {η : ℕ} (nm w : BinaryVector η) (r : Bool × Fin η) : F := cond r.1 (w r.2) (nm r.2)
lemma dependsOnOneCoord_selectName {η : ℕ} {nm w : (ι → F) → BinaryVector η} (hn : ∀ t, DependsOnOneCoord (nm · t)) (hw : ∀ t, DependsOnOneCoord (w · t)) (r) :
    DependsOnOneCoord fun x => selectVectorBit (nm x) (w x) r := by
  obtain ⟨_ | _, t⟩ := r
  exacts [hn t, hw t]

end
end AuxiliaryTheory.SignedSumProduct.MainStep2
