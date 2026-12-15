/- Reading edition
Defines the routed value selector and partner involution for active nodes with opposite
pairs, proving partner symmetry and label distinctness and characterizing tagged pairings
by equal values across partners.
-/

module
public import P.Auxiliary.P.PermutationCyclesAndTaggedPairings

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

section PairingLemmas
variable {I G N A B T V : Type} {ac : I → Prop}

lemma pairing_iff_of_involution (σ : I → I) (p : I → G) (k : I → N) {fa : G → N → Prop} {isAscending : G → N → F} {tg : G → N → T}
    {valueMap3 : G → N → V} (ha : ∀ g n, fa g n ↔ ∃ i, ac i ∧ p i = g ∧ k i = n)
    (hσ : ∀ i, ac i → ac (σ i) ∧ p (σ i) = p i ∧ isAscending (p i) (k i) ≠ isAscending (p i) (k (σ i)))
    (ht : ∀ i j, ac i → ac j → p i = p j → (tg (p i) (k i) = tg (p i) (k j) ↔ j = i ∨ j = σ i)) :
    (∀ g, TaggedPairing (fa g) (isAscending g) (tg g) (valueMap3 g)) ↔ ∀ i, ac i → valueMap3 (p i) (k i) = valueMap3 (p i) (k (σ i)) := by
  constructor
  · intro H i hi
    obtain ⟨n, fn, hNSpec, hFnSpec, hFnAux, -⟩ := H (p i) (k i) ((ha _ _).2 ⟨i, hi, rfl, rfl⟩)
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 fn
    rcases (ht i j hi hj pj.symm).1 hNSpec with rfl | rfl
    · exact absurd rfl hFnSpec
    · exact hFnAux
  · intro H g n fn
    obtain ⟨i, hi, rfl, rfl⟩ := (ha g n).1 fn
    obtain ⟨hs, hPSigmaEq, hKSigmaSpec⟩ := hσ i hi
    refine ⟨k (σ i), (ha _ _).2 ⟨σ i, hs, hPSigmaEq, rfl⟩, (ht i (σ i) hi hs hPSigmaEq.symm).2 (Or.inr rfl), hKSigmaSpec, H i hi,
      ?_⟩
    intro m hMem e
    obtain ⟨j, hj, pj, rfl⟩ := (ha _ _).1 hMem
    rcases (ht i j hi hj pj.symm).1 e with rfl | rfl <;> simp

lemma two_sided_pairing_iff (p : I → G) (leftLabel : I → A) (rightLabel : I → B) {fa : G → A → F} {fb : G → B → F} {ta : G → A → T}
    {tb : G → B → T} {va : G → A → V} {vb : G → B → V}
    (ha : ∀ g n, fa g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ leftLabel i = n)
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, ac i ∧ p i = g ∧ rightLabel i = n)
    (ht : ∀ i, ac i → tb (p i) (rightLabel i) = ta (p i) (leftLabel i))
    (hi : ∀ i j, ac i → ac j → p i = p j → ta (p i) (leftLabel i) = ta (p j) (leftLabel j) → i = j) :
    (∀ g, TaggedPairing (fun n => Sum.elim (fa g) (fb g) n = 1) (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔ ∀ i, ac i → va (p i) (leftLabel i) = vb (p i) (rightLabel i) := by
  have key : ∀ i j, ac i → ac j → p i = p j → (ta (p i) (leftLabel i) = ta (p i) (leftLabel j) ↔ j = i) :=
    fun i j hi' hj hPEq3 => ⟨fun e => (hi i j hi' hj hPEq3 (by rw [← hPEq3]; exact e)).symm, by rintro rfl; rfl⟩
  have hTableShift : ∀ i j, ac j → p i = p j → tb (p i) (rightLabel j) = ta (p i) (leftLabel j) := fun i j hj hPEq3 => by
    rw [hPEq3]; exact ht j hj
  refine (pairing_iff_of_involution (ac := Sum.elim ac ac) Sum.swap (Sum.elim p p) (Sum.map leftLabel rightLabel)
    (fa := fun g n => Sum.elim (fa g) (fb g) n = 1) (isAscending := fun _ => Sum.elim (fun _ => 0) fun _ => 1)
    (tg := fun g => Sum.elim (ta g) (tb g)) (valueMap3 := fun g => Sum.elim (va g) (vb g)) ?_ ?_ ?_).trans ?_
  · rintro g (n | n) <;> simp [ha, hb]
  · rintro (i | i) hi' <;> simp_all
  · rintro (i | i) (j | j) hi' hj hPEq3 <;> simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
      Sum.swap_inl, Sum.swap_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false, false_or] at hi' hj hPEq3 ⊢
    · exact key i j hi' hj hPEq3
    · rw [hTableShift i j hj hPEq3]; exact key i j hi' hj hPEq3
    · rw [hTableShift i i hi' rfl]; exact key i j hi' hj hPEq3
    · rw [hTableShift i i hi' rfl, hTableShift i j hj hPEq3]; exact key i j hi' hj hPEq3
  · simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, Sum.swap_inl, Sum.swap_inr]
    exact ⟨fun H => H.1, fun H => ⟨H, fun i hi' => (H i hi').symm⟩⟩
end PairingLemmas

section mv
variable {I S V : Type} [Zero V] {ac : I → Prop} {ν : I → S} {v : I → V}

def activeFiberValue (ac : I → Prop) (ν : I → S) (v : I → V) (s : S) : V := if h : ∃ i, ac i ∧ ν i = s then v h.choose else 0

lemma scatter_apply (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {i : I} (h : ac i) : activeFiberValue ac ν v (ν i) = v i := by
  unfold activeFiberValue
  split_ifs with e
  · exact congrArg v (hν _ _ e.choose_spec.1 h e.choose_spec.2)
  · exact absurd ⟨i, h, rfl⟩ e
lemma scatter_eq_zero {s : S} (h : ¬ ∃ i, ac i ∧ ν i = s) : activeFiberValue ac ν v s = 0 := by
  simp [activeFiberValue, h]
lemma eq_scatter_iff (hν : ∀ i j, ac i → ac j → ν i = ν j → i = j) {u : S → V} : u = activeFiberValue ac ν v ↔
    (∀ i, ac i → u (ν i) = v i) ∧ ∀ s, (¬ ∃ i, ac i ∧ ν i = s) → u s = 0 := by
  constructor
  · rintro rfl; exact ⟨fun i hi => scatter_apply hν hi, fun s hs => scatter_eq_zero hs⟩
  · rintro ⟨h1, h2⟩
    funext s
    by_cases hs : ∃ i, ac i ∧ ν i = s
    · obtain ⟨i, hi, rfl⟩ := hs
      rw [h1 i hi, scatter_apply hν hi]
    · rw [h2 s hs, scatter_eq_zero hs]
lemma scatter_flag_eq_one_iff {R : Type} {v : I → R → F} {r : R} (hWitness : ∀ i, v i r = 1) (s : S) :
    activeFiberValue ac ν v s r = 1 ↔ ∃ i, ac i ∧ ν i = s := by
  unfold activeFiberValue; split_ifs with hs <;> simp [hWitness, hs]
end mv

section mapInvariant
variable {J CodeBit Kv L : Type} {c : J → Bool ⊕ CodeBit → F} {i j : J}

abbrev GroupAction2 (c : J → Bool ⊕ CodeBit → F) (i : J) : Prop := c i (.inl true) = 1
abbrev pairLabel (c : J → Bool ⊕ CodeBit → F) (i : J) : F := c i (.inl false)
def partner (c : J → Bool ⊕ CodeBit → F) : J → J := (inv2 c).choose
def routedValue (c : J → Bool ⊕ CodeBit → F) (i : J) : J := if pairLabel c i = 0 then i else partner c i
def lead [Zero L] (c : J → Bool ⊕ CodeBit → F) (component2 : J → L) (i : J) : L := if GroupAction2 c i then component2 (routedValue c i) else 0

private lemma eq_zero_of_ne_zero_of_ne {x y : F} (hx : ¬ x = 0) (h : x ≠ y) : y = 0 := by
  revert x y; decide

lemma partner_is_pairing (h : hasOppositePairs c) : isPairingInvolution c (partner c) := (inv2 c).choose_spec h
lemma partner_partner2 (h : hasOppositePairs c) (i : J) : partner c (partner c i) = i := ((partner_is_pairing h) i).1
lemma same_key_iff (h : hasOppositePairs c) (a : GroupAction2 c i) : sameActiveKey c i j ↔ j = i ∨ j = partner c i := (((partner_is_pairing h) i).2.2 a).2 j
lemma same_key_partner (h : hasOppositePairs c) (a : GroupAction2 c i) : sameActiveKey c i (partner c i) := (same_key_iff h a).2 (Or.inr rfl)
lemma active_partner (h : hasOppositePairs c) (a : GroupAction2 c i) : GroupAction2 c (partner c i) := (same_key_partner h a).2.1
lemma label_ne_partner (h : hasOppositePairs c) (a : GroupAction2 c i) : pairLabel c i ≠ pairLabel c (partner c i) := (((partner_is_pairing h) i).2.2 a).1
lemma leader_cases (i : J) : routedValue c i = i ∨ routedValue c i = partner c i := by
  unfold routedValue; split_ifs <;> simp
lemma active_leader (h : hasOppositePairs c) (a : GroupAction2 c i) : GroupAction2 c (routedValue c i) := by
  rcases leader_cases (c := c) i with e | e <;> rw [e]; exacts [a, active_partner h a]
lemma leader_label_eq_zero (h : hasOppositePairs c) (a : GroupAction2 c i) : pairLabel c (routedValue c i) = 0 := by
  unfold routedValue; split_ifs with h0; exacts [h0, eq_zero_of_ne_zero_of_ne h0 (label_ne_partner h a)]
lemma leader_partner (h : hasOppositePairs c) (a : GroupAction2 c i) : routedValue c (partner c i) = routedValue c i := by
  have r := label_ne_partner h a
  unfold routedValue
  split_ifs with h1 h2 h2
  · exact absurd (h2.trans h1.symm) r
  · rfl
  · exact partner_partner2 h i
  · exact absurd (eq_zero_of_ne_zero_of_ne h2 r) h1
lemma eq_of_leader_eq (h : hasOppositePairs c) (e : routedValue c i = routedValue c j) : j = i ∨ j = partner c i := by
  rcases leader_cases (c := c) i with hCaseI | hCaseI <;> rcases leader_cases (c := c) j with hCaseJ | hCaseJ <;>
    rw [hCaseI, hCaseJ] at e
  · exact Or.inl e.symm
  · exact Or.inr (by rw [e, partner_partner2 h])
  · exact Or.inr e.symm
  · exact Or.inl (by rw [← partner_partner2 h i, e, partner_partner2 h])

lemma pairing_iff_opposite_pairs {V : Type} (w : J → V) : TaggedPairing (GroupAction2 c) (pairLabel c) (fun j k => c j (.inr k)) w ↔
    hasOppositePairs c ∧ ∀ i, GroupAction2 c i → w i = w (partner c i) := by
  by_cases h : hasOppositePairs c
  · rw [taggedPairing_iff_partner_values (isAscending := pairLabel c) (tg := fun j k => c j (.inr k)) (partner c)
      fun i a => ⟨active_partner h a, label_ne_partner h a, fun k hK => ?_⟩]
    · simp [h]
    · rw [← same_key_iff h a, sameActiveKey, funext_iff]
      exact ⟨fun e => ⟨a, hK, e⟩, fun m => m.2.2⟩
  · refine iff_of_false (fun H => h fun i a => ?_) fun H => h H.1
    obtain ⟨j, hActive4, hFunEq, rj, -, u⟩ := H i a
    exact ⟨j, ⟨a, hActive4, congrFun hFunEq⟩, rj, fun k m => u k m.2.1 (funext m.2.2)⟩
lemma pair_consistency_indicator_eq (x : J × ((Bool ⊕ CodeBit) ⊕ Kv) → F) : pairConsistencyIndicator x = indicator2 (hasOppositePairs (fun j k => x (j, .inl k)) ∧
    ∀ i, GroupAction2 (fun j k => x (j, .inl k)) i →
      (fun k => x (i, .inr k)) = fun k => x (partner (fun j k => x (j, .inl k)) i, .inr k)) := by
  rw [pairing_indicator_eq]
  exact bool_indicator_congr (pairing_iff_opposite_pairs (c := fun j k => x (j, .inl k)) _)

lemma leader_pairing_iff {G X IsPlaneNorm V : Type} [Zero L] (h : hasOppositePairs c) (p : J → G) (k : J → IsPlaneNorm) (component2 : J → L) {fb : G → F × IsPlaneNorm → F}
    {ta : G → X → L} {tb : G → F × IsPlaneNorm → L} {va : G → X → V} {vb : G → F × IsPlaneNorm → V}
    (hb : ∀ g n, fb g n = 1 ↔ ∃ i, GroupAction2 c i ∧ p i = g ∧ (pairLabel c i, k i) = n)
    (hp : ∀ i, GroupAction2 c i → p (partner c i) = p i) (ht : ∀ i, GroupAction2 c i → tb (p i) (pairLabel c i, k i) = lead c component2 i)
    (hi : ∀ i j, GroupAction2 c i → GroupAction2 c j → p i = p j → pairLabel c i = pairLabel c j → component2 i = component2 j → i = j) :
    (∀ g, TaggedPairing (fun n => Sum.elim (fun _ => 0) (fb g) n = 1) (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (ta g) (tb g))
      (Sum.elim (va g) (vb g))) ↔
    ∀ i, GroupAction2 c i → vb (p i) (pairLabel c i, k i) = vb (p (partner c i)) (pairLabel c (partner c i), k (partner c i)) := by
  have hRoutePreservesP : ∀ i, GroupAction2 c i → p (routedValue c i) = p i := fun i a => by
    rcases leader_cases (c := c) i with e | e <;> rw [e]
    exact hp i a
  have hTableShift : ∀ i j, GroupAction2 c j → p i = p j → tb (p i) (pairLabel c j, k j) = component2 (routedValue c j) := fun i j hActive4 hPEq3 => by
    rw [hPEq3, ht j hActive4]
    simp [lead, hActive4]
  refine (pairing_iff_of_involution (ac := GroupAction2 c) (partner c) p (fun i => Sum.inr (pairLabel c i, k i))
    (fa := fun g n => Sum.elim (fun _ => 0) (fb g) n = 1) (isAscending := fun _ => Sum.elim (fun _ => 0) Prod.fst)
    (tg := fun g => Sum.elim (ta g) (tb g)) (valueMap3 := fun g => Sum.elim (va g) (vb g)) ?_
    (fun i a => ⟨active_partner h a, hp i a, by simpa using label_ne_partner h a⟩) ?_).trans ?_
  · rintro g (n | n) <;> simp [hb]
  · intro i j a hActive4 hPEq3
    simp only [Sum.elim_inr]
    rw [hTableShift i i a rfl, hTableShift i j hActive4 hPEq3]
    constructor
    · intro e
      refine eq_of_leader_eq h (hi _ _ (active_leader h a) (active_leader h hActive4) ?_ ((leader_label_eq_zero h a).trans (leader_label_eq_zero h hActive4).symm) e)
      rw [hRoutePreservesP i a, hRoutePreservesP j hActive4, hPEq3]
    · rintro (rfl | rfl); exacts [rfl, congrArg component2 (leader_partner h a).symm]
  · simp only [Sum.elim_inr]
    exact forall₂_congr fun i a => by rw [hp i a]
end mapInvariant

end
end AuxiliaryTheory.SignedSumProduct.MainStep2
