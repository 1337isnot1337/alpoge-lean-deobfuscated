/- Reading edition
Defines one-layer port routing of names to rows, proves injectivity and a characterization
by routed values, and assuming a bucket coloring claim derives an exact reduction of
global consistency products.
-/

module
public import P.Auxiliary.T.TaggedPairingIndicatorGadgets
public import P.Auxiliary.P.PairConsistencyAlongEmbeddings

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

variable {CodeBit Kv : Type} {η : ℕ}

abbrev PortIndex (η : ℕ) := BinaryVector η × BinaryVector η
abbrev BoxRow (η : ℕ) := BinaryVector η × F × BinaryVector η
lemma card_port_index : card (PortIndex η) = 2 ^ (2 * η) := by
  simp [two_mul, pow_add]
lemma card_labeled_port : card (BoxRow η) = 2 * 2 ^ (2 * η) := by
  simp [two_mul, pow_add]; ring
def boxCoord (c : PortIndex η → Bool ⊕ CodeBit → F) (m : PortIndex η → BinaryVector η) (i : PortIndex η) : BoxRow η := (i.1, pairLabel c i, m i)
def boxRowCode (c : PortIndex η → Bool ⊕ CodeBit → F) (m : PortIndex η → BinaryVector η) : BoxRow η → Option (Bool × Fin η) → F :=
  activeFiberValue (GroupAction2 c) (boxCoord c m) fun i => optionValOrOne (selectVectorBit i.2 (lead c Prod.fst i))

lemma eq_of_active_box_coord_eq {c : PortIndex η → Bool ⊕ CodeBit → F} {m : PortIndex η → BinaryVector η} (h : EncodesPermutation c Prod.fst m) (i j : PortIndex η) (a : GroupAction2 c i)
    (b : GroupAction2 c j) (e : boxCoord c m i = boxCoord c m j) : i = j := by
  simp only [boxCoord, Prod.mk.injEq] at e
  exact h i j a b e.1 e.2.1 e.2.2

lemma single_layer_pairing_iff {V : Type} [Zero V] {c : PortIndex η → Bool ⊕ CodeBit → F} {m : PortIndex η → BinaryVector η} (h : hasOppositePairs c)
    (hm : ∀ i, GroupAction2 c i → m (partner c i) = m i) (hn : EncodesPermutation c Prod.fst m) (v : PortIndex η → V) (u : BoxRow η → V) :
    ((∀ s, boxRowCode c m s none ≠ 1 → u s = 0) ∧
      (∀ μ : BinaryVector η, TaggedPairing (fun n : BinaryVector η ⊕ F × BinaryVector η =>
          Sum.elim (fun _ => 0) (fun n => boxRowCode c m (n.2, n.1, μ) none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst) (Sum.elim (fun _ => 0) fun n t => boxRowCode c m (n.2, n.1, μ) (some (true, t)))
        (Sum.elim (fun _ => 0) fun n => u (n.2, n.1, μ))) ∧
      ∀ a : BinaryVector η, TaggedPairing (fun n => Sum.elim (fun n => c (a, n) (.inl true)) (fun n => boxRowCode c m (a, n) none) n = 1)
        (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => boxRowCode c m (a, n) (some (false, t)))
        (Sum.elim (fun n => v (a, n)) fun n => u (a, n))) ↔
    u = activeFiberValue (GroupAction2 c) (boxCoord c m) v ∧ ∀ i, GroupAction2 c i → v i = v (partner c i) := by
  have hν : ∀ i j, GroupAction2 c i → GroupAction2 c j → boxCoord c m i = boxCoord c m j → i = j := eq_of_active_box_coord_eq hn
  have hSelIff : ∀ s, boxRowCode c m s none = 1 ↔ ∃ i, GroupAction2 c i ∧ boxCoord c m i = s := fun s =>
    scatter_flag_eq_one_iff (ac := GroupAction2 c) (ν := boxCoord c m) (v := fun i => optionValOrOne (selectVectorBit i.2 (lead c Prod.fst i))) (r := none)
      (fun _ => rfl) s
  have hat : ∀ i, GroupAction2 c i → boxRowCode c m (boxCoord c m i) = optionValOrOne (selectVectorBit i.2 (lead c Prod.fst i)) := fun i a => scatter_apply hν a
  have hB := leader_pairing_iff (c := c) (G := BinaryVector η) (X := BinaryVector η) (IsPlaneNorm := BinaryVector η) (V := V) h m Prod.fst Prod.fst
    (ta := fun _ _ => (0 : BinaryVector η))
    (fb := fun g n => boxRowCode c m (n.2, n.1, g) none) (tb := fun g n t => boxRowCode c m (n.2, n.1, g) (some (true, t)))
    (va := fun _ _ => (0 : V)) (vb := fun g n => u (n.2, n.1, g))
    (fun g n => by
      rw [hSelIff]
      constructor
      · rintro ⟨i, a, e⟩
        simp only [boxCoord, Prod.ext_iff] at e
        exact ⟨i, a, e.2.2, Prod.ext e.2.1 e.1⟩
      · rintro ⟨i, a, rfl, rfl⟩
        exact ⟨i, a, rfl⟩)
    hm (fun i a => by funext t; show boxRowCode c m (boxCoord c m i) _ = _; rw [hat i a]; rfl)
    (fun i j a b h1 h2 h3 => hn i j a b h3 h2 h1)
  have hA := two_sided_pairing_iff (ac := GroupAction2 c) (G := BinaryVector η) (A := BinaryVector η) (B := F × BinaryVector η) (T := BinaryVector η) (V := V)
    Prod.fst Prod.snd (fun i => (pairLabel c i, m i))
    (fa := fun g n => c (g, n) (.inl true)) (fb := fun g n => boxRowCode c m (g, n) none) (ta := fun _ => id)
    (tb := fun g n t => boxRowCode c m (g, n) (some (false, t))) (va := fun g n => v (g, n)) (vb := fun g n => u (g, n))
    (fun g n => ⟨fun a => ⟨(g, n), a, rfl, rfl⟩, by rintro ⟨i, a, rfl, rfl⟩; exact a⟩)
    (fun g n => by
      rw [hSelIff]
      constructor
      · rintro ⟨i, a, e⟩
        simp only [boxCoord, Prod.ext_iff] at e
        exact ⟨i, a, e.1, Prod.ext e.2.1 e.2.2⟩
      · rintro ⟨i, a, rfl, rfl⟩
        exact ⟨i, a, rfl⟩)
    (fun i a => by funext t; show boxRowCode c m (boxCoord c m i) _ = _; rw [hat i a]; rfl)
    (fun i j _ _ h1 h2 => Prod.ext h1 h2)
  rw [eq_scatter_iff hν]
  constructor
  · rintro ⟨h0, hc, hg⟩
    have hC := hA.1 hg
    have hM := hB.1 hc
    refine ⟨⟨fun i a => (hC i a).symm, fun s hs => h0 s fun e => hs ((hSelIff s).1 e)⟩, fun i a => ?_⟩
    calc v i = u (boxCoord c m i) := hC i a
      _ = u (boxCoord c m (partner c i)) := hM i a
      _ = v (partner c i) := (hC _ (active_partner h a)).symm
  · rintro ⟨⟨hu, h0⟩, hmt⟩
    refine ⟨fun s hs => h0 s fun e => hs ((hSelIff s).2 e), hB.2 fun i a => ?_, hA.2 fun i a => (hu i a).symm⟩
    calc u (boxCoord c m i) = v i := hu i a
      _ = v (partner c i) := hmt i a
      _ = u (boxCoord c m (partner c i)) := (hu _ (active_partner h a)).symm

variable [Fintype CodeBit] [Fintype Kv]

lemma exists_single_layer_names (hc : BucketColoringClaim) (CodeBit : Type) [Fintype CodeBit] (η : ℕ) : ∃ col : (PortIndex η → Bool ⊕ CodeBit → F) → PortIndex η → BinaryVector η,
    (∀ c, hasOppositePairs c → (∀ i, GroupAction2 c i → col c (partner c i) = col c i) ∧ EncodesPermutation c Prod.fst (col c)) ∧
    ∀ (ι : Type) (c : (ι → F) → PortIndex η → Bool ⊕ CodeBit → F) (o : (ι → F) → BoxRow η → Option (Bool × Fin η) → F),
      (∀ j t, DependsOnOneCoord (c · j t)) → (∀ s t, DependsOnOneCoord (o · s t)) →
      hasSizeBound (3 * 10 ^ 14 * 2 ^ (2 * η) * (card CodeBit + η + 1) ^ 5) fun x => indicator2 (o x = boxRowCode (c x) (col (c x)) ∧ hasOppositePairs (c x)) := by
  obtain ⟨col, hColProper, hColSpec⟩ := exists_coloring_of_claim hc (PortIndex η) CodeBit (Fin η) (σ := 2 * η) (η := η) card_port_index.le (by omega)
  refine ⟨fun c => col c Prod.fst, fun c hWitness => ?_, fun ι c o hc ho => ?_⟩
  · exact ⟨(hColSpec c _ hWitness).1, (hColSpec c _ hWitness).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2⟩
  have : Nonempty ι := by obtain ⟨i, -⟩ := hc (0, 0) (.inl true); exact ⟨i⟩
  have hWitness : ∀ i, DependsOnOneCoord fun y : ι ⊕ Bool × PortIndex η × Fin η → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  have hk : ∀ a : F, DependsOnOneCoord fun _ : ι ⊕ Bool × PortIndex η × Fin η → F => a :=
    fun a => ⟨.inl (Classical.arbitrary ι), fun _ => a, fun _ => rfl⟩
  have hl : ∀ {f : (ι → F) → F}, DependsOnOneCoord f → DependsOnOneCoord fun y : ι ⊕ Bool × PortIndex η × Fin η → F => f fun i => y (.inl i) := by
    rintro f ⟨i, φ, h⟩; exact ⟨.inl i, φ, fun y => h _⟩
  have hM : 3 * 2 ^ (2 * η) ≤ 2 ^ (2 * η + 2) := by rw [pow_add]; omega
  have h1 := hColProper (ι ⊕ Bool × PortIndex η × Fin η) (fun y => c fun i => y (.inl i)) (fun _ j => j.1)
    (fun y j t => y (.inr (false, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => hWitness _)
  have h2 := auxSpace_isLeadOutput_bound (ι := ι ⊕ Bool × PortIndex η × Fin η) (c := fun y => c fun i => y (.inl i)) (component2 := fun _ j t => j.1 t)
    (w := fun y j t => y (.inr (true, j, t)))
    (fun j t => hl (hc j t)) (fun _ _ => hk _) (fun _ _ => hWitness _) (M := 3 * 2 ^ (2 * η)) (k := 2 * η + 2)
    (b := 9 * (card CodeBit + η + 1)) (by rw [card_port_index]; omega) hM (by simp; omega)
  have h3 := auxSpace_isScatteredOutput_bound (ι := ι ⊕ Bool × PortIndex η × Fin η) (act := fun y i => c (fun i => y (.inl i)) i (.inl true))
    (ν := fun y i => (i.1, c (fun i => y (.inl i)) i (.inl false), fun t => y (.inr (false, i, t))))
    (val := fun y i r => selectVectorBit i.2 (fun t => y (.inr (true, i, t))) r) packNameTriple (out := fun y => o fun i => y (.inl i))
    (fun i => hl (hc i _))
    (fun i t => dependsOnOneCoord_packNameTriple (g := fun _ => i.1) (m := fun y t => y (.inr (false, i, t))) (fun _ => hk _) (hl (hc i _))
      (fun _ => hWitness _) t)
    (fun i r => dependsOnOneCoord_selectName (fun _ => hk _) (fun _ => hWitness _) r) (fun s t => hl (ho s t)) (M := 3 * 2 ^ (2 * η))
    (k := 2 * η + 2) (b := 9 * (card CodeBit + η + 1)) (by rw [card_port_index, card_labeled_port]; omega) hM (by simp; omega)
  have := elim_unique_witness (indicator_and (indicator_and h1 h2) h3)
    (fun x q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2))
    (q := fun x => o x = boxRowCode (c x) (col (c x) Prod.fst) ∧ hasOppositePairs (c x)) fun x b => by
      constructor
      · rintro ⟨⟨e1, e2⟩, hExpEqPow2⟩
        obtain ⟨hw, hWitness⟩ := isLeadOutput_iff.1 e2
        obtain rfl : b = fun q => cond q.1 (lead (c x) Prod.fst q.2.1 q.2.2) (col (c x) Prod.fst q.2.1 q.2.2) := by
          funext q
          obtain ⟨_ | _, j, t⟩ := q
          · exact congrFun (congrFun e1 j) t
          · exact congrFun (congrFun hw j) t
        have hn := (hColSpec (c x) _ hWitness).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨rfl, (isScatteredOutput_iff packNameTriple_injective fun i j a b e => eq_of_active_box_coord_eq hn i j a b e).1 hExpEqPow2, hWitness⟩
      · rintro ⟨rfl, e, hWitness⟩
        have hn := (hColSpec (c x) _ hWitness).2 Prod.snd fun i j _ _ h1 _ h2 => Prod.ext h1 h2
        exact ⟨⟨rfl, isLeadOutput_iff.2 ⟨rfl, hWitness⟩⟩, (isScatteredOutput_iff packNameTriple_injective fun i j a b e => eq_of_active_box_coord_eq hn i j a b e).2 e⟩
  refine of_size_le this ?_
  rw [Fintype.card_prod, Fintype.card_prod, card_port_index, Fintype.card_bool, Fintype.card_fin]
  generalize 2 ^ (2 * η) = N
  generalize card CodeBit = a
  have e1 : (a + η + 2 * η + 1) ^ 5 ≤ 243 * (a + η + 1) ^ 5 := by
    calc _ ≤ (3 * (a + η + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) _
      _ = _ := by ring
  have e2 : (a + η + 1) ^ 3 ≤ (a + η + 1) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hExpEqPow2 : η ≤ (a + η + 1) ^ 5 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  nlinarith [Nat.mul_le_mul_left N e1, Nat.mul_le_mul_left N e2, Nat.mul_le_mul_left N hExpEqPow2]

abbrev GadgetVars (η : ℕ) (Kv : Type) := BoxRow η × (Option (Bool × Fin η) ⊕ Kv)

def localPairingInput (x : PortIndex η × ((Bool ⊕ CodeBit) ⊕ Kv) ⊕ GadgetVars η Kv → F) (p : Bool × BinaryVector η) :
    (BinaryVector η ⊕ F × BinaryVector η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
  cond p.1
    (packPairData (Sum.elim (fun _ => 0) fun n => x (.inr ((n.2, n.1, p.2), .inl none))) (Sum.elim (fun _ => 0) Prod.fst)
      (Sum.elim (fun _ => 0) fun n t => x (.inr ((n.2, n.1, p.2), .inl (some (true, t)))))
      (Sum.elim (fun _ => 0) fun n k => x (.inr ((n.2, n.1, p.2), .inr k))))
    (packPairData (Sum.elim (fun n => x (.inl ((p.2, n), .inl (.inl true)))) fun n => x (.inr ((p.2, n), .inl none)))
      (Sum.elim (fun _ => 0) fun _ => 1) (Sum.elim id fun n t => x (.inr ((p.2, n), .inl (some (false, t)))))
      (Sum.elim (fun n k => x (.inl ((p.2, n), .inr k))) fun n k => x (.inr ((p.2, n), .inr k))))

lemma layer_restriction_one_coord (p n) : DependsOnOneCoord fun x : PortIndex η × ((Bool ⊕ CodeBit) ⊕ Kv) ⊕ GadgetVars η Kv → F => localPairingInput x p n := by
  have hWitness : ∀ i, DependsOnOneCoord fun x : PortIndex η × ((Bool ⊕ CodeBit) ⊕ Kv) ⊕ GadgetVars η Kv → F => x i := fun i => ⟨i, id, fun _ => rfl⟩
  have hc : ∀ a : F, DependsOnOneCoord fun _ : PortIndex η × ((Bool ⊕ CodeBit) ⊕ Kv) ⊕ GadgetVars η Kv → F => a :=
    fun a => ⟨.inl ((0, 0), .inl (.inl true)), fun _ => a, fun _ => rfl⟩
  obtain ⟨_ | _, μ⟩ := p <;> refine dependsOnOneCoord_packPairData ?_ ?_ ?_ ?_ n <;> rintro (_ | _) <;> (try intro) <;>
    first | exact hc _ | exact hWitness _

lemma exists_pair_consistency_factorization (hc : BucketColoringClaim) (CodeBit Kv : Type) [Fintype CodeBit] [Fintype Kv] (η : ℕ) :
    ∃ L : (PortIndex η × ((Bool ⊕ CodeBit) ⊕ Kv) ⊕ GadgetVars η Kv → F) → LaurentPoly,
      hasSizeBound (3 * 10 ^ 14 * 2 ^ (2 * η) * (card CodeBit + η + 1) ^ 5 + 2 * 2 ^ (2 * η) * card Kv) L ∧ (∀ x, IsSign (L x)) ∧
      ∀ x, pairConsistencyIndicator x = ∑ a, L (Sum.elim x a) * ∏ p, pairConsistencyIndicator (localPairingInput (Sum.elim x a) p) := by
  obtain ⟨col, hColSpec, hColProper⟩ := exists_single_layer_names hc CodeBit η
  have hWitness : ∀ i, DependsOnOneCoord fun y : PortIndex η × ((Bool ⊕ CodeBit) ⊕ Kv) ⊕ GadgetVars η Kv → F => y i := fun i => ⟨i, id, fun _ => rfl⟩
  refine ⟨fun y => indicator2 ((fun s o => y (.inr (s, .inl o))) = boxRowCode (fun j k => y (.inl (j, .inl k)))
      (col fun j k => y (.inl (j, .inl k))) ∧ hasOppositePairs fun j k => y (.inl (j, .inl k))) *
    indicator2 (∀ q : BoxRow η × Kv, y (.inr (q.1, .inl none)) ≠ 1 → y (.inr (q.1, .inr q.2)) = 0), ?_,
    fun _ => (IsSign.indicator2 _).mul (IsSign.indicator2 _), fun x => ?_⟩
  ·
    refine hasSizeBound.mono (hasSizeBound.mul (hColProper _ (fun y j k => y (.inl (j, .inl k))) (fun y s o => y (.inr (s, .inl o)))
      (fun _ _ => hWitness _) (fun _ _ => hWitness _)) (indicator_forall fun q : BoxRow η × Kv => atom_relation (hWitness (.inr (q.1, .inl none)))
        (hWitness (.inr (q.1, .inr q.2))) (hWitness (.inr (q.1, .inl none))) fun a b _ => a ≠ 1 → b = 0)) ?_ fun _ => rfl
    rw [Fintype.card_prod, card_labeled_port]
    ring_nf
    rfl
  set c : PortIndex η → Bool ⊕ CodeBit → F := fun j k => x (j, .inl k)
  set v : PortIndex η → Kv → F := fun i k => x (i, .inr k)
  rw [pair_consistency_indicator_eq]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, localPairingInput, Bool.cond_true, Bool.cond_false, pairConsistency_packPairData, prod_boolIndicator,
    indicator_mul, Sum.elim_inl, Sum.elim_inr]
  refine (Carry2.sum_indicator_eq_mul (fun q => Sum.elim (boxRowCode c (col c) q.1) (activeFiberValue (GroupAction2 c) (boxCoord c (col c)) v q.1) q.2)
    fun a => ?_).symm
  constructor
  · rintro ⟨⟨⟨hca, hTagEq2⟩, h0⟩, hP⟩
    have hColEq : ∀ s o, a (s, .inl o) = boxRowCode c (col c) s o := fun s o => congrFun (congrFun hca s) o
    obtain ⟨hm, hn⟩ := hColSpec c hTagEq2
    simp only [hColEq] at hP h0
    obtain ⟨hu, hmt⟩ := (single_layer_pairing_iff hTagEq2 hm hn v fun s k => a (s, .inr k)).1
      ⟨fun s hs => funext fun k => h0 (s, k) hs, hP.1, hP.2⟩
    refine ⟨funext fun q => ?_, hTagEq2, hmt⟩
    obtain ⟨s, o | k⟩ := q
    · exact hColEq s o
    · exact congrFun (congrFun hu s) k
  · rintro ⟨rfl, hTagEq2, hmt⟩
    obtain ⟨hm, hn⟩ := hColSpec c hTagEq2
    obtain ⟨h0, hP⟩ := (single_layer_pairing_iff hTagEq2 hm hn v (activeFiberValue (GroupAction2 c) (boxCoord c (col c)) v)).2 ⟨rfl, hmt⟩
    exact ⟨⟨⟨rfl, hTagEq2⟩, fun q hq => congrFun (h0 q.1 hq) q.2⟩, hP⟩

theorem pair_consistency_complexity (hc : BucketColoringClaim) (T η : ℕ) (Q J CodeBit Kv : Type) [Fintype Q] [Fintype J] [Fintype CodeBit] [Fintype Kv]
    (hIndexJ : card J ≤ 2 ^ (2 * η)) :
    ExactReduction (10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card CodeBit + η + 1) ^ 5)) 0
      (20 * card Q * 2 ^ (2 * η) * (card Kv + card CodeBit + η + 1)) (flaggedConsistencyProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := Kv))
      (flaggedConsistencyProduct (Q := Q × Bool × BinaryVector η) (J := Fin 3 × BinaryVector η) (CodeBit := Fin η) (Kv := Kv)) := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  ·
    let r : (Q × J × ((Bool ⊕ CodeBit) ⊕ Kv) → F) → (Q × Bool × BinaryVector η) × (Fin 3 × BinaryVector η) × ((Bool ⊕ Fin η) ⊕ Kv) → F :=
      fun _ k => isEmptyElim k.1.1
    have e : flaggedConsistencyProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := Kv) = fun x =>
        flaggedConsistencyProduct (T := T) (Q := Q × Bool × BinaryVector η) (J := Fin 3 × BinaryVector η) (CodeBit := Fin η) (Kv := Kv) fun h => r (x h) := by
      funext x; simp [flaggedConsistencyProduct]
    rw [e]
    exact (ExactReduction.comp r fun k => isEmptyElim k.1.1).mono (Nat.zero_le _) le_rfl (Nat.zero_le _)
  obtain ⟨L, hL, hsg, hLSpec⟩ := exists_pair_consistency_factorization hc CodeBit Kv η
  have h1 := blockProduct_reduction_mono_card (T := T) (Q := Q) (Kv := Kv) (J := J) (J' := PortIndex η) (CodeBit := CodeBit) (AuxCodeBit := CodeBit) (hIndexJ.trans card_port_index.ge)
    le_rfl
  have h2 := reduction_of_sum_prod_decomp (T := T) (Q := Q) (f := pairConsistencyIndicator (J := PortIndex η) (CodeBit := CodeBit) (Kv := Kv)) (g := pairConsistencyIndicator) (r := localPairingInput) hL hsg
    (fun p n => layer_restriction_one_coord p n) hLSpec
  have h3 := blockProduct_reduction_mono_card (T := T) (Q := Q × Bool × BinaryVector η) (Kv := Kv) (J := BinaryVector η ⊕ F × BinaryVector η) (J' := Fin 3 × BinaryVector η)
    (CodeBit := Fin η) (AuxCodeBit := Fin η) (by simp; omega) le_rfl
  refine ((h1.trans h2).trans h3).mono ?_ le_rfl ?_
  all_goals
    have hCardGadgetVars : card (GadgetVars η Kv) = 2 * 2 ^ (2 * η) * (2 * η + 1 + card Kv) := by
      rw [Fintype.card_prod, card_labeled_port]; simp
    have hP : 1 ≤ card Q * 2 ^ (2 * η) := Nat.one_le_iff_ne_zero.2 (by positivity)
    rw [hCardGadgetVars] at *
    generalize 2 ^ (2 * η) = N at *
    generalize card Q = q at *
  · have hK : 1 ≤ (card CodeBit + η + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
    nlinarith [Nat.mul_le_mul hP hK]
  · nlinarith

end
end AuxiliaryTheory.SignedSumProduct.MainStep2
