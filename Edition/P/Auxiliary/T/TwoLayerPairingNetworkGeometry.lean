/- Reading edition
Defines a geometric splitting of coordinates and two-layer routing of names through
shifted midpoints, proving injectivity of targets and characterizing tagged pairing
constraints by routed values.
-/

module
public import P.Auxiliary.T.TaggedPairingIndicatorGadgets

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

structure GeometricPoint2 (T η : ℕ) where
  H : Fin T → Bool
  φ : Fin T → Fin η
  inj : ∀ t t', H t = H t' → φ t = φ t' → t = t'

lemma nonempty_half_split {T η : ℕ} (h : T / 2 + 1 ≤ η) : Nonempty (GeometricPoint2 T η) :=
  ⟨{ H := fun t => decide (T / 2 ≤ t.1)
     φ := fun t => ⟨if T / 2 ≤ t.1 then t.1 - T / 2 else t.1, by have := t.2; split_ifs <;> omega⟩
     inj := fun t t' h1 h2 => by
       have := t.2; have := t'.2
       ext
       (by_cases a : T / 2 ≤ t.1 <;> by_cases b : T / 2 ≤ t'.1 <;> simp_all [Fin.ext_iff]); omega }⟩

abbrev NodeSpace (T η : ℕ) := BinaryVector T × BinaryVector η
abbrev PureShimura2 (T η : ℕ) := BinaryVector T × F × BinaryVector η
def centeredMatrixOfCode {η : ℕ} (n : F × BinaryVector η) (o : Option (Fin η)) : F := o.elim n.1 n.2
lemma centered_matrix_of_code_injective {η : ℕ} : Function.Injective (centeredMatrixOfCode (η := η)) := fun _ _ h =>
  Prod.ext (congrFun h none) (funext fun t => congrFun h (some t))
lemma add_add_self {T : ℕ} (a b : BinaryVector T) : a + b + b = a :=
  funext fun t => CharTwo.add_cancel_right (a t) (b t)

namespace GeometricPoint2
variable {T η : ℕ} {CodeBit : Type} (G : GeometricPoint2 T η)

def embedSide (s : Bool) (d : BinaryVector η) : BinaryVector T := fun t => if G.H t = s then d (G.φ t) else 0
def extractSide (s : Bool) (g : BinaryVector T) : BinaryVector η := activeFiberValue (G.H · = s) G.φ g
def shiftedName (s : Bool) (m : NodeSpace T η → BinaryVector η) (i : NodeSpace T η) : BinaryVector η := m i + G.extractSide s i.1
def mid (m : NodeSpace T η → BinaryVector η) (i : NodeSpace T η) : BinaryVector T := i.1 + G.embedSide false (G.shiftedName false m i)
def stagePosition (m : Bool → NodeSpace T η → BinaryVector η) (s : Bool) (i : NodeSpace T η) : BinaryVector T := cond s (G.mid (m false) i) i.1
def targetNode (m : Bool → NodeSpace T η → BinaryVector η) (s : Bool) (i : NodeSpace T η) : BinaryVector T := G.stagePosition m s i + G.embedSide s (G.shiftedName s (m s) i)
def boxCoord (c : NodeSpace T η → Bool ⊕ CodeBit → F) (m : Bool → NodeSpace T η → BinaryVector η) (s : Bool) (i : NodeSpace T η) : PureShimura2 T η :=
  (G.stagePosition m s i, pairLabel c i, G.shiftedName s (m s) i)
def boxRowCode2 (c : NodeSpace T η → Bool ⊕ CodeBit → F) (m : Bool → NodeSpace T η → BinaryVector η) (s : Bool) : PureShimura2 T η → Option (Bool × Fin η) → F :=
  activeFiberValue (GroupAction2 c) (G.boxCoord c m s) fun i =>
    optionValOrOne (selectVectorBit (cond s (G.shiftedName false (m false) i) i.2) (lead c (G.shiftedName true (m true)) i))
def evalShifted {V : Type} (s : Bool) (u : PureShimura2 T η → V) (g : BinaryVector T) (n : F × BinaryVector η) : V := u (g + G.embedSide s n.2, n)

variable {G} {c : NodeSpace T η → Bool ⊕ CodeBit → F} {m : Bool → NodeSpace T η → BinaryVector η}

lemma coordinate_submodule_apply {s : Bool} {t : Fin T} (h : G.H t = s) (g : BinaryVector T) : G.extractSide s g (G.φ t) = g t :=
  scatter_apply (fun _ _ hi hj e => G.inj _ _ (hi.trans hj.symm) e) h
lemma coordinate_submodule_congr {s : Bool} {g g' : BinaryVector T} (h : ∀ t, G.H t = s → g t = g' t) : G.extractSide s g = G.extractSide s g' := by
  funext d; unfold extractSide activeFiberValue; split_ifs with hx
  · exact h _ hx.choose_spec.1
  · rfl
lemma mid_apply (m : NodeSpace T η → BinaryVector η) (i : NodeSpace T η) (t : Fin T) :
    G.mid m i t = if G.H t = false then m i (G.φ t) else i.1 t := by
  simp only [mid, embedSide, shiftedName, Pi.add_apply]
  split_ifs with h
  · rw [coordinate_submodule_apply h]; generalize i.1 t = x; generalize m i (G.φ t) = y; revert x y; decide
  · exact add_zero _
lemma target_node_true_apply (i : NodeSpace T η) (t : Fin T) : G.targetNode m true i t = m (G.H t) i (G.φ t) := by
  change G.mid (m false) i t + G.embedSide true (G.shiftedName true (m true) i) t = _
  rw [mid_apply]
  cases hH : G.H t
  · simp [embedSide, hH]
  · simp only [embedSide, hH, shiftedName, Pi.add_apply, coordinate_submodule_apply hH, Bool.true_eq_false, ite_false, ite_true]
    generalize i.1 t = x; generalize m true i (G.φ t) = y; revert x y; decide
lemma eval_shifted_target {V : Type} (s : Bool) (u : PureShimura2 T η → V) (i : NodeSpace T η) :
    G.evalShifted s u (G.targetNode m s i) (pairLabel c i, G.shiftedName s (m s) i) = u (G.boxCoord c m s i) := by
  simp only [evalShifted, targetNode, boxCoord, add_add_self]
lemma layer_coord_eq_iff (s : Bool) (i : NodeSpace T η) (g : BinaryVector T) (n : F × BinaryVector η) : G.boxCoord c m s i = (g + G.embedSide s n.2, n) ↔
    G.targetNode m s i = g ∧ (pairLabel c i, G.shiftedName s (m s) i) = n := by
  constructor
  · intro h
    have h2 : (pairLabel c i, G.shiftedName s (m s) i) = n := congrArg Prod.snd h
    have h1 : G.stagePosition m s i = g + G.embedSide s n.2 := congrArg Prod.fst h
    refine ⟨?_, h2⟩
    subst h2
    simp only [targetNode, h1, add_add_self]
  · rintro ⟨rfl, rfl⟩
    simp only [boxCoord, targetNode, add_add_self]

lemma mid_names_distinct {m : NodeSpace T η → BinaryVector η} (h : EncodesPermutation c Prod.fst m) : EncodesPermutation c (G.mid m) (G.shiftedName false m) := by
  intro i j a b e1 e2 hExpEqPow2
  have h1 : i.1 = j.1 := by
    unfold mid at e1; rw [hExpEqPow2] at e1; exact add_right_cancel e1
  refine h i j a b h1 e2 ?_
  unfold shiftedName at hExpEqPow2; rw [h1] at hExpEqPow2; exact add_right_cancel hExpEqPow2

structure withinBounds (G : GeometricPoint2 T η) (c : NodeSpace T η → Bool ⊕ CodeBit → F) (m : Bool → NodeSpace T η → BinaryVector η) : Prop where
  mapInvariant : ∀ s i, GroupAction2 c i → m s (partner c i) = m s i
  names : ∀ s, EncodesPermutation c (G.stagePosition m s) (m s)

lemma withinBounds.eq_of_active_box_coord_eq2 (h : G.withinBounds c m) (s : Bool) (i j : NodeSpace T η) (a : GroupAction2 c i) (b : GroupAction2 c j)
    (e : G.boxCoord c m s i = G.boxCoord c m s j) : i = j := by
  simp only [boxCoord, Prod.mk.injEq] at e
  obtain ⟨e1, e2, hExpEqPow2⟩ := e
  have hp : G.extractSide s i.1 = G.extractSide s j.1 := coordinate_submodule_congr fun t ht => by
    cases s
    · exact congrFun e1 t
    · have := congrFun e1 t
      simpa [stagePosition, mid_apply, ht] using this
  refine h.names s i j a b e1 e2 ?_
  unfold shiftedName at hExpEqPow2; rw [hp] at hExpEqPow2; exact add_right_cancel hExpEqPow2

lemma two_layer_pairing_iff {V : Type} [Zero V] (h : hasOppositePairs c) (ok : G.withinBounds c m) (v : NodeSpace T η → V) (u : Bool → PureShimura2 T η → V) :
    ((∀ s p, G.boxRowCode2 c m s p none ≠ 1 → u s p = 0) ∧
      (∀ g, TaggedPairing (fun n => Sum.elim (fun n : F × BinaryVector η => if n.1 = 0 then c (g, n.2) (.inl true) else 0)
          (fun n => G.boxRowCode2 c m false (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim centeredMatrixOfCode fun n => centeredMatrixOfCode (0, fun t => G.boxRowCode2 c m false (g, n) (some (false, t))))
        (Sum.elim (fun n => v (g, n.2)) fun n => u false (g, n))) ∧
      (∀ g, TaggedPairing (fun n => Sum.elim (fun n => G.evalShifted false (G.boxRowCode2 c m false) g n none)
          (fun n => G.boxRowCode2 c m true (g, n) none) n = 1) (Sum.elim (fun _ => 0) fun _ => 1)
        (Sum.elim centeredMatrixOfCode fun n => centeredMatrixOfCode (n.1, fun t => G.boxRowCode2 c m true (g, n) (some (false, t))))
        (Sum.elim (G.evalShifted false (u false) g) fun n => u true (g, n))) ∧
      ∀ g, TaggedPairing (fun n : (F × BinaryVector η) ⊕ F × BinaryVector η =>
          Sum.elim (fun _ => 0) (fun n => G.evalShifted true (G.boxRowCode2 c m true) g n none) n = 1)
        (Sum.elim (fun _ => 0) Prod.fst)
        (Sum.elim centeredMatrixOfCode fun n => centeredMatrixOfCode (0, fun t => G.evalShifted true (G.boxRowCode2 c m true) g n (some (true, t))))
        (Sum.elim (fun _ => 0) (G.evalShifted true (u true) g))) ↔
    (∀ s, u s = activeFiberValue (GroupAction2 c) (G.boxCoord c m s) v) ∧ ∀ i, GroupAction2 c i → v i = v (partner c i) := by
  have fl : ∀ s p, G.boxRowCode2 c m s p none = 1 ↔ ∃ i, GroupAction2 c i ∧ G.boxCoord c m s i = p := fun s p => by
    unfold GeometricPoint2.boxRowCode2; exact scatter_flag_eq_one_iff (v := fun i => optionValOrOne (selectVectorBit (cond s (G.shiftedName false (m false) i) i.2)
      (lead c (G.shiftedName true (m true)) i))) (fun i => rfl) p
  have hBoxCoordEval : ∀ s i, GroupAction2 c i → G.boxRowCode2 c m s (G.boxCoord c m s i) =
      optionValOrOne (selectVectorBit (cond s (G.shiftedName false (m false) i) i.2) (lead c (G.shiftedName true (m true)) i)) := fun s i a => by
    unfold GeometricPoint2.boxRowCode2; exact scatter_apply (fun i j a b e => ok.eq_of_active_box_coord_eq2 s i j a b e) a
  have fr : ∀ s g n, G.evalShifted s (G.boxRowCode2 c m s) g n none = 1 ↔
      ∃ i, GroupAction2 c i ∧ G.targetNode m s i = g ∧ (pairLabel c i, G.shiftedName s (m s) i) = n := fun s g n => by
    show G.boxRowCode2 c m s (g + G.embedSide s n.2, n) none = 1 ↔ _
    rw [fl]; simp only [layer_coord_eq_iff]
  have fs : ∀ s g n, G.boxRowCode2 c m s (g, n) none = 1 ↔
      ∃ i, GroupAction2 c i ∧ G.stagePosition m s i = g ∧ (pairLabel c i, G.shiftedName s (m s) i) = n := fun s g n => by
    rw [fl]; simp only [boxCoord, Prod.mk.injEq]
  have det : ∀ s i j, GroupAction2 c i → GroupAction2 c j → G.targetNode m s i = G.targetNode m s j → pairLabel c i = pairLabel c j →
      G.shiftedName s (m s) i = G.shiftedName s (m s) j → i = j := fun s i j a b e1 e2 hExpEqPow2 => ok.eq_of_active_box_coord_eq2 s i j a b <| by
    have hj : G.boxCoord c m s j = (G.targetNode m s j + G.embedSide s (G.shiftedName s (m s) j), (pairLabel c j, G.shiftedName s (m s) j)) :=
      (layer_coord_eq_iff s j _ _).2 ⟨rfl, rfl⟩
    rw [hj]; exact (layer_coord_eq_iff s i _ (pairLabel c j, G.shiftedName s (m s) j)).2 ⟨e1, by rw [e2, hExpEqPow2]⟩
  have mvs : ∀ s, u s = activeFiberValue (GroupAction2 c) (G.boxCoord c m s) v ↔ (∀ i, GroupAction2 c i → u s (G.boxCoord c m s i) = v i) ∧
      ∀ p, (¬ ∃ i, GroupAction2 c i ∧ G.boxCoord c m s i = p) → u s p = 0 := fun s =>
    eq_scatter_iff (fun i j a b e => ok.eq_of_active_box_coord_eq2 s i j a b e)
  have hFalseCoordEq : ∀ i, G.evalShifted false (u false) (G.targetNode m false i) (pairLabel c i, G.shiftedName false (m false) i) =
      u false (G.boxCoord c m false i) := fun i => eval_shifted_target false (u false) i
  have r1 : ∀ i, G.evalShifted true (u true) (G.targetNode m true i) (pairLabel c i, G.shiftedName true (m true) i) =
      u true (G.boxCoord c m true i) := fun i => eval_shifted_target true (u true) i
  have hB := two_sided_pairing_iff (ac := GroupAction2 c) Prod.fst (fun i : NodeSpace T η => ((0 : F), i.2))
    (fun i => (pairLabel c i, G.shiftedName false (m false) i))
    (fa := fun g n => if n.1 = 0 then c (g, n.2) (.inl true) else 0) (fb := fun g n => G.boxRowCode2 c m false (g, n) none)
    (ta := fun _ => centeredMatrixOfCode) (tb := fun g n => centeredMatrixOfCode (0, fun t => G.boxRowCode2 c m false (g, n) (some (false, t))))
    (va := fun g n => v (g, n.2)) (vb := fun g n => u false (g, n))
    (fun g n => by
      obtain ⟨r, k⟩ := n
      simp only [Prod.mk.injEq]
      split_ifs with hr
      · subst hr; exact ⟨fun e => ⟨(g, k), e, rfl, rfl, rfl⟩, by rintro ⟨i, a, rfl, -, rfl⟩; exact a⟩
      · exact ⟨fun e => absurd e (by decide), by rintro ⟨i, a, -, h0, -⟩; exact absurd h0.symm hr⟩)
    (fun g n => fs false g n)
    (fun i a => by
      show centeredMatrixOfCode (0, fun t => G.boxRowCode2 c m false (G.boxCoord c m false i) (some (false, t))) = centeredMatrixOfCode (0, i.2)
      rw [hBoxCoordEval false i a]; rfl)
    (fun i j _ _ e1 e2 => Prod.ext e1 (Prod.ext_iff.1 (centered_matrix_of_code_injective e2)).2)
  have hC := two_sided_pairing_iff (ac := GroupAction2 c) (fun i => G.targetNode m false i) (fun i => (pairLabel c i, G.shiftedName false (m false) i))
    (fun i => (pairLabel c i, G.shiftedName true (m true) i))
    (fa := fun g n => G.evalShifted false (G.boxRowCode2 c m false) g n none) (fb := fun g n => G.boxRowCode2 c m true (g, n) none)
    (ta := fun _ => centeredMatrixOfCode) (tb := fun g n => centeredMatrixOfCode (n.1, fun t => G.boxRowCode2 c m true (g, n) (some (false, t))))
    (va := fun g => G.evalShifted false (u false) g) (vb := fun g n => u true (g, n))
    (fun g n => fr false g n) (fun g n => fs true g n)
    (fun i a => by
      show centeredMatrixOfCode (pairLabel c i, fun t => G.boxRowCode2 c m true (G.boxCoord c m true i) (some (false, t))) = _
      rw [hBoxCoordEval true i a]; rfl)
    (fun i j a b e1 e2 => by
      have e := centered_matrix_of_code_injective e2
      exact mid_names_distinct (ok.names false) i j a b e1 (congrArg Prod.fst e) (congrArg Prod.snd e))
  have hD := leader_pairing_iff h (fun i => G.targetNode m true i) (fun i => G.shiftedName true (m true) i)
    (fun i => centeredMatrixOfCode (0, G.shiftedName true (m true) i))
    (fb := fun g n => G.evalShifted true (G.boxRowCode2 c m true) g n none) (ta := fun _ => centeredMatrixOfCode)
    (tb := fun g n => centeredMatrixOfCode (0, fun t => G.evalShifted true (G.boxRowCode2 c m true) g n (some (true, t))))
    (va := fun _ _ => (0 : V)) (vb := fun g => G.evalShifted true (u true) g)
    (fun g n => fr true g n)
    (fun i a => funext fun t => by rw [target_node_true_apply, target_node_true_apply, ok.mapInvariant _ i a])
    (fun i a => by
      show centeredMatrixOfCode (0, fun t => G.evalShifted true (G.boxRowCode2 c m true) (G.targetNode m true i) (pairLabel c i, G.shiftedName true (m true) i)
        (some (true, t))) = _
      rw [eval_shifted_target, hBoxCoordEval true i a]
      simp only [lead, optionValOrOne, selectVectorBit, Option.elim, Bool.cond_true]
      split_ifs
      rfl)
    (fun i j a b e1 e2 hExpEqPow2 => det true i j a b e1 e2 (congrArg Prod.snd (centered_matrix_of_code_injective hExpEqPow2)))
  refine (and_congr_right' (and_congr hB (and_congr hC hD))).trans ?_
  constructor
  · rintro ⟨hA, hb, hc, hd⟩
    have hUFalseEqV : ∀ i, GroupAction2 c i → u false (G.boxCoord c m false i) = v i := fun i a => (hb i a).symm
    have f1 : ∀ i, GroupAction2 c i → u true (G.boxCoord c m true i) = v i := fun i a =>
      (hc i a).symm.trans ((hFalseCoordEq i).trans (hUFalseEqV i a))
    refine ⟨fun s => (mvs s).2 ⟨?_, fun p hp => hA s p fun e => hp ((fl s p).1 e)⟩, fun i a => ?_⟩
    · cases s
      · exact hUFalseEqV
      · exact f1
    · exact (f1 i a).symm.trans ((r1 i).symm.trans ((hd i a).trans ((r1 _).trans (f1 _ (active_partner h a)))))
  · rintro ⟨hu, hUExtra⟩
    have E : ∀ s i, GroupAction2 c i → u s (G.boxCoord c m s i) = v i := fun s => ((mvs s).1 (hu s)).1
    refine ⟨fun s p hp => ((mvs s).1 (hu s)).2 p fun e => hp ((fl s p).2 e), fun i a => (E false i a).symm,
      fun i a => (hFalseCoordEq i).trans ((E false i a).trans (E true i a).symm), fun i a => ?_⟩
    exact (r1 i).trans ((E true i a).trans ((hUExtra i a).trans ((E true _ (active_partner h a)).symm.trans (r1 _).symm)))

end GeometricPoint2

end
end AuxiliaryTheory.SignedSumProduct.MainStep2
