/- Reading edition
Builds a labelled growth model from a tensor by attaching node labels and segment
decorations, shows it remains nonzero, and lower bounds an extended valuation of the model
by summed entropy contributions.
-/

module

public import P.Auxiliary.P.PlanarGrowthValuationBoundPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.FiniteAction
set_option linter.unusedSectionVars false
variable {B Z W Z' W' V P : Type} {X X' : V → Type} [Fintype B] [DecidableEq B] [Fintype Z]
  [Fintype W] [Fintype Z'] [Fintype W'] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (X' v)] {G : ℝ}

theorem val_le_of_coordinate_pullback (ψ : GradedValuation P B G) {S : StructuralData B Z' W' V X'} {T : StructuralData B Z W V X} (e : Z' ≃ Z)
    (k : W' → W) (g : ∀ v, X' v → X v)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => k (w b)) fun v => g v (x v))
    (hS : S ≠ 0) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  let U : StructuralData B Z' W' V X := fun z w x => T (fun b => e (z b)) (fun b => k (w b)) x
  have hU : U ≠ 0 := fun h0 => hS <| funext fun z => funext fun w => funext fun x =>
    (h z w x).trans (congrFun (congrFun (congrFun h0 z) w) fun v => g v (x v))
  refine (ψ.res y ⟨fun v a b => if b = g v a then 1 else 0, fun z w x => ?_⟩ hS).trans
    (ψ.step y ⟨fun _ => e.symm, fun _ _ w => k w, fun _ _ _ => 1, fun z w x => ?_⟩ hU)
  · rw [h, localApply_functional (fun _ _ => 1) g]
    simp [U]
  · rw [sum_eq_single fun b => e (z b)]
    · simp [U]
    · exact fun z' _ hz => if_neg fun h' => hz (funext fun b => e.symm_apply_eq.1 (h' b))
    · simp

variable (D : PlanarGrowthData B)

abbrev GrowthLabelIndex : Type := {a : D.A // D.indexOf a = none} ⊕ D.J

def growthLabelNode : GrowthLabelIndex D → B := Sum.elim (fun a => D.node a) D.segmentNode

abbrev ExtendedVertex (V : Type) : Type := (V ⊕ D.A ⊕ D.J ⊕ D.J) ⊕ D.J

def growthLabelVertex : GrowthLabelIndex D → ExtendedVertex D V := Sum.elim (fun a => .inl (.inr (.inl a))) .inr

variable (ExtendedLabel Db : Type) (Dc : D.J → Type)

@[reducible] def growthModelFiber (X : V → Type) : ExtendedVertex D V → Type :=
  sumFamily (sumFamily X (sumFamily (fun _ => ExtendedLabel) (sumFamily Dc fun _ => Db))) fun j => ExtendedLabel × Dc j × Db

def extendGradedFamily (T : StructuralData B Z W V X) : StructuralData B (Z × ExtendedLabel) W (ExtendedVertex D V) (growthModelFiber D ExtendedLabel Db Dc X) := fun z w x =>
  open Classical in
  if (∀ a, D.indexOf a = none → x (.inl (.inr (.inl a))) = (z (D.node a)).2) ∧
      ∀ j, x (.inr j) = ((z (D.segmentNode j)).2, x (.inl (.inr (.inr (.inl j)))),
        x (.inl (.inr (.inr (.inr j))))) then
    T (fun b => (z b).1) w fun v => x (.inl (.inl v)) else 0

def segmentEndpoints : D.J ⊕ D.J → Bool → ExtendedVertex D V
  | .inl j, false => .inl (.inr (.inr (.inl j)))
  | .inl j, true => .inr j
  | .inr j, false => .inr j
  | .inr j, true => .inl (.inr (.inr (.inr j)))

def growthVertexInclusion : V ⊕ GrowthLabelIndex D → ExtendedVertex D V := Sum.elim (fun v => .inl (.inl v)) (growthLabelVertex D)

variable [Fintype ExtendedLabel] [Nonempty ExtendedLabel] [Fintype Db] [Nonempty Db] [∀ j, Fintype (Dc j)]
  [∀ j, Nonempty (Dc j)]

instance instFintypeGrowthModelFiber (p : ExtendedVertex D V) : Fintype (growthModelFiber D ExtendedLabel Db Dc X p) :=
  inferInstanceAs (Fintype (sumFamily (sumFamily X (sumFamily (fun _ => ExtendedLabel) (sumFamily Dc fun _ => Db)))
    (fun j => ExtendedLabel × Dc j × Db) p))

open Classical in
def labeledEdgeTensor (T : StructuralData B Z W V X) : StructuralData B ((Z × ExtendedLabel) × Unit) (W × Unit) (ExtendedVertex D V) fun _ =>
    (∀ p, sumFamily X (fun _ : GrowthLabelIndex D => ExtendedLabel) p) × ∀ e, sumFamily Dc (fun _ : D.J => Db) e :=
  ((T.attachLabels (growthLabelNode D) fun _ => (univ : Finset ExtendedLabel)).push (growthVertexInclusion D)).tensor2
    (StructuralData.trivialGrading B (edgeDiagonal (segmentEndpoints D) (sumFamily Dc fun _ => Db)))

def reindex_pullback : ∀ p : ExtendedVertex D V, (∀ p, sumFamily X (fun _ : GrowthLabelIndex D => ExtendedLabel) p) ×
    (∀ e, sumFamily Dc (fun _ : D.J => Db) e) → growthModelFiber D ExtendedLabel Db Dc X p
  | .inl (.inl v), c => c.1 (.inl v)
  | .inl (.inr (.inl a)), c =>
    if h : D.indexOf a = none then c.1 (.inr (.inl ⟨a, h⟩)) else Classical.arbitrary ExtendedLabel
  | .inl (.inr (.inr (.inl j))), c => c.2 (.inl j)
  | .inl (.inr (.inr (.inr j))), c => c.2 (.inr j)
  | .inr j, c => (c.1 (.inr (.inr j)), c.2 (.inl j), c.2 (.inr j))

theorem labeled_edge_tensor_eq_pullback (T : StructuralData B Z W V X) (z w x) : labeledEdgeTensor D ExtendedLabel Db Dc T z w x =
    extendGradedFamily D ExtendedLabel Db Dc T (fun b => (z b).1) (fun b => (w b).1) fun p => reindex_pullback D ExtendedLabel Db Dc p (x p) := by
  classical
  simp only [labeledEdgeTensor, extendGradedFamily, StructuralData.tensor2, StructuralData.push, StructuralData.attachLabels, StructuralData.trivialGrading, AuxiliaryTheory.tensor2, AuxiliaryTheory.push, edgeDiagonal,
    mem_univ, implies_true, true_and, ite_zero_mul_ite_zero, mul_one]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => ?_, fun j => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨?_, ?_⟩⟩ rfl rfl
  · have := h1 (.inl ⟨a, ha⟩)
    simp only [reindex_pullback, dif_pos ha]
    exact this
  · exact Prod.ext (h1 (.inr j)) (Prod.ext (h2 (.inl j)).symm (h2 (.inr j)))
  · rintro (⟨a, ha⟩ | j)
    · have := h1 a ha
      simp only [reindex_pullback, dif_pos ha] at this
      exact this
    · exact congrArg Prod.fst (h2 j)
  · rintro (j | j)
    · exact (congrArg (·.2.1) (h2 j)).symm
    · exact congrArg (·.2.2) (h2 j)

omit [Fintype B][DecidableEq B][Fintype Z][Fintype W][Fintype V][DecidableEq V][∀v,Fintype (X v)] in
theorem attach_labels_univ_ne_zero {A : Type} {T : StructuralData B Z W V X} (h0 : T ≠ 0) (node : A → B) :
    T.attachLabels node (fun _ => (univ : Finset ExtendedLabel)) ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hw
  have m := Classical.arbitrary ExtendedLabel
  refine Function.ne_iff.2 ⟨fun b => (z b, m), Function.ne_iff.2 ⟨w, Function.ne_iff.2
    ⟨Sum.rec (motive := fun p => sumFamily X (fun _ => ExtendedLabel) p) x fun _ => m, ?_⟩⟩⟩
  simp only [StructuralData.attachLabels]
  rw [if_pos ⟨fun _ => mem_univ _, fun _ => rfl⟩]
  exact hx

theorem push_ne_zero2 {V' : Type} [Fintype V'] [DecidableEq V'] {T : StructuralData B Z W V X} (h0 : T ≠ 0)
    (f : V → V') : T.push f ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h0
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact Function.ne_iff.2 ⟨z, Function.ne_iff.2 ⟨w, AuxiliaryTheory.push_ne_zero hw f⟩⟩

theorem nonempty_fiber : ∀ e, Nonempty (sumFamily Dc (fun _ : D.J => Db) e) := by
  rintro (j | j)
  · exact inferInstanceAs (Nonempty (Dc j))
  · exact inferInstanceAs (Nonempty Db)

open Classical in
theorem growth_edge_diagonal_ne_zero : edgeDiagonal (segmentEndpoints D (V := V)) (sumFamily Dc fun _ => Db) ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ e => (nonempty_fiber D Db Dc e).some, by simp [edgeDiagonal]⟩

theorem labeled_edge_tensor_ne_zero {T : StructuralData B Z W V X} (h0 : T ≠ 0) : labeledEdgeTensor D ExtendedLabel Db Dc T ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ :=
    Function.ne_iff.1 (push_ne_zero2 (attach_labels_univ_ne_zero ExtendedLabel h0 (growthLabelNode D)) (growthVertexInclusion D))
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hz
  exact Function.ne_iff.2 ⟨fun b => (z b, ()), Function.ne_iff.2
    ⟨fun b => (w b, ()), AuxiliaryTheory.tensor_ne_zero hw (growth_edge_diagonal_ne_zero D Db Dc)⟩⟩

theorem growth_model_ne_zero {T : StructuralData B Z W V X} (h0 : T ≠ 0) : extendGradedFamily D ExtendedLabel Db Dc T ≠ 0 := fun h =>
  labeled_edge_tensor_ne_zero D ExtendedLabel Db Dc h0 <| funext fun z => funext fun w => funext fun x =>
    (labeled_edge_tensor_eq_pullback D ExtendedLabel Db Dc T z w x).trans (congrFun (congrFun (congrFun h _) _) _)

theorem growth_model_val_lower_bound (hG : 0 < G) (ψ : GradedValuation P B G) {F : TensorValuation P} (hF : ψ.ExtendsTensorValuation F id id)
    {T : StructuralData B Z W V X} (h0 : T ≠ 0) (π : ExtendedVertex D V → P) :
    ψ.val T (fun v => π (.inl (.inl v))) +
      (∑ b, ψ.I b fun h : {h // growthLabelNode D h = b} => π (growthLabelVertex D h)) * Real.log (Fintype.card ExtendedLabel) +
      ∑ j, (F.d (π (.inl (.inr (.inr (.inl j))))) (π (.inr j)) *
          Real.log (Fintype.card (Dc j)) +
        F.d (π (.inr j)) (π (.inl (.inr (.inr (.inr j))))) * Real.log (Fintype.card Db)) ≤
      ψ.val (extendGradedFamily D ExtendedLabel Db Dc T) π := by
  classical
  haveI := nonempty_fiber D Db Dc
  have hL := attach_labels_univ_ne_zero ExtendedLabel h0 (growthLabelNode D)
  have hW : StructuralData.trivialGrading B (edgeDiagonal (segmentEndpoints D (V := V)) (sumFamily Dc fun _ => Db)) ≠ 0 := fun h =>
    growth_edge_diagonal_ne_zero D Db Dc (congrFun (congrFun h fun _ => ()) fun _ => ())
  have hπ : π ∘ growthVertexInclusion D = Sum.elim (fun v => π (.inl (.inl v))) fun h => π (growthLabelVertex D h) :=
    funext fun p => by cases p <;> rfl
  have hFAtPi := hF (edgeDiagonal (segmentEndpoints D (V := V)) (sumFamily Dc fun _ => Db)) π
  rw [Function.id_comp] at hFAtPi
  refine le_trans (le_of_eq ?_) (val_le_of_coordinate_pullback ψ (Equiv.prodUnique (Z × ExtendedLabel) Unit) Prod.fst
    (reindex_pullback D ExtendedLabel Db Dc) (labeled_edge_tensor_eq_pullback D ExtendedLabel Db Dc T) (labeled_edge_tensor_ne_zero D ExtendedLabel Db Dc h0) π)
  rw [labeledEdgeTensor, ψ.mul π (push_ne_zero2 hL _) hW, ψ.push _ π hL, hπ,
    ψ.val_attach_eq_add_sum hG h0 _ _ _ (fun _ => (univ : Finset ExtendedLabel)) fun _ => univ_nonempty,
    hFAtPi, F.edgeDiagonal, Fintype.sum_sum_type, card_univ, sum_mul, sum_add_distrib]
  rfl

end AuxiliaryTheory.PlanarValuation.FiniteAction
