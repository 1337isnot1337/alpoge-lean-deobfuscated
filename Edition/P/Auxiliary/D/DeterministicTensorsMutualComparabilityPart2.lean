/- Reading edition
Defines deterministic tensors concentrated at one point with zero weights, shows they
reach each other under compatibility, and proves mutual comparability survives shifts and
products, leaving extremal values of matrix pairs unchanged.
-/

module

public import P.Auxiliary.A.AttachRefinementExpectationBoundsPart2
import P.Auxiliary.M.MinimalBreakpointsAndDyadicScalePart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionModels
variable {A B : Type}

structure IsDeterministic (e : Compatibility A) (φ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (φ ω) = 1
  zero : ∀ ω z, z ≠ φ ω → e.T ω z = 0
  wt : ∀ l x, e.wt l x = 0

namespace IsDeterministic
variable {e e' : Compatibility A} {f : Compatibility B} {φ : A → ∀ l, e.X l} {φ' : A → ∀ l, e'.X l}
  {ψ : B → ∀ l, f.X l}

private theorem toTransfer3 (h : IsDeterministic e φ) : Transfer2.IsDeterministic e φ := ⟨h.one, h.zero, h.wt⟩

theorem eq_of_tensor_ne_zero (h : IsDeterministic e φ) {ω x} (hx : e.T ω x ≠ 0) : x = φ ω :=
  by_contra fun H => hx (h.zero ω x H)

theorem commutant_bound_of_pow_sub (h : IsDeterministic e φ) (h' : IsDeterministic e' φ') (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hw : e.w0 ≤ e'.w0)
    (hφ : ∀ l ω ω', (∀ l', e'.d l' = e.d l → φ' ω l' = φ' ω' l') → φ ω l = φ ω' l) :
    e.Reaches e' :=
  Transfer2.refines_of_deterministic h.toTransfer3 h'.toTransfer3 hd hφ hw

theorem comap2 (h : IsDeterministic e φ) (g : B → A) : IsDeterministic (e.comap2 g) fun b => φ (g b) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : IsDeterministic e φ) (h' : IsDeterministic f ψ) :
    IsDeterministic (e.mul f) fun ω => Sum.rec (φ ω.1) (ψ ω.2) :=
  let H := h.toTransfer3.mul h'.toTransfer3
  ⟨H.one, H.zero, H.wt⟩

theorem extend_labels [Fintype A] (h : IsDeterministic e φ) {Q : Type} [Fintype Q] (M : Q → Type)
    [∀ p, Fintype (M p)] (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane) :
    IsDeterministic (e.extend_labels M component2 q) fun ω => Sum.rec (φ ω) fun p => component2 p ω where
  one ω := (ite_eq_left fun _ => rfl).trans (h.one ω)
  zero ω z hz := by
    by_cases hp : ∀ p, z (.inr p) = component2 p ω
    · exact (ite_eq_left hp).trans <| h.zero ω _ fun H =>
        hz <| funext fun | .inl l => congrFun H l | .inr p => hp p
    · exact ite_eq_right hp
  wt | .inl l, x => h.wt l x | .inr _, _ => rfl

end IsDeterministic

theorem breakpointConfig_isDeterministic (I : Finset BinaryIndex) (j : ℕ) (x : PartitionPath BinaryIndex) (E : Finset ℝ) :
    IsDeterministic (breakpointConfig I j x E) fun ω => Option.rec ω fun e => ω.component2 (x e) :=
  let H := Transfer2.breakpointConfig_isDeterministic I j x E
  ⟨H.one, H.zero, H.wt⟩

theorem coordinate_model_deterministic {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) :
    IsDeterministic (productConfig n j ξ) fun ω => Option.rec ω ω where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ hz := by
    classical exact ite_eq_right fun H => hz <| funext fun | none => H.1 | some i => H.2 i
  wt _ _ := rfl

def MutuallyComparable [Fintype A] (e e' : Compatibility A) : Prop := e.IsAttachRefinement e' ∧ e'.IsAttachRefinement e

theorem MutuallyComparable.up [Fintype A] {e e' : Compatibility A} (h : MutuallyComparable e e') (c : ℝ) :
    MutuallyComparable (e.up c) (e'.up c) :=
  ⟨h.1.up c, h.2.up c⟩

theorem MutuallyComparable.mul [Fintype A] [Fintype B] {e e' : Compatibility A} {f f' : Compatibility B} (h : MutuallyComparable e e')
    (h' : MutuallyComparable f f') : MutuallyComparable (e.mul f) (e'.mul f') :=
  ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem matrix_ex_eq_of_mutual_comparison [Fintype A] {ι κ : Type} [Fintype ι] [Fintype κ] (F : Flat) {s G : ℝ}
    (hG : 0 < G) {b b' : κ → Compatibility A} {a a' : ι → Compatibility A} (hb : ∀ k, MutuallyComparable (b k) (b' k))
    (ha : ∀ i, MutuallyComparable (a i) (a' i)) (m : Matrix κ ι ℚ) :
    (matrixPair s b a m).ex F G = (matrixPair s b' a' m).ex F G :=
  le_antisymm (ex_le_of_refines F hG (fun k => (hb k).1) (fun i => (ha i).1) m)
    (ex_le_of_refines F hG (fun k => (hb k).2) (fun i => (ha i).2) m)

end AuxiliaryTheory.PlanarValuation.PartitionModels
