/- Reading edition
Defines tensors equivalent to a product of diagonal indicator tensors and shows the class
is nonzero, integral, closed under equivalence, tensor products, tensor powers and big
tensors, and contains diagonal indicators.
-/

module

public import P.Auxiliary.P.PadicDecompositionCostAndDiagonalsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {U : (∀ v, Z v) → ℚ}

def IsDiagonalEquiv (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : DiagonalProductData V, Equivalent w.toTensor2 T

namespace IsDiagonalEquiv

theorem toTensor2 (z : DiagonalProductData V) : IsDiagonalEquiv z.toTensor2 := ⟨z, IntRestricts.refl2 _, IntRestricts.refl2 _⟩

theorem congr (h : IsDiagonalEquiv S) (e : Equivalent S T) : IsDiagonalEquiv T :=
  let ⟨w, h₁, h₂⟩ := h; ⟨w, h₁.trans e.1, e.2.trans h₂⟩

theorem ne_zero_of_ne_zero (h : IsDiagonalEquiv T) : T ≠ 0 :=
  let ⟨w, h₁, _⟩ := h; h₁.upper_companion.ne_zero_of_ne_zero w.diagonal_product_ne_zero

theorem curve_coordinates_integral_over_x (h : IsDiagonalEquiv T) : Integral T := let ⟨w, _, h₂⟩ := h; h₂.curve_coordinates_integral_over_x w.curve_coordinates_integral_over_x

private theorem big_tensor_diagonal_equiv {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    IsDiagonalEquiv (bigTensor (X := fun i _ => Fin (n i + 1)) fun i => diagonalIndicator (S i)) := by
  let e := Fintype.equivFin ι
  refine ⟨⟨_, S ∘ e.symm, n ∘ e.symm⟩, Equivalent.of_equiv3
    (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e.symm) fun x => ?_⟩
  exact Fintype.prod_equiv e.symm _ _ fun j => by simp

protected theorem bigTensor {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, IsDiagonalEquiv (T i)) :
    IsDiagonalEquiv (bigTensor T) := by
  choose w hw using h
  refine ((big_tensor_diagonal_equiv (fun p : Σ i, Fin (w i).m => (w p.1).S p.2) fun p => (w p.1).n p.2).congr
    (Equivalent.of_equiv3 (fun _ => Equiv.piCurry fun i j => Fin ((w i).n j + 1)) fun _ => ?_)).congr
    ⟨IntRestricts.bigTensor fun i => (hw i).1, IntRestricts.bigTensor fun i => (hw i).2⟩
  exact Fintype.prod_sigma _

protected theorem scale2 (h : IsDiagonalEquiv T) (n : ℕ) : IsDiagonalEquiv (scale2 n T) :=
  IsDiagonalEquiv.bigTensor fun _ => h

protected theorem tensor2 (hS : IsDiagonalEquiv S) (hT : IsDiagonalEquiv T) : IsDiagonalEquiv (tensor2 S T) := by
  letI : ∀ b v, Fintype (cond b (X v) (Y v)) := fun b v => by
    cases b <;> dsimp only [cond] <;> infer_instance
  refine (IsDiagonalEquiv.bigTensor (X := fun b v => cond b (X v) (Y v))
    (T := fun b => match b with | true => S | false => T) fun b => b.rec hT hS).congr
    ⟨IntRestricts.sub' (fun _ z => (z true, z false)) fun _ => Fintype.prod_bool _,
      IntRestricts.sub' (fun v p b => (Bool.rec p.2 p.1 b : cond b (X v) (Y v))) fun _ => by
        simp only [bigTensor, Fintype.prod_bool]; rfl⟩

protected theorem diagonalIndicator {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    IsDiagonalEquiv (diagonalIndicator (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine ((IsDiagonalEquiv.toTensor2 ⟨1, fun _ => S, fun _ => n⟩).congr
    (tensorPow_one (diagonalIndicator (A := Fin (n + 1)) S))).congr
    ⟨diagonal_le_of_card_le S ?_, diagonal_le_of_card_le S ?_⟩ <;> simp [hn]

end IsDiagonalEquiv
end AuxiliaryTheory.PlanarValuation
