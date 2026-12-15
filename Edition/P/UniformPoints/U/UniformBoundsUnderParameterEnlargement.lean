/- Reading edition
Transfers uniform estimates through computable enlargement of the size parameter and
applies this reduction to assemble a general position point bound.
-/

import P.UniformPoints.C.ComputableGeneralTypeParameterBounds
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.UniformBoundReduction
open IntermediateField GT Set MvPolynomial
theorem up {p q : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop} {c : ℕ → ℕ} (cc : Computable c) (lc : ∀ σ, σ ≤ c σ) (h : Uniformly2 p)
    (i : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N B : ℕ) (K : Set k) (X : Set (Fin N → k)), N ≤ σ → p (c σ) B K X → q σ B K X) : Uniformly2 q := by
  obtain ⟨G, cG, hG⟩ := h
  exact ⟨_, cG.comp cc, fun k _ _ _ σ N l t a K r X hX => i k σ N _ _ X l (hG k (c σ) N (l.trans (lc σ)) t a K (r.trans (Nat.cast_le.2 (lc σ))) X (cutOutInWeight_mono (lc σ) hX))⟩
theorem htPos2 : UniformPoints2.pointBoundsFromUniform := by
  intro le hInput hOutput co
  obtain ⟨c, cc, lc, hc⟩ := exists_computable_recursiveStep_bound le
  have on : ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ) (X : Set (Fin N → k)) e, N ≤ σ → UniformBounds2.GeneralPosition2.Dominates2 e X → IsRightInvertible (c σ) X := by
    rintro k _ _ _ σ N X e l ⟨L, _, _, ξ, a, b, W, h1, -, -, h4, h5, gt⟩
    have s : W ≤ adjoin k (range ξ) := h4.le.trans (adjoin_le_iff.2 (range_subset_iff.2 fun i => div_mem (aeval_mem_adjoin _) (aeval_mem_adjoin _)))
    exact ⟨L, inferInstance, inferInstance, ξ, W, h1, s, h5, hc σ N l ξ W.val (fun w => s w.2) gt⟩
  refine ⟨up cc lc hInput ?_, up cc lc hOutput ?_, up cc lc co ?_⟩
  · rintro k _ _ _ σ N B K X l h ⟨e, d⟩
    exact h (on k σ N X e l d)
  · rintro k _ _ _ σ N B K X l ⟨Z, a, b, h⟩
    exact ⟨Z, a, b, fun Y m => ⟨(h Y m).1, (h Y m).2.1, fun e d => (h Y m).2.2 (on k σ N Y e l d)⟩⟩
  · intro k _ _ _ σ N B K X l h g
    exact h fun L _ _ ξ v => hc σ N l ξ (adjoin k (range ξ)).val (fun w => w.2) (g L ξ v)
end UniformPoints2.UniformBoundReduction
