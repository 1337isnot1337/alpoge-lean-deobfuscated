/- Reading edition
Transfers adapted polynomial bounds to the general position setting under stability when
passing from a reindexed family to the original family.
-/

import P.UniformPoints.C.ComputableGeneralTypeParameterBounds
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.UniformBoundReduction
open IntermediateField GT Set MvPolynomial
theorem isAdapted_generalPosition_of_reindex (le : UniformPoints2.uniformGeneralTypeBound) {q : ℕ → ∀ (Ω : Type) [Field Ω] {σ N : ℕ}, (Fin σ → MvPolynomial (Fin N) Ω) → MvPolynomial (Fin N) Ω → Prop} (h : UniformPoints2.IsAdapted q)
    (i : ∀ (B : ℕ) (Ω : Type) [Field Ω] (s σ N : ℕ) (π : Fin s → Fin σ) (T : Fin σ → MvPolynomial (Fin N) Ω) (P : MvPolynomial (Fin N) Ω), q B Ω (T ∘ π) P → q B Ω T P) : UniformPoints2.GeneralPosition2.IsAdapted q := by
  obtain ⟨c, cc, lc, hc⟩ := exists_computable_recursiveStep_bound le
  obtain ⟨G, cG, hG⟩ := h
  refine ⟨_, cG.comp cc, fun Ω k R _ _ _ _ _ _ _ σ N T ξ l d ge n gt => ?_⟩
  obtain ⟨π, s⟩ := rep n l (lc σ)
  have e : ∀ x : Fin N → k, (∀ i, aeval x (T i) = 0) ↔ ∀ i, aeval x ((T ∘ π) i) = 0 := fun x => s.forall
  obtain ⟨P, a, ⟨x, b, b'⟩, r⟩ := hG Ω k R (c σ) N (T ∘ π) ξ (l.trans (lc σ)) (fun i => (d _).trans (lc σ)) (fun P => (ge P).trans (forall_congr' fun x => imp_congr_left (e x))) n
    (hc σ N l ξ (adjoin k (range ξ)).val (fun w => w.2) gt)
  exact ⟨P, a, ⟨x, (e x).2 b, b'⟩, i _ Ω _ _ _ π T P r⟩
theorem hMulEqOne : UniformPoints2.heightsStatementFromUniform := by
  rintro le ⟨G, cG, hG⟩ hLower nu
  refine ⟨?_, isAdapted_generalPosition_of_reindex le hLower ?_, isAdapted_generalPosition_of_reindex le nu ?_⟩
  · obtain ⟨c, cc, lc, hc⟩ := exists_computable_recursiveStep_bound le
    exact ⟨_, cG.comp cc, fun k _ _ _ σ N X l hNBound R _ _ ξ ge gt => hG k (c σ) N X (l.trans (lc σ)) (cutOutInWeight_mono (lc σ) hNBound) R ξ ge (hc σ N l ξ (adjoin k (range ξ)).val (fun w => w.2) gt)⟩
  · intro B Ω _ s σ N π T P h k E _ _ _ _ _ _ H a
    exact (h k E H fun i => a _).imp_right fun b y z => b y fun i => z _
  · intro B Ω _ s σ N π T P h F _ _ _ H a
    exact (h F H fun i => a _).imp_right fun b y z => b y fun i => z _
end UniformPoints2.UniformBoundReduction
