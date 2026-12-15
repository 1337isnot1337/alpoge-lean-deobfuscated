/- Reading edition
Shows a saturated ideal satisfying the imported smoothness condition is prime and contains
no variable, and derives the height transfer statement from the good reduction inputs.
-/

import P.Varieties.G.GoodReductionStepDecomposition
import P.Varieties.T.TangentDimensionUnderReduction
set_option autoImplicit false

open MvPolynomial
namespace ProjectiveVarieties2.F
theorem TangentDimensionTransfer.prob {N n : ℕ} {K : Type} [Field K] {I : Ideal (Poly2 N K)} (h : SmoothCase2.ImportedIsSmooth n I) (s : hom_isSaturated I = I) : I.IsPrime ∧ ∀ l, X l ∉ I := by
  obtain ⟨P, p, m, z⟩ := h.integral K (RingHom.id K)
  rw [show map (RingHom.id K) = RingHom.id (Poly2 N K) from RingHom.ext map_id, Ideal.map_id] at m
  obtain rfl : P = I := (Ideal.ext m).trans s
  exact ⟨p, fun l u => X_ne_zero l (z _ u (isHomogeneous_X K l))⟩
theorem heightTransfer_of_goodReduction : GoodReductionInputs → HeightTransfer2 := by
  intro o N n K _ _ O π I _ _ scaleChain st _ hWeightIdentity g boundsPull k _ φ x x0 hx
  choose e f hf h using boundsPull.2
  obtain ⟨γ, hγ⟩ : ∃ γ : Matrix (Fin N) (Fin N) O, γ.map O.subtype = g.val := ⟨fun i j => ⟨_, boundsPull.1 i j⟩, rfl⟩
  obtain ⟨-, m, -, s, -⟩ := o.move N K I g
  have _i := (TangentDimensionTransfer.prob (((o.additionLawsExistIff N n K I).2 scaleChain).1 g) (s.trans (congrArg (move g) st))).1
  have c : ∀ p, map O.subtype (SmoothHypersurfaces2.subst γ p) = SmoothHypersurfaces2.subst g.val (map O.subtype p) := fun p => by rw [← hγ]; exact ((o.subst N O p).2.2.2.2.2.1 K O.subtype).1 γ
  refine TangentDimensionTransfer.exists_tangent_basis_transfer (J := I.comap (map O.subtype)) γ e f hf (fun p => by rw [Ideal.mem_comap, Ideal.mem_comap, c, m]) (fun i l => ?_)
    (fun l u => (TangentDimensionTransfer.prob scaleChain st).2 l (by rwa [Ideal.mem_comap, map_X] at u)) φ x0 hx (hWeightIdentity k φ _)
  have q := (m _).2 (h i l)
  have u : SmoothHypersurfaces2.subst g.val (∑ j, C ((g⁻¹).val i j) * X j) = X i := by
    rw [show (∑ j, C ((g⁻¹).val i j) * X j : Poly2 N K) = SmoothHypersurfaces2.subst (g⁻¹).val (X i) by rw [SmoothHypersurfaces2.subst, aeval_X], (o.subst N K _).2.1, Units.inv_mul, (o.subst N K _).1]
  rw [SmoothHypersurfaces2.subst, map_sub, map_mul, map_pow, show aeval _ (∑ j, C ((g⁻¹).val i j) * X j) = X i from u] at q
  rw [Ideal.mem_comap, map_sub, map_mul, map_pow, c, c, map_X, map_X]
  exact q
end ProjectiveVarieties2.F
