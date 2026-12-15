/- Reading edition
Derives the Cartan normalizer image condition when every torsion representation matrix
commutes or anticommutes with a traceless matrix having irreducible characteristic
polynomial.
-/

module
public import P.Consequences.M.ModPGaloisRepresentationOfTorsion

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open ArithmeticResults StatementData NumberField Module Matrix
open scoped MatrixGroups Classical

theorem cartan_image_of_commute_or_anticommute {F : Type} [Field F] {p : ℕ} [Fact p.Prime]
    {W : WeierstrassCurve F} {e : (Fin 2 → ZMod p) →+ GeometricPoints W} (he : IsTorsionBasis W p e)
    {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hTraceZero11 : J.trace = 0) (hIndexJ : ∀ a : ZMod p, a ^ 2 + J.det ≠ 0)
    (h : ∀ g ∈ (galoisRepresentation he).range, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = J * g ∨ (g : Matrix (Fin 2) (Fin 2) (ZMod p)) * J = -(J * g)) :
    HasCartanNormalizerImage W p := by
  refine ⟨e, Jᵀ, he, ⟨by rw [trace_transpose]; exact hTraceZero11, fun a => by rw [det_transpose]; exact hIndexJ a⟩,
    fun σ => ?_⟩
  have key : ∀ a b, galoisAction W σ (e a) = e b →
      b = (galoisRepresentation he σ : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ a := fun a b hab =>
    he.1 (hab.symm.trans (galoisAction_eq_rep_mulVec he σ a))
  rcases h _ (MonoidHom.mem_range.mpr ⟨σ, rfl⟩) with hc | hc
  · refine ⟨1, fun a b hab => ?_⟩
    rw [key a b hab, vecMul_transpose, vecMul_transpose, galoisAction_eq_rep_mulVec he, mulVec_mulVec, hc,
      ← mulVec_mulVec]
    simp
  · refine ⟨-1, fun a b hab => ?_⟩
    rw [key a b hab, vecMul_transpose, vecMul_transpose, galoisAction_eq_rep_mulVec he, mulVec_mulVec, hc,
      neg_mulVec, ← mulVec_mulVec, map_neg]
    simp

end ArithmeticResults.DegreeTheory
