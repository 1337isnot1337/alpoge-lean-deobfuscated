/- Reading edition
Proves that matrices representing homomorphisms on elliptic curve torsion act correctly on
coordinates, detect vanishing on torsion, and respect composition.
-/

module
public import P.Consequences.L.LatticeMultipliersAndTorsionCoordinatesPart2

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

private lemma modulus_nsmul_vec_eq_zero (a : Fin 2 → ZMod p) : p • a = 0 := by
  funext i
  simp [nsmul_eq_mul]

private lemma vec_eq_sum_single_nsmul (a : Fin 2 → ZMod p) :
    a = ∑ j, (a j).val • (Pi.single j 1 : Fin 2 → ZMod p) := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, nsmul_one,
    ZMod.natCast_zmod_val, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private lemma torsion_matrix_apply_single (h₂ : IsFullTorsionBasis W₂ p e₂)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point) (j : Fin 2) :
    e₂ ((torsionHomMatrix e₁ e₂ f).mulVec (Pi.single j 1)) = f (e₁ (Pi.single j 1)) := by
  have hp : p • f (e₁ (Pi.single j 1)) = 0 := by
    rw [← map_nsmul, ← map_nsmul, modulus_nsmul_vec_eq_zero, map_zero, map_zero]
  have h : ∃ b, e₂ b = f (e₁ (Pi.single j 1)) := h₂.2 _ hp
  have hcol : (torsionHomMatrix e₁ e₂ f).mulVec (Pi.single j 1) = Classical.choose h := by
    funext i
    simp [Matrix.mulVec_single, torsionHomMatrix, h]
  rw [hcol, Classical.choose_spec h]

private lemma matrix_eq_of_torsion_action_eq (h₂ : IsFullTorsionBasis W₂ p e₂)
    {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : ∀ a, e₂ (M.mulVec a) = e₂ (N.mulVec a)) :
    M = N := by
  ext i j
  have := congrFun (h₂.1 (h (Pi.single j 1))) i
  simpa [Matrix.mulVec_single] using this

theorem torsion_matrix_apply2 (h₂ : IsFullTorsionBasis W₂ p e₂)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point)
    (a : Fin 2 → ZMod p) : e₂ ((torsionHomMatrix e₁ e₂ f).mulVec a) = f (e₁ a) := by
  rw [vec_eq_sum_single_nsmul a, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, map_sum, map_nsmul, torsion_matrix_apply_single h₂]

theorem torsion_matrix_eq_zero_iff (h₂ : IsFullTorsionBasis W₂ p e₂)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point) :
    torsionHomMatrix e₁ e₂ f = 0 ↔ ∀ a, f (e₁ a) = 0 := by
  constructor
  · intro h a
    rw [← torsion_matrix_apply2 h₂, h, Matrix.zero_mulVec, map_zero]
  · intro h
    refine matrix_eq_of_torsion_action_eq h₂ fun a => ?_
    rw [torsion_matrix_apply2 h₂, h, Matrix.zero_mulVec, map_zero]

theorem torsion_matrix_comp {W₃ : WeierstrassCurve ℂ}
    {e₃ : (Fin 2 → ZMod p) →+ W₃.toAffine.Point}
    (h₂ : IsFullTorsionBasis W₂ p e₂) (h₃ : IsFullTorsionBasis W₃ p e₃)
    (f : W₁.toAffine.Point →+ W₂.toAffine.Point)
    (f' : W₂.toAffine.Point →+ W₃.toAffine.Point) :
    torsionHomMatrix e₁ e₃ (f'.comp f) = torsionHomMatrix e₂ e₃ f' * torsionHomMatrix e₁ e₂ f := by
  refine matrix_eq_of_torsion_action_eq h₃ fun a => ?_
  rw [← Matrix.mulVec_mulVec, torsion_matrix_apply2 h₃, torsion_matrix_apply2 h₃,
    torsion_matrix_apply2 h₂, AddMonoidHom.comp_apply]

end ArithmeticResults
