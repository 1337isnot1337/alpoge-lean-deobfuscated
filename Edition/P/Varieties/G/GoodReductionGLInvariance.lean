/- Reading edition
Derives GL invariance of good reduction from the form laws, by lifting a reduction to
bounded specialization data and comparing the resulting forms over the valuation ring.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Varieties.N.NonsingularMinorsAndIntegralMatrixLifts

set_option autoImplicit false
namespace ProjectiveVarieties2
open MvPolynomial IsLocalRing

theorem good_reduction_gl_invariant_of_forms : FormLaws → GoodReductionGLInvariant := by
  intro ambientDim s N c d L _ O F g m hg ⟨F₀, e, r, I, u⟩
  subst e
  obtain ⟨g₀, e⟩ := ResidueLift.lift O g hg
  have hInv := ambientDim.linearSubst4
  have m₀ : IsMultihomogeneous d F₀ := (support_map_of_injective F₀ O.subtype_injective).ge.trans m
  refine ⟨linearSubst4 g₀.val F₀, by rw [((hInv s N O F₀).2.2.2.2.2.1 L _).1, e], (ambientDim.smooth N c O _ _ _ _ g₀ ?_).1 r, ?_⟩
  · rw [← (ambientDim.move N O ⊥ g₀).2.2.2.2.1]
    exact (Submodule.span_span_of_tower O _ _).symm.trans ((congrArg (fun V : Submodule O (Poly2 N O) => Submodule.span (Poly2 N O) (V : Set (Poly2 N O)))
      (((ambientDim.components3 s N d).2 O F₀ m₀).2.1 g₀)).trans (Submodule.span_span_of_tower O _ _))
  have dt : ∀ I (H : MultiForm s N O), (jacobianCoeffMatrix I (map (residue O) H)).det ≠ 0 ↔ IsUnit (jacobianCoeffMatrix I H).det := fun I H => by
    rw [((hInv s N O H).2.2.2.2.2.1 _ _).2.2.1, ← RingHom.mapMatrix_apply, ← RingHom.map_det, residue_ne_zero_iff_isUnit]
  have e' : map (residue O) (linearSubst4 g₀.val F₀) = linearSubst4 (Matrix.GeneralLinearGroup.map (residue O) g₀).val (map (residue O) F₀) :=
    ((hInv s N O F₀).2.2.2.2.2.1 _ _).1 _
  simp only [← dt] at u ⊢
  rw [e']
  generalize Matrix.GeneralLinearGroup.map (residue O) g₀ = h
  generalize map (residue O) F₀ = H at u
  have z0 : ∀ α, (0 : MultiForm s N (ResidueField O)).coeff α = 0 := fun _ => by simp
  refine ResidueLift.exists_eval_det_ne_zero_of_indep (fun α r => jacobianCoeffMatrix (fun _ => α) (linearSubst4 h.val H) r r) fun y hy => _root_.funext fun q => ?_
  have a : matrixAction2 (Matrix.of fun i j => y (i, j)) (linearSubst4 h.val H) = 0 := MvPolynomial.ext _ _ fun α =>
    (((hInv s N _ (linearSubst4 h.val H)).2.2.2.2.2.2.1 _ (fun _ => α) q).trans (hy α)).trans (z0 α).symm
  have b := congrArg (linearSubst4 (h⁻¹).val) a
  rw [(hInv s N _ H).2.2.2.2.2.2.2.1, (hInv s N _ _).2.1, h.mul_inv, (hInv s N _ _).1, show linearSubst4 (h⁻¹).val (0 : MultiForm s N (ResidueField O)) = 0 from map_zero _] at b
  have t := Matrix.eq_zero_of_mulVec_eq_zero u (v := fun r => (h.val * (Matrix.of fun i j => y (i, j)) * (h⁻¹).val) r.1 r.2)
    (_root_.funext fun p => ((hInv s N _ H).2.2.2.2.2.2.1 _ I p).symm.trans (by rw [b]; exact z0 _))
  have t' : h.val * (Matrix.of fun i j => y (i, j)) * (h⁻¹).val = 0 := Matrix.ext fun i j => congrFun t (i, j)
  rw [Units.mul_left_eq_zero, Units.mul_right_eq_zero] at t'
  exact congrFun (congrFun t' q.1) q.2

end ProjectiveVarieties2
