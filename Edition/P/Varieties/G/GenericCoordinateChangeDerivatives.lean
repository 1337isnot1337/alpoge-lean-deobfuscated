/- Reading edition
Defines a form transformed by a generic matrix of variables and relates its evaluations,
partial derivatives and transversality determinants to those of specific coordinate
changes, yielding normalized frames.
-/

import P.Varieties.E.EquationAndFormLawImplications
import P.Hypersurfaces.U.UniversalSubstitutionJacobian

set_option autoImplicit false

noncomputable section

open MvPolynomial
open SmoothHypersurfaces2 (matrixOfEntries eval_variable_matrix)

namespace ProjectiveVarieties2
namespace PolyRing
variable {s N : ℕ} {R : Type} [CommRing R]

def genericSubstitution (F : MultiForm s N R) : MultiForm s N (MvPolynomial (Fin N × Fin N) R) := linearSubst4 (matrixOfEntries (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)

theorem map_eval_map_C3 (x : Fin N × Fin N → R) (F : MultiForm s N R) : map (eval x) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F) = F := by
  rw [map_map, show (eval x).comp (C : R →+* MvPolynomial (Fin N × Fin N) R) = RingHom.id R from RingHom.ext fun a => eval_C a, map_id]

theorem ev (specializeParams4 : ActionLaws) (x : Fin N × Fin N → R) (F : MultiForm s N R) : map (eval x) (genericSubstitution F) = linearSubst4 (matrixOfEntries x) F := by
  have h := ((specializeParams4 s N (MvPolynomial (Fin N × Fin N) R) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)).2.2.2.2.2.1 R (eval x)).1 (matrixOfEntries (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R))
  rw [eval_variable_matrix, map_eval_map_C3] at h
  exact h

theorem pderiv_coeff_substitution (specializeParams4 : ActionLaws) (F : MultiForm s N R) (r : Fin N × Fin N) (α : CoordIndex s N →₀ ℕ) :
    pderiv r ((genericSubstitution F).coeff α) = (∑ l, X (l, r.2) * genericSubstitution (pderiv (l, r.1) F)).coeff α := by
  classical
  have h1 := ((specializeParams4 s N (MvPolynomial (Fin N × Fin N) R) (genericSubstitution F)).2.2.2.2.2.2.2.2.2 R (pderiv r)).1 α
  have h2 := (specializeParams4 s N (MvPolynomial (Fin N × Fin N) R) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F)).2.2.2.2.2.2.2.2.2 R (pderiv r)
  have h3 : derivCoeffs2 (pderiv r : Derivation R (MvPolynomial (Fin N × Fin N) R) (MvPolynomial (Fin N × Fin N) R)) (map (C : R →+* MvPolynomial (Fin N × Fin N) R) F) = 0 := by
    refine MvPolynomial.ext _ _ fun β => ?_
    rw [h2.1 β, coeff_map, pderiv_C]
    simp
  have h4 := h2.2.2.1 (matrixOfEntries (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R))
  have h5 : linearSubst4 (matrixOfEntries (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)) (0 : MultiForm s N (MvPolynomial (Fin N × Fin N) R)) = 0 := by
    unfold linearSubst4
    exact map_zero _
  rw [h3, h5, zero_add] at h4
  rw [← h1]
  unfold genericSubstitution
  rw [h4]
  refine congrArg (fun G : MultiForm s N (MvPolynomial (Fin N × Fin N) R) => G.coeff α) (Finset.sum_congr rfl fun l _ => ?_)
  rw [Finset.sum_eq_single r.1, Finset.sum_eq_single r.2]
  · have : pderiv r (matrixOfEntries (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) r.1 r.2) = 1 := pderiv_X_self r
    rw [this, C_1, one_mul, pderiv_map]
  · intro j _ hj
    have : pderiv r (matrixOfEntries (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) r.1 j) = 0 := pderiv_X_of_ne (fun h => hj (congrArg Prod.snd h))
    rw [this, C_0, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : pderiv r (matrixOfEntries (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R) i j) = 0 := pderiv_X_of_ne (fun h => hi (congrArg Prod.fst h))
    rw [this, C_0, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem eval_det_mul_det_substitution (specializeParams4 : ActionLaws) (F : MultiForm s N R) (I : Fin N × Fin N → CoordIndex s N →₀ ℕ) (x : Fin N × Fin N → R) :
    eval x ((matrixOfEntries (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) R)).det * (jacobianCoeffMatrix I (genericSubstitution F)).det) = (matrixOfEntries x).det * (jacobianCoeffMatrix I (linearSubst4 (matrixOfEntries x) F)).det := by
  have h := ((specializeParams4 s N (MvPolynomial (Fin N × Fin N) R) (genericSubstitution F)).2.2.2.2.2.1 R (eval x)).2.2.1 I
  rw [ev specializeParams4] at h
  rw [map_mul, RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, eval_variable_matrix, h]

theorem eval_jacobian_coeff_det_eq (specializeParams4 : ActionLaws) (F : MultiForm s N R) (I : Fin N × Fin N → CoordIndex s N →₀ ℕ) (x : Fin N × Fin N → R) (hx : matrixOfEntries x = 1) :
    eval x (Matrix.of fun q r => pderiv r ((genericSubstitution F).coeff (I q))).det = (jacobianCoeffMatrix I F).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun q r => ?_
  show eval x (pderiv r ((genericSubstitution F).coeff (I q))) = (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff (I q)
  rw [pderiv_coeff_substitution specializeParams4, ← coeff_map, map_sum]
  refine congrArg (fun G : MultiForm s N R => G.coeff (I q)) (Finset.sum_congr rfl fun l _ => ?_)
  rw [map_mul, map_X, ev specializeParams4, hx, (specializeParams4 s N R (pderiv (l, r.1) F)).1]

end PolyRing
open PolyRing

theorem exists_substitution_of_trans_and_lift : ActionLaws → SmoothHypersurfaces2.Lift → NormalizedFrameExists := by
  intro specializeParams4 li s N c d k L _ _ _ _ _ O F hO hG
  classical
  obtain ⟨F₀, rfl, -, I, hu⟩ := hG
  let f : k →+* O := (algebraMap k L).codRestrict O hO
  letI : Algebra k O := f.toAlgebra
  haveI : IsAlgClosed (FractionRing O) :=
    IsAlgClosed.of_ringEquiv L (FractionRing O) (FractionRing.algEquiv O L).symm.toRingEquiv
  let x₀ : Fin N × Fin N → O := fun r => (1 : Matrix (Fin N) (Fin N) O) r.1 r.2
  have hx₀ : matrixOfEntries x₀ = 1 := rfl
  obtain ⟨x, hx1, hx2⟩ := li k O (Fin N × Fin N) (fun q => (genericSubstitution F₀).coeff (I q))
    ((matrixOfEntries (X : Fin N × Fin N → MvPolynomial (Fin N × Fin N) O)).det * (jacobianCoeffMatrix I (genericSubstitution F₀)).det) x₀ (by
      rw [map_mul, eval_det_mul_det_substitution specializeParams4, eval_jacobian_coeff_det_eq specializeParams4 F₀ I x₀ hx₀, hx₀, (specializeParams4 s N O F₀).1, Matrix.det_one, one_mul]
      exact hu.mul hu)
  rw [eval_det_mul_det_substitution specializeParams4] at hx2
  have h1 : IsUnit (matrixOfEntries x).det := isUnit_of_mul_isUnit_left hx2
  have h2 : IsUnit (jacobianCoeffMatrix I (linearSubst4 (matrixOfEntries x) F₀)).det := isUnit_of_mul_isUnit_right hx2
  let g₀ : GL (Fin N) O := Matrix.GeneralLinearGroup.mk'' (matrixOfEntries x) h1
  let g : GL (Fin N) L := Matrix.GeneralLinearGroup.map O.subtype g₀
  have hg : g.val = (matrixOfEntries x).map O.subtype := rfl
  have hgi : (g⁻¹).val = (g₀⁻¹).val.map O.subtype := rfl
  have hsub : linearSubst4 g.val (map O.subtype F₀) = map O.subtype (linearSubst4 (matrixOfEntries x) F₀) := by
    rw [hg]
    exact (((specializeParams4 s N O F₀).2.2.2.2.2.1 L O.subtype).1 (matrixOfEntries x)).symm
  refine ⟨g, I, fun i j => ⟨?_, ?_⟩, fun q => ?_, ?_⟩
  · rw [hg]
    exact (matrixOfEntries x i j).2
  · rw [hgi]
    exact ((g₀⁻¹).val i j).2
  · obtain ⟨c, hc⟩ := hx1 q
    refine ⟨c, ?_⟩
    rw [hsub, coeff_map, ← ev specializeParams4, coeff_map, ← hc]
    rfl
  · rw [hsub, ((specializeParams4 s N O (linearSubst4 (matrixOfEntries x) F₀)).2.2.2.2.2.1 L O.subtype).2.2.1 I, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (O.valuation_eq_one_iff _).1 h2

end ProjectiveVarieties2
