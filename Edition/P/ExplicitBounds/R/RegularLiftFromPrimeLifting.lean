/- Reading edition
Shows that parameter substitution and Jacobian determinants commute with coefficient maps,
then combines prime selection and local point lifting to lift regular systems.
-/

import P.ExplicitBounds.J.JacobianAndPrimeLiftingStatements

section

noncomputable section
namespace ArithBounds.DifferentialSpecialization.StripLift
open MvPolynomial

namespace RegularLiftOfPrimeLifting

theorem eval2_aeval_sum_elim {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (y : ι → S)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    eval₂ ψ y (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (ψ ∘ c) y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (eval₂Hom ψ y) a
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem map_subst_parameters {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    map ψ (aeval (Sum.elim (fun k => C (c k)) X) f) =
        aeval (Sum.elim (fun k => C (ψ (c k))) X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem restrictedJacobianDet_map {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (ψ : R →+* S)
    (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    restrictedJacobianDet T (fun i => map ψ (ρ i)) = map ψ (restrictedJacobianDet T ρ) := by
  unfold restrictedJacobianDet
  refine Eq.trans ?_ (RingHom.map_det (map ψ) _).symm
  congr 1
  funext i j
  exact pderiv_map

end RegularLiftOfPrimeLifting

open RegularLiftOfPrimeLifting in
theorem regular_lift_of_prime_lifting : RegularLiftOfPrimeLifting := by
  intro hAux hCompare hlift K F π ι _ _ _ _ _ z p T ρ x hp hRangeAux het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let quotientMap : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have hMapConstants : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, ArithmeticCore.V.RationalPoint2.val, hp k]
  have hMapSubst : (fun i => map z.φ (quotientMap i)) = fun i => RationalExtensions.subst (z.val ∘ p) (ρ i) := by
    funext i
    simp only [quotientMap, map_subst_parameters, hMapConstants, RationalExtensions.subst]
  have hAevalMap : ∀ f : MvPolynomial ι z.A, aeval x (map z.φ f) = eval₂ z.φ x f := by
    intro f
    simp [aeval_def, eval₂_map]
  have heval : ∀ i, eval₂ z.φ x (quotientMap i) = aeval x (RationalExtensions.subst (z.val ∘ p) (ρ i)) := by
    intro i
    rw [← congrFun hMapSubst i, hAevalMap]
  set P := RingHom.ker (eval₂Hom z.φ x) with hP
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ i ∉ T, quotientMap i ∈ P := by
    intro i hi
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, heval i]
    exact het.1 i hi
  have hJacNotMem : restrictedJacobianDet T quotientMap ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← hAevalMap, ← restrictedJacobianDet_map, hMapSubst] at h
    exact hAux ι F F T _ x het h
  obtain ⟨q, hq, hqAux, hqRho, hqLeT⟩ := hCompare ι z.A T quotientMap P hPprime hmem hJacNotMem
  obtain ⟨K', _, _, x', z', hloc, hA, hx, hzLift, hind, hadj⟩ := hlift K F ι z T x q hq hRangeAux hqAux hqLeT
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := hzLift (quotientMap i) (hqRho i hi)
  rwa [eval2_aeval_sum_elim] at h

end ArithBounds.DifferentialSpecialization.StripLift
