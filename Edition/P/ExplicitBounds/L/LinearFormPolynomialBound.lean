/- Reading edition
Defines the integer polynomial ∑ x_p·T_p in extra variables, bounds its complexity,
relates its evaluations to constraint coefficients, and combines these to establish the
linear form bound statement. The name `additionLawsExistIff` is a bundle of polynomial
bound properties. No iff about existence of addition laws appears.
-/

import P.Vojta.R.RootVariationAndRigidityEstimates
import P.Vojta.G.GrowthIterationAndJumpClosurePart2

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
namespace Interpolation
open ArithmeticCore.V.ArithmeticRigidity.Interpolation
open MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

namespace linearFormBound

theorem bounded_mono4 (additionLawsExistIff : PolynomialBoundProperties) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (additionLawsExistIff σ σ g g' P P).1 h hP

def linearFormPolynomial {σ : Type} [Fintype σ] {d : ℕ} (x : σ → MvPolynomial (Fin d) ℤ) :
    MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ :=
  ∑ p, rename Sum.inl (x p) * X (Sum.inr (Sum.inl p))

theorem bounded_linearFormPolynomial (additionLawsExistIff : PolynomialBoundProperties) {σ : Type} [Fintype σ] {d g : ℕ}
    (x : σ → MvPolynomial (Fin d) ℤ) (hx : ∀ p, Bounded2 g (x p)) :
    Bounded2 (g + 1 + card σ) (linearFormPolynomial x) := by
  have term : ∀ p ∈ (Finset.univ : Finset σ),
      Bounded2 (g + 1) (rename Sum.inl (x p) * X (Sum.inr (Sum.inl p)) :
        MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ) := by
    intro p _
    obtain ⟨-, -, -, -, -, -, -, -, -, hPairProperty, -⟩ :=
        additionLawsExistIff (Fin d) (Fin d ⊕ (σ ⊕ Fin d)) g g (x p) (x p)
    obtain ⟨-, -, hX, -, -, -, hmul, -⟩ := additionLawsExistIff (Fin d ⊕ (σ ⊕ Fin d)) (Fin d ⊕ (σ ⊕ Fin d)) g 1
      (rename Sum.inl (x p)) (X (Sum.inr (Sum.inl p)))
    exact hmul (hPairProperty (hx p) Sum.inl) (hX _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ :=
    additionLawsExistIff (Fin d ⊕ (σ ⊕ Fin d)) σ (g + 1) (g + 1) 0 0
  have := (hsum Finset.univ _ term).1
  rwa [Finset.card_univ] at this

theorem aeval_comp_ring_hom {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ B] (f : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) :
    aeval (f ∘ v) P = f (aeval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem constraintCoeffs_map {d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : Fin d → A) :
    Interpolation.constraintCoeffs (f ∘ z) = f ∘ Interpolation.constraintCoeffs z := by
  funext i
  simp only [Interpolation.constraintCoeffs, Function.comp_apply, ← Polynomial.coeff_map, Polynomial.map_prod,
      Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]

theorem aeval_sumElim_eq_map {σ ι A : Type} [CommRing A] {inst : Algebra ℤ (MvPolynomial σ A)}
    (e : ι → A) (R : MvPolynomial (σ ⊕ ι) ℤ) :
    aeval (Sum.elim X (C ∘ e) : σ ⊕ ι → MvPolynomial σ A) R =
      map (aeval e).toRingHom (sumAlgEquiv ℤ σ ι R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem aeval_linearFormPolynomial {σ : Type} [Fintype σ] {d : ℕ} {A : Type} [CommRing A]
    {inst : Algebra ℤ (MvPolynomial σ A)}
    (x : σ → MvPolynomial (Fin d) ℤ) (z : Fin d → A) (s : Fin d → Fin d) :
    aeval (Sum.elim ((C ∘ z) ∘ s) (Sum.elim X (C ∘ Interpolation.constraintCoeffs z)) :
        Fin d ⊕ (σ ⊕ Fin d) → MvPolynomial σ A) (linearFormPolynomial x) =
      ∑ p, C (aeval (z ∘ s) (x p)) * X p := by
  simp only [linearFormPolynomial, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr,
    Sum.elim_inl]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (C ∘ z) ∘ s = (C : A →+* MvPolynomial σ A) ∘ (z ∘ s) from rfl, aeval_comp_ring_hom]

theorem apply_two_mul_add_one_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (2 * g + 1) ≤ G' g := by
  have h₀ : 2 * g + 1 ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.1.2 g)
    have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  exact hG.le (hG.1.apply_le_of_bound h₀) (by norm_num)

end linearFormBound

open linearFormBound in
theorem linear_form_bound_holds : Interpolation.linearFormBound := by
  intro additionLawsExistIff G G' hG maps g d σ _ x hd hx
  have hH : Bounded2 (2 * g + 1) (linearFormPolynomial x) :=
    bounded_mono4 additionLawsExistIff (by omega) (bounded_linearFormPolynomial additionLawsExistIff x hx)
  obtain ⟨R, hR, hMapProperty⟩ := maps (2 * g + 1) d d (σ ⊕ Fin d) Sum.inr (linearFormPolynomial x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hAux, -⟩ :=
      additionLawsExistIff σ (Fin d) (G (2 * g + 1)) 0 0 0
    exact bounded_mono4 additionLawsExistIff (apply_two_mul_add_one_le_lift hG g) (hAux R hR α)
  · have hy : (Sum.elim X (C ∘ Interpolation.constraintCoeffs z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
      Interpolation.constraintCoeffs (C ∘ z) := by
      rw [constraintCoeffs_map]; rfl
    have h := hMapProperty (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ Interpolation.constraintCoeffs z)) hy
    rw [aeval_sumElim_eq_map] at h
    simp only [aeval_linearFormPolynomial] at h
    rw [← h, coeff_map]
    rfl

end ArithBounds.CountingFieldsBounds2.Interpolation
