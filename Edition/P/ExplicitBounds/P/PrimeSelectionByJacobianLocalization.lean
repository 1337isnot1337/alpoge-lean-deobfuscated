/- Reading edition
Splits off the free variables and uses flatness after inverting the Jacobian to select a
smaller prime containing the equations and preserving algebraic independence.
-/

import P.ExplicitBounds.J.JacobianAndPrimeLiftingStatements
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.RingTheory.Ideal.GoingDown

section

noncomputable section
namespace ArithBounds.DifferentialSpecialization.StripLift
open MvPolynomial

namespace PrimePreservingFreeVariables

variable {ι A : Type} [DecidableEq ι] [CommRing A] (T : Finset ι)

def complementSumEquiv : ι ≃ {l // l ∉ T} ⊕ T :=
  (Equiv.sumCompl (· ∈ T)).symm.trans (Equiv.sumComm _ _)

lemma complementSumEquiv_of_notMem (j : {l // l ∉ T}) : complementSumEquiv T j.1 = Sum.inl j := by
  simp [complementSumEquiv, Equiv.sumCompl_symm_apply_of_neg, j.2]

lemma complementSumEquiv_of_mem (t : T) : complementSumEquiv T t.1 = Sum.inr t := by
  simp [complementSumEquiv, Equiv.sumCompl_symm_apply_of_pos, t.2]

def split : MvPolynomial ι A ≃ₐ[A] MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  (renameEquiv A (complementSumEquiv T)).trans (sumAlgEquiv A _ _)

lemma split_rename_eq_C (f : MvPolynomial T A) : split T (rename Subtype.val f) = C f := by
  have h : ((split T).toAlgHom.comp (rename Subtype.val) : MvPolynomial T A →ₐ[A] _) =
      IsScalarTower.toAlgHom A (MvPolynomial T A) _ := by
    ext t
    simp [split, complementSumEquiv_of_mem, sumAlgEquiv_X_inr]
  simpa using congr($h f)

lemma pderiv_split (j : {l // l ∉ T}) (p : MvPolynomial ι A) :
    pderiv j (split T p) = split T (pderiv (j : ι) p) := by
  simp only [split, AlgEquiv.trans_apply, renameEquiv_apply, pderiv_sumAlgEquiv]
  rw [← complementSumEquiv_of_notMem, pderiv_rename (complementSumEquiv T).injective]

variable [Fintype ι] (ρ : ι → MvPolynomial ι A)

def equations (i : {l // l ∉ T}) : MvPolynomial {l // l ∉ T} (MvPolynomial T A) :=
  split T (ρ i)

abbrev EquationQuotient := MvPolynomial {l // l ∉ T} (MvPolynomial T A) ⧸ Ideal.span
    (Set.range (equations T ρ))

def equationPresentation : Algebra.PreSubmersivePresentation (MvPolynomial T A) (EquationQuotient T ρ)
    {l // l ∉ T} {l // l ∉ T} :=
  .naive id Function.injective_id

lemma presentation_jacobian_eq_split :
    (equationPresentation T ρ).jacobian = Ideal.Quotient.mk _ (split T (restrictedJacobianDet T ρ)) := by
  rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
  have hM : (equationPresentation T ρ).jacobiMatrix =
      (Matrix.map (fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)) (split T)).transpose := by
    ext i j : 1
    change _ = split T (pderiv (i : ι) (ρ j))
    simp [equationPresentation, equations, pderiv_split]
  have h := RingHom.map_det (split T).toRingHom fun i j : {l // l ∉ T} => pderiv (j : ι) (ρ i)
  rw [hM, Matrix.det_transpose, restrictedJacobianDet]
  exact congrArg (Ideal.Quotient.mk _) h.symm

abbrev JacobianLocalization := Localization.Away (equationPresentation T ρ).jacobian

instance flat : Module.Flat (MvPolynomial T A) (JacobianLocalization T ρ) := by
  have hunit : IsUnit ((Algebra.PreSubmersivePresentation.localizationAway (JacobianLocalization T ρ)
      (equationPresentation T ρ).jacobian).comp (equationPresentation T ρ)).jacobian := by
    rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    have h := IsLocalization.map_units (JacobianLocalization T ρ)
      (⟨_, 1, pow_one _⟩ : Submonoid.powers (equationPresentation T ρ).jacobian)
    exact h.mul h
  have : Algebra.IsStandardSmooth (MvPolynomial T A) (JacobianLocalization T ρ) :=
    ⟨_, _, inferInstance, inferInstance, ⟨⟨_, hunit⟩⟩⟩
  exact Algebra.Smooth.flat _ _

end PrimePreservingFreeVariables
open PrimePreservingFreeVariables in
theorem exists_prime_preserving_free_vars : PrimePreservingFreeVariables := by
  intro ι A _ _ _ _ T ρ P hP hρ hEquations
  let J := Ideal.span (Set.range (equations T ρ))
  let P' : Ideal (MvPolynomial {l // l ∉ T} (MvPolynomial T A)) := P.comap (split T).symm
  have hP' : P'.IsPrime := Ideal.comap_isPrime _ _
  have hJP : J ≤ P' := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simpa [P', equations] using hρ i i.2
  have hKerLePrime : RingHom.ker (Ideal.Quotient.mk J) ≤ P' := by rw [Ideal.mk_ker]; exact hJP
  let P'' := P'.map (Ideal.Quotient.mk J)
  have hP'' : P''.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hKerLePrime
  have hcomap : P''.comap (Ideal.Quotient.mk J) = P' := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, sup_eq_left.2 hKerLePrime]
  have hr : (equationPresentation T ρ).jacobian ∉ P'' := by
    rw [presentation_jacobian_eq_split]
    intro h
    have h' : split T (restrictedJacobianDet T ρ) ∈ P' := by rw [← hcomap]; exact h
    exact hEquations (by simpa [P'] using h')
  have hdisj : Disjoint (Submonoid.powers (equationPresentation T ρ).jacobian : Set (EquationQuotient T ρ))
      P'' := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ h
    exact hr (hP''.mem_of_pow_mem n h)
  let PB := P''.map (algebraMap (EquationQuotient T ρ) (JacobianLocalization T ρ))
  have hPBPrime : PB.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ _ _ hP'' hdisj
  have hPBUnder : PB.under (EquationQuotient T ρ) = P'' :=
      IsLocalization.under_map_of_isPrime_disjoint _ _ hP'' hdisj
  have : Algebra.HasGoingDown (MvPolynomial T A) (JacobianLocalization T ρ) := Algebra.HasGoingDown.of_flat
  obtain ⟨Q, hQLe14, hQ, hQUnderBot⟩ : ∃ Q ≤ PB, Q.IsPrime ∧ Q.under (MvPolynomial T A) = ⊥ := by
    by_cases h : PB.under (MvPolynomial T A) = ⊥
    · exact ⟨PB, le_rfl, hPBPrime, h⟩
    · obtain ⟨Q, hQLe14, hQ, hQLiesOver⟩ := Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt
        (p := (⊥ : Ideal (MvPolynomial T A))) PB (bot_lt_iff_ne_bot.2 h)
      exact ⟨Q, hQLe14, hQ, hQLiesOver.over.symm⟩
  let φ : MvPolynomial ι A →+* JacobianLocalization T ρ :=
    (algebraMap (EquationQuotient T ρ) (JacobianLocalization T ρ)).comp
        ((Ideal.Quotient.mk J).comp (split T).toRingHom)
  refine ⟨Q.comap φ, Ideal.comap_isPrime _ _, fun x hx => ?_, fun i hi => ?_, fun f hf => ?_⟩
  · have h1 : Ideal.Quotient.mk J (split T x) ∈ P'' := by rw [← hPBUnder]; exact hQLe14 hx
    have h2 : split T x ∈ P' := by rw [← hcomap]; exact h1
    simpa [P'] using h2
  · have h0 : Ideal.Quotient.mk J (split T (ρ i)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨⟨i, hi⟩, rfl⟩)
    change algebraMap (EquationQuotient T ρ) (JacobianLocalization T ρ)
        (Ideal.Quotient.mk J (split T (ρ i))) ∈ Q
    rw [h0, map_zero]
    exact Q.zero_mem
  · have h1 : φ (rename Subtype.val f) = algebraMap (MvPolynomial T A) (JacobianLocalization T ρ) f := by
      rw [IsScalarTower.algebraMap_apply (MvPolynomial T A) (EquationQuotient T ρ) (JacobianLocalization T ρ)]
      change algebraMap (EquationQuotient T ρ) (JacobianLocalization T ρ)
          (Ideal.Quotient.mk J (split T (rename Subtype.val f))) = _
      rw [split_rename_eq_C]
      rfl
    have h2 : f ∈ Q.under (MvPolynomial T A) := by
      rw [Ideal.under, Ideal.mem_comap, ← h1]
      exact hf
    rwa [hQUnderBot, Ideal.mem_bot] at h2

end ArithBounds.DifferentialSpecialization.StripLift
