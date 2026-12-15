/- Reading edition
Studies the augmentation defect ideal of an integer group ring over a perfect ring,
proving membership in its n-th power is equivalent to divisibility of the Witt image by
p^n.
-/

module
public import P.Zeta.O.OddPrimeTorusOrbitStatements
public import P.CoordinateModels.A.ActiveTorusProductPackings
public import P.CoordinateModels.G.GradingEquivariantAutomorphisms
public import P.CoordinateModels.F.FinitaryTransvectionsAndLevelSets
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.CoordinateModels.W.WittLiftsAndAdditivityDefects
public import P.CoordinateModels.C.CoordinateGradingsAndEquivariance
public import P.CoordinateModels.T.TorusConjugatedTransvectionsPart2
public import P.CoordinateModels.T.TorusOrbitPointProducts
public import P.CoordinateModels.C.CoefficientChainsAndTorusOrbits
public import P.CoordinateModels.C.ControlledApproximationOfFiltrations

@[expose] public section

open Filter
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates ZetaTheory.WittFrameConstruction
namespace OddPrimeWordCongruenceEstimate

section Witt
variable {A : Type} [CommRing A]

private def monoidAlgebraEval (A : Type) [CommRing A] : MulGroupRing A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem monoid_algebra_eval_mono_elt (t : A) : monoidAlgebraEval A (monoElt t) = t := by simp [monoidAlgebraEval, monoElt]

private theorem add_hom_eq_of_mono_elt_eq {B : Type} [AddCommGroup B] (f g : MulGroupRing A →+ B) (h : ∀ t, f (monoElt t) = g (monoElt t))
    (χ : MulGroupRing A) : f χ = g χ := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z _ hx => rw [map_zsmul, map_zsmul, hx]

private def monoEltQuotientHom (A : Type) [CommRing A] : A →+ MulGroupRing A ⧸ defectIdeal A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (monoElt t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact splice_mem_defectIdeal s t

private theorem mem_defect_ideal_of_eval_eq_zero {χ : MulGroupRing A} (h : monoidAlgebraEval A χ = 0) : χ ∈ defectIdeal A := by
  have key : Ideal.Quotient.mk (defectIdeal A) χ = monoEltQuotientHom A (monoidAlgebraEval A χ) :=
    add_hom_eq_of_mono_elt_eq (Ideal.Quotient.mk (defectIdeal A) : MulGroupRing A →+ MulGroupRing A ⧸ defectIdeal A)
      ((monoEltQuotientHom A).comp (monoidAlgebraEval A : MulGroupRing A →+ A)) (fun t => by
        change Ideal.Quotient.mk (defectIdeal A) (monoElt t) = monoEltQuotientHom A (monoidAlgebraEval A (monoElt t))
        rw [monoid_algebra_eval_mono_elt]
        rfl) χ
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem p_mem_defect_ideal : (p : MulGroupRing A) ∈ defectIdeal A :=
  mem_defect_ideal_of_eval_eq_zero (by rw [map_natCast, CharP.cast_eq_zero])

private theorem defect_ideal_le_mul_self_sup_span_p : defectIdeal A ≤ defectIdeal A * defectIdeal A ⊔ Ideal.span {(p : MulGroupRing A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (monoElt a) (monoElt b)
  obtain ⟨v, hAddPowEq⟩ := exists_add_pow_prime_eq hp (additivityDefect a b) (monoElt (a + b))
  have hsum : additivityDefect a b + monoElt (a + b) = monoElt a + monoElt b := by rw [additivityDefect, sub_add_cancel]
  have key : additivityDefect (frobenius A p a) (frobenius A p b) =
      additivityDefect a b ^ p + p * (additivityDefect a b * monoElt (a + b) * v - monoElt a * monoElt b * u) := by
    rw [additivityDefect, ← map_add]
    simp only [frobenius_def, monoElt_pow]
    rw [hsum] at hAddPowEq
    linear_combination hAddPowEq - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (splice_mem_defectIdeal a b) p)

private theorem defect_ideal_le_pow_sup_span_p (n : ℕ) : defectIdeal A ≤ defectIdeal A ^ n ⊔ Ideal.span {(p : MulGroupRing A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (defect_ideal_le_mul_self_sup_span_p p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem witt_eval_coeff_zero3 (χ : MulGroupRing A) : (doubleLowerThreshold p A χ).coeff 0 = monoidAlgebraEval A χ :=
  add_hom_eq_of_mono_elt_eq ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp
    (doubleLowerThreshold p A : MulGroupRing A →+ WittVector p A)) (monoidAlgebraEval A : MulGroupRing A →+ A) (fun t => by
      change (doubleLowerThreshold p A (monoElt t)).coeff 0 = monoidAlgebraEval A (monoElt t)
      rw [witt_monoElt, monoid_algebra_eval_mono_elt, WittVector.teichmuller_coeff_zero]) χ

private theorem pow_dvd_witt_eval_of_mem_defect_ideal_pow {n : ℕ} {χ : MulGroupRing A} (h : χ ∈ defectIdeal A ^ n) :
    (p : WittVector p A) ^ n ∣ doubleLowerThreshold p A χ := by
  have h₁ : (defectIdeal A).map (doubleLowerThreshold p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, witt_eval_coeff_zero3]
    simp [additivityDefect, monoid_algebra_eval_mono_elt]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem mem_defect_ideal_pow_of_pow_dvd_witt_eval {n : ℕ} {χ : MulGroupRing A} (h : (p : WittVector p A) ^ n ∣ doubleLowerThreshold p A χ) :
    χ ∈ defectIdeal A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ defectIdeal A := by
      refine mem_defect_ideal_of_eval_eq_zero ?_
      rw [← witt_eval_coeff_zero3 p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (defect_ideal_le_pow_sup_span_p p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (pow_dvd_witt_eval_of_mem_defect_ideal_pow p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : doubleLowerThreshold p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (p_mem_defect_ideal p)

end Witt

end OddPrimeWordCongruenceEstimate
end ZetaTheory.WittFrameConstruction.WittCoordinates2
