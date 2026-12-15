/- Reading edition
Characterizes membership in the Laurent series subalgebra defined by homogeneous fractions
and proves invariance under suitable automorphisms, unit scaling, and invertible
coordinate changes.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

noncomputable section

open MvPolynomial Matrix
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.PlaneCoordinateAlgebra

variable {R : Type} [CommRing R]

private lemma smul_eq_algebra_map_mul (r : R) (f : R⸨X⸩) : r • f = algebraMap R R⸨X⸩ r * f := by
  rw [show algebraMap R R⸨X⸩ r = HahnSeries.single 0 r by simp [HahnSeries.algebraMap_apply'],
    HahnSeries.single_zero_mul_eq_smul]

private def linearForm11 (l : Fin 3 → R) : CoordDual R := ∑ i, C (l i) * MvPolynomial.X i

private lemma linear_form_is_homogeneous (l : Fin 3 → R) : (linearForm11 l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (l i) i

private lemma aeval_linear_form2 (X : Fin 3 → R⸨X⸩) (l : Fin 3 → R) :
    aeval X (linearForm11 l) = ∑ i, l i • X i := by
  simp only [linearForm11, map_sum, map_mul, aeval_C, aeval_X, smul_eq_algebra_map_mul]

private def regularDifferentialCoeffSubalgebra2 (X : Fin 3 → R⸨X⸩) : Subalgebra R R⸨X⸩ where
  carrier := {y | HasLocalRepresentation X y}
  algebraMap_mem' r := fun l _ => ⟨0, C r, isHomogeneous_C _ _, by simp⟩
  add_mem' := by
    intro a b ha hb l hl
    obtain ⟨n₁, H₁, hH₁, e₁⟩ := ha l hl
    obtain ⟨n₂, H₂, hH₂, e₂⟩ := hb l hl
    refine ⟨n₁ + n₂, H₁ * linearForm11 l ^ n₂ + H₂ * linearForm11 l ^ n₁, ?_, ?_⟩
    · refine IsHomogeneous.add ?_ ?_
      · simpa using hH₁.mul ((linear_form_is_homogeneous l).pow n₂)
      · simpa [add_comm] using hH₂.mul ((linear_form_is_homogeneous l).pow n₁)
    · simp only [map_add, map_mul, map_pow, aeval_linear_form2, ← e₁, ← e₂]
      ring
  mul_mem' := by
    intro a b ha hb l hl
    obtain ⟨n₁, H₁, hH₁, e₁⟩ := ha l hl
    obtain ⟨n₂, H₂, hH₂, e₂⟩ := hb l hl
    refine ⟨n₁ + n₂, H₁ * H₂, hH₁.mul hH₂, ?_⟩
    simp only [map_mul, ← e₁, ← e₂]
    ring

theorem mem_iff_regular_fraction (X : Fin 3 → R⸨X⸩) (y : R⸨X⸩) : y ∈ regularSubalgebra3 X ↔ HasLocalRepresentation X y := by
  have : regularSubalgebra3 X = regularDifferentialCoeffSubalgebra2 X := Algebra.adjoin_eq (regularDifferentialCoeffSubalgebra2 X)
  rw [this]
  rfl

private lemma regular_fraction_map {X : Fin 3 → R⸨X⸩} {z : R⸨X⸩} (ψ : R⸨X⸩ →ₐ[R] R⸨X⸩)
    (hc : ∀ l : Fin 3 → R, ∑ i, l i * (ψ (X i)).coeff 0 = 0 → ∑ i, l i * (X i).coeff 0 = 0)
    (hz : HasLocalRepresentation X z) : HasLocalRepresentation (fun i => ψ (X i)) (ψ z) := by
  intro l hl
  obtain ⟨n, H, hH, e⟩ := hz l (hc l hl)
  refine ⟨n, H, hH, ?_⟩
  have h1 := congrArg ψ e
  simp only [smul_eq_algebra_map_mul, map_mul, map_pow, map_sum, AlgHom.commutes, comp_aeval_apply] at h1 ⊢
  exact h1

theorem map_subalgebra_of_coeff_zero_eq (X : Fin 3 → R⸨X⸩) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩)
    (h : ∀ i, (Φ (X i)).coeff 0 = (X i).coeff 0) :
    (regularSubalgebra3 X).map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = regularSubalgebra3 (Φ ∘ X) := by
  ext y
  rw [Subalgebra.mem_map, mem_iff_regular_fraction]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_iff_regular_fraction] at hz
    exact regular_fraction_map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) (fun l hl => by simpa [h] using hl) hz
  · intro hy
    refine ⟨Φ.symm y, ?_, by simp⟩
    rw [mem_iff_regular_fraction]
    have := regular_fraction_map (Φ.symm : R⸨X⸩ →ₐ[R] R⸨X⸩) (X := Φ ∘ X)
      (fun l hl => by simpa [h] using hl) hy
    simpa using this

private lemma aeval_mul_of_homogeneous9 {n : ℕ} {H : CoordDual R} (hH : H.IsHomogeneous n)
    (X : Fin 3 → R⸨X⸩) (u : R⸨X⸩) : aeval (fun i => u * X i) H = u ^ n * aeval X H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hCoeffBound := hH (mem_support_iff.mp hd)
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hCoeffBound, Finsupp.weight_apply]
  simp only [Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum]
  ring

theorem subalgebra_unit_scale (X : Fin 3 → R⸨X⸩) (u : R⸨X⸩) (hu : IsUnit u)
    (h : ∀ i, (u * X i).coeff 0 = (X i).coeff 0) : regularSubalgebra3 (fun i => u * X i) = regularSubalgebra3 X := by
  ext y
  rw [mem_iff_regular_fraction, mem_iff_regular_fraction]
  have hs : ∀ l : Fin 3 → R, ∑ i, l i • (u * X i) = u * ∑ i, l i • X i := fun l => by
    simp only [smul_eq_algebra_map_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  constructor
  · intro hy l hl
    obtain ⟨n, H, hH, e⟩ := hy l (by simpa [h] using hl)
    refine ⟨n, H, hH, ?_⟩
    rw [hs, mul_pow, aeval_mul_of_homogeneous9 hH, mul_left_comm] at e
    exact (hu.pow n).mul_left_cancel e
  · intro hy l hl
    obtain ⟨n, H, hH, e⟩ := hy l (by simpa [h] using hl)
    refine ⟨n, H, hH, ?_⟩
    rw [hs, mul_pow, aeval_mul_of_homogeneous9 hH, mul_left_comm, e]

private lemma coeff_zero_mul_vec (A : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → R⸨X⸩) (i : Fin 3) :
    ((A.map (algebraMap R R⸨X⸩) *ᵥ X) i).coeff 0 = ∑ j, A i j * (X j).coeff 0 := by
  simp only [mulVec, dotProduct, Matrix.map_apply, HahnSeries.coeff_sum, ← smul_eq_algebra_map_mul, HahnSeries.coeff_smul,
    smul_eq_mul]

private lemma regular_differential_coeff_mul_vec {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (A B : Matrix (Fin 3) (Fin 3) R)
    (hBA : B * A = 1) (hy : HasLocalRepresentation X y) : HasLocalRepresentation (A.map (algebraMap R R⸨X⸩) *ᵥ X) y := by
  intro l hl
  have hl' : ∑ j, (Aᵀ *ᵥ l) j * (X j).coeff 0 = 0 := by
    rw [← hl]
    simp only [coeff_zero_mul_vec]
    simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨n, H, hH, e⟩ := hy _ hl'
  refine ⟨n, aeval (B.map C *ᵥ MvPolynomial.X) H, ?_, ?_⟩
  · have hg : ∀ i, ((B.map C *ᵥ MvPolynomial.X) i : CoordDual R).IsHomogeneous 1 := fun i => by
      simp only [mulVec, dotProduct, Matrix.map_apply]
      exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X (B i j) j
    have := hH.aeval _ hg
    rwa [one_mul] at this
  · have hSumEq : ∑ i, l i • (A.map (algebraMap R R⸨X⸩) *ᵥ X) i = ∑ j, (Aᵀ *ᵥ l) j • X j := by
      simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, smul_eq_algebra_map_mul, map_sum,
        map_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hSumEq, e, comp_aeval_apply]
    refine congrArg (fun g : Fin 3 → R⸨X⸩ => aeval g H) (funext fun i => ?_)
    have hMulVecInv : (B.map (algebraMap R R⸨X⸩) *ᵥ (A.map (algebraMap R R⸨X⸩) *ᵥ X)) = X := by
      rw [mulVec_mulVec, ← Matrix.map_mul, hBA, Matrix.map_one _ (map_zero _) (map_one _),
        one_mulVec]
    have hi : aeval (A.map (algebraMap R R⸨X⸩) *ᵥ X) ((B.map C *ᵥ MvPolynomial.X) i) =
        (B.map (algebraMap R R⸨X⸩) *ᵥ (A.map (algebraMap R R⸨X⸩) *ᵥ X)) i := by
      simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, aeval_C, aeval_X]
    rw [hi, hMulVecInv]

theorem regular_coeff_algebra_gl_invariant (X : Fin 3 → R⸨X⸩) (M : GL (Fin 3) R) :
    regularSubalgebra3 (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = regularSubalgebra3 X := by
  ext y
  rw [mem_iff_regular_fraction, mem_iff_regular_fraction]
  constructor
  · intro hy
    have h := regular_differential_coeff_mul_vec (M⁻¹).1 M.1 (by simp) hy
    rwa [mulVec_mulVec, ← Matrix.map_mul, show (M⁻¹).1 * M.1 = 1 by simp,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] at h
  · exact regular_differential_coeff_mul_vec M.1 (M⁻¹).1 (by simp)

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.PlaneCoordinateAlgebra
