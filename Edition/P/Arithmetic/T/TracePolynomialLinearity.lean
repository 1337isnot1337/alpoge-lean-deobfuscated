/- Reading edition
Shows that the polynomial representing the trace of an integral element down to the
parameter field is unique, additive, linear over polynomials and scalars, degree bounded,
and expands over multinomial powers.
-/

module
public import P.Arithmetic.F.FrameIntegralityAndDegreeBounds
public import P.Arithmetic.F.FramePolynomialRecoveryAndTrace

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace Frame

variable {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}

private theorem mem_simple_field_of_mem_adjoin {a : K} (ha : a ∈ Algebra.adjoin F {η.T}) : a ∈ F⟮η.T⟯ :=
  algebra_adjoin_le_adjoin F {η.T} ha

private theorem IsIntegralOverParameter.trace {u : K} (hu : η.IsIntegralOverParameter u) :
    η.IsIntegralOverParameter (Algebra.trace F⟮η.T⟯ K u : K) :=
  isIntegral_trace3 (η := η) (Algebra.adjoin F {η.T}).toSubring (fun _ ha => mem_simple_field_of_mem_adjoin ha) hu

private theorem aeval_eq_coe_aeval_gen (Q : F[X]) : aeval η.T Q = (aeval (AdjoinSimple.gen F η.T) Q : K) :=
  (AdjoinSimple.coe_aeval_gen_apply F η.T Q).symm

theorem IsIntegralOverParameter.trace_eq_aeval_trace_poly {u : K} (hu : η.IsIntegralOverParameter u) :
    Algebra.trace F⟮η.T⟯ K u = aeval (AdjoinSimple.gen F η.T) (η.tracePoly u) := by

  exact (aeval_polynomial_representative hu.trace).symm

theorem tracePoly_eq_of_trace_eq {u : K} {Q : F[X]}
    (h : Algebra.trace F⟮η.T⟯ K u = aeval (AdjoinSimple.gen F η.T) Q) : η.tracePoly u = Q := by

  rw [tracePoly, h, asUnivariate_aeval]

theorem HasPoleBound2.tracePoly_natDegree_le {D : ℕ} {u : K} (hu : η.HasPoleBound2 D u) :
    (η.tracePoly u).natDegree ≤ D := by

  refine nat_degree_le_of_has_pole_bound (η := η) ⟨?_, ?_⟩
  · rw [aeval_eq_coe_aeval_gen, ← hu.1.trace_eq_aeval_trace_poly]; exact hu.1.trace
  rw [aeval_eq_coe_aeval_gen, ← hu.1.trace_eq_aeval_trace_poly]
  have hT : ((AdjoinSimple.gen F η.T ^ D)⁻¹ : F⟮η.T⟯) • u = u / η.T ^ D := by
    rw [Algebra.smul_def, map_inv₀, map_pow, AdjoinSimple.algebraMap_gen, div_eq_inv_mul]
  have hA : ∀ a ∈ (Algebra.adjoin F {η.T⁻¹}).toSubring, a ∈ F⟮η.T⟯ := fun _ ha =>
    Algebra.adjoin_le (S := F⟮η.T⟯.toSubalgebra)
      (Set.singleton_subset_iff.2 (F⟮η.T⟯.inv_mem (mem_adjoin_simple_self F η.T))) ha
  have h := isIntegral_trace3 _ hA (u := u / η.T ^ D) hu.2
  rw [← hT, map_smul, smul_eq_mul, IntermediateField.coe_mul] at h
  rwa [div_eq_inv_mul, ← AdjoinSimple.algebraMap_gen F η.T, ← map_pow, ← map_inv₀]

theorem tracePoly_add {u w : K} (hu : η.IsIntegralOverParameter u) (hw : η.IsIntegralOverParameter w) :
    η.tracePoly (u + w) = η.tracePoly u + η.tracePoly w := by

  apply tracePoly_eq_of_trace_eq
  rw [map_add, hu.trace_eq_aeval_trace_poly, hw.trace_eq_aeval_trace_poly, map_add]

theorem tracePoly_aeval_mul {u : K} (hu : η.IsIntegralOverParameter u) (Q : F[X]) :
    η.tracePoly (aeval η.T Q * u) = Q * η.tracePoly u := by

  apply tracePoly_eq_of_trace_eq
  rw [aeval_eq_coe_aeval_gen, ← IntermediateField.algebraMap_apply, ← Algebra.smul_def, map_smul, hu.trace_eq_aeval_trace_poly, smul_eq_mul, map_mul]

theorem tracePoly_smul {u : K} (hu : η.IsIntegralOverParameter u) (c : F) : η.tracePoly (c • u) = c • η.tracePoly u := by

  have h : c • u = aeval η.T (C c) * u := by rw [aeval_C, Algebra.smul_def]
  rw [h, tracePoly_aeval_mul hu, smul_eq_C_mul]

theorem tracePoly_sum {ι : Type*} (s : Finset ι) (c : ι → F) {u : ι → K} (hu : ∀ i ∈ s, η.IsIntegralOverParameter (u i)) :
    η.tracePoly (∑ i ∈ s, c i • u i) = ∑ i ∈ s, c i • η.tracePoly (u i) := by

  apply tracePoly_eq_of_trace_eq
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.map_smul_of_tower, (hu i hi).trace_eq_aeval_trace_poly, map_smul]

theorem tracePoly_mul_sum_pow {m : ℕ} (c : Fin m → F) {u : Fin m → K} (hu : ∀ a, η.IsIntegralOverParameter (u a)) {w : K}
    (hw : η.IsIntegralOverParameter w) (j : ℕ) :
    η.tracePoly (w * (∑ a, c a • u a) ^ j) =
      ∑ τ : Fin j → Fin m, (∏ i, c (τ i)) •
        η.tracePoly (w * ∏ a, u a ^ (Finset.univ.filter fun i => τ i = a).card) := by

  classical
  have h : w * (∑ a, c a • u a) ^ j = ∑ τ : Fin j → Fin m, (∏ i, c (τ i)) •
      (w * ∏ a, u a ^ (Finset.univ.filter fun i => τ i = a).card) := by
    rw [Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp_rw [Finset.prod_smul, ← Finset.prod_const, Finset.prod_fiberwise' Finset.univ τ u]
    rw [mul_smul_comm]
  rw [h, tracePoly_sum]
  intro τ _
  exact hw.mul (IsIntegral.prod _ fun a _ => (hu a).pow _)

end Frame

end ArithmeticCore.FrobeniusProjectiveFiltration
