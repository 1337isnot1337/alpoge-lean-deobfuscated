/- Reading edition
Uses an integral basis and its trace dual to construct integral multiplication identities
showing that the different annihilates Kähler differentials over ℤ.
-/

import P.NumberFields.C.ConstantTaylorJetsAndDifferent

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField Module
open scoped nonZeroDivisors

section Dual
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι]
  (ω : Basis ι ℤ (𝓞 F))

private def rationalBasis : Basis ι ℚ F :=
  Basis.localizationLocalization ℚ ℤ⁰ F ω

private def traceDualBasis : Basis ι ℚ F :=
  (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (rationalBasis ω)

private theorem rational_basis_apply (j : ι) : rationalBasis ω j = ((ω j : 𝓞 F) : F) :=
  Basis.localizationLocalization_apply ℚ ℤ⁰ F ω j

private theorem trace_dual_mul_rational_basis (k j : ι) :
    Algebra.trace ℚ F (traceDualBasis ω k * rationalBasis ω j) = if j = k then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _

private theorem trace_dual_mul_eq_repr (k : ι) (z : F) :
    Algebra.trace ℚ F (traceDualBasis ω k * z) = (rationalBasis ω).repr z k := by
  have h : (Algebra.traceForm ℚ F) (traceDualBasis ω k) = (rationalBasis ω).coord k := by
    refine (rationalBasis ω).ext fun i => ?_
    rw [Algebra.traceForm_apply, trace_dual_mul_rational_basis, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply]
  have h' := LinearMap.congr_fun h z
  rwa [Algebra.traceForm_apply, Basis.coord_apply] at h'

private theorem trace_dual_mul_integral_eq_repr (k : ι) (a : 𝓞 F) :
    Algebra.trace ℚ F (traceDualBasis ω k * (a : F)) = (ω.repr a k : ℚ) := by
  rw [trace_dual_mul_eq_repr]
  simp [rationalBasis]

private theorem eq_sum_trace_smul_dual (y : F) :
    y = ∑ j, Algebra.trace ℚ F (y * rationalBasis ω j) • traceDualBasis ω j := by
  conv_lhs => rw [← (traceDualBasis ω).sum_repr y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [traceDualBasis, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]

private theorem sum_basis_mul_dual_eq_one : ∑ j, ((ω j : 𝓞 F) : F) * traceDualBasis ω j = 1 := by
  rw [(traceDualBasis ω).ext_elem_iff]
  intro i
  rw [traceDualBasis, LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul, Finset.sum_mul, map_sum,
    Algebra.trace_eq_matrix_trace (rationalBasis ω), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ← trace_dual_mul_eq_repr]
  simp only [rational_basis_apply, traceDualBasis]
  congr 1
  ring

private theorem mul_trace_dual_basis_eq_sum (x : 𝓞 F) (k : ι) :
    (x : F) * traceDualBasis ω k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * traceDualBasis ω j := by
  conv_lhs => rw [eq_sum_trace_smul_dual ω ((x : F) * traceDualBasis ω k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Algebra.trace ℚ F ((x : F) * traceDualBasis ω k * rationalBasis ω j) =
      (ω.repr (x * ω j) k : ℚ) := by
    rw [← trace_dual_mul_integral_eq_repr, rational_basis_apply]
    congr 1
    push_cast
    ring
  rw [h, Rat.smul_def, Rat.cast_intCast]

private theorem trace_dual_basis_mem_dual_one (k : ι) :
    traceDualBasis ω k ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
  refine ⟨ω.repr a k, ?_⟩
  rw [Algebra.traceForm_apply]
  have h := trace_dual_mul_integral_eq_repr ω k a
  simpa using h.symm

private theorem exists_integral_mul_trace_dual_of_different (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F)) (k : ι) :
    ∃ z : 𝓞 F, (z : F) = (δ : F) * traceDualBasis ω k := by
  have h1 : ((δ : 𝓞 F) : F) ∈
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) :=
    (FractionalIdeal.mem_coeIdeal _).mpr ⟨δ, hδ, rfl⟩
  rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)] at h1
  have h2 := FractionalIdeal.mul_mem_mul h1 (trace_dual_basis_mem_dual_one ω k)
  rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h2
  exact (FractionalIdeal.mem_one_iff _).mp h2

private theorem exists_integral_scaled_dual_family (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F)) :
    ∃ z : ι → 𝓞 F, ∑ k, ω k * z k = δ ∧
      ∀ x : 𝓞 F, ∀ k, x * z k = ∑ j, ω.repr (x * ω j) k • z j := by
  choose z hz using exists_integral_mul_trace_dual_of_different ω δ hδ
  have hz' : ∀ k, algebraMap (𝓞 F) F (z k) = algebraMap (𝓞 F) F δ * traceDualBasis ω k := hz
  refine ⟨z, ?_, fun x k => ?_⟩
  · apply RingOfIntegers.coe_injective
    have h : ∑ j, algebraMap (𝓞 F) F δ * (algebraMap (𝓞 F) F (ω j) * traceDualBasis ω j) =
        algebraMap (𝓞 F) F δ := by
      rw [← Finset.mul_sum]
      exact (congrArg (fun y : F => (δ : F) * y) (sum_basis_mul_dual_eq_one ω)).trans (mul_one _)
    rw [map_sum, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hz']
    ring
  · apply RingOfIntegers.coe_injective
    have h : algebraMap (𝓞 F) F δ * (algebraMap (𝓞 F) F x * traceDualBasis ω k) =
        ∑ j, algebraMap (𝓞 F) F δ * (((ω.repr (x * ω j) k : ℤ) : F) * traceDualBasis ω j) := by
      rw [← Finset.mul_sum]
      exact congrArg (fun y : F => (δ : F) * y) (mul_trace_dual_basis_eq_sum ω x k)
    rw [map_sum, map_mul, hz', mul_left_comm, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, hz', zsmul_eq_mul]
    ring

end Dual

theorem different_annihilates_differentials : DifferentAnnihilatesDifferentials := by
  intro F _ _ δ x hδ
  classical
  set ω := RingOfIntegers.basis F
  obtain ⟨z, hsum, hmul⟩ := exists_integral_scaled_dual_family ω δ hδ
  have hA : ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (x * z k) =
      x • ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (z k) + δ • KaehlerDifferential.D ℤ (𝓞 F) x := by
    rw [Finset.smul_sum, ← hsum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz]
    simp only [smul_add, smul_smul]
    rw [mul_comm (ω k) x]
  have hB : ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (x * z k) =
      x • ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (z k) := by
    simp only [hmul, map_sum, map_zsmul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∀ k, ω k • (ω.repr (x * ω j) k • KaehlerDifferential.D ℤ (𝓞 F) (z j)) =
        (ω.repr (x * ω j) k • ω k) • KaehlerDifferential.D ℤ (𝓞 F) (z j) := fun k => by
      rw [smul_assoc, smul_comm]
    rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_smul, ω.sum_repr, smul_smul]
  have h := hA.symm.trans hB
  simpa using h

end ArithmeticCore.NumberFields
