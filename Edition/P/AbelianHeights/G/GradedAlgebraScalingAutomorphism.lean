/- Reading edition
Constructs the algebra map scaling each degree d component by u^d, proves inverse
cancellation, and extends it to the fraction field to establish the graded scaling
automorphism statement.
-/

module
public import P.AbelianHeights.D.DerivationAndTensorAuxiliaries

public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open DirectSum

variable {k A : Type} [Field k] [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A)
  [GradedAlgebra 𝒜]

private noncomputable def gradingScaleHom (u : kˣ) : A →ₐ[k] A :=
  (toAlgebra k (fun d => 𝒜 d) (fun d => (u : k) ^ d • (𝒜 d).subtype)
      (by simp)
      (fun {i j} a b => by
        simp [pow_add, smul_smul, mul_comm])).comp
    (decomposeAlgEquiv 𝒜).toAlgHom

private theorem gradedScaling_homogeneous2 (u : kˣ) {d : ℕ} {a : A} (ha : a ∈ 𝒜 d) :
    gradingScaleHom 𝒜 u a = (u : k) ^ d • a := by
  simp only [gradingScaleHom, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom, Function.comp_apply,
    decomposeAlgEquiv_apply, decompose_of_mem 𝒜 ha, toAlgebra_apply]
  exact toSemiring_of (R := A) _ _ _ _ _

private theorem gradedScaling_inv_cancel (u : kˣ) (a : A) :
    gradingScaleHom 𝒜 u⁻¹ (gradingScaleHom 𝒜 u a) = a := by
  induction a using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous a =>
    rw [gradedScaling_homogeneous2 𝒜 u a.2, gradedScaling_homogeneous2 𝒜 u⁻¹ (Submodule.smul_mem _ _ a.2), smul_smul,
      ← mul_pow, Units.inv_mul, one_pow, one_smul]
  | add a b ha hb => simp [ha, hb]

theorem gradedScalingAutomorphism_holds : gradedScalingAutomorphism := by
  intro k A L _ _ _ _ _ _ _ 𝒜 _ t
  have hs : Function.Injective ((algebraMap A L).comp (gradingScaleHom 𝒜 t).toRingHom) :=
    (IsFractionRing.injective A L).comp (Function.LeftInverse.injective (gradedScaling_inv_cancel 𝒜 t))
  exact ⟨gradingScaleHom 𝒜 t, IsFractionRing.lift hs, fun d a ha => gradedScaling_homogeneous2 𝒜 t ha,
    fun a => IsFractionRing.lift_algebraMap hs a⟩

end ArithmeticCore.AbelianHeights2.LogChartPatching
