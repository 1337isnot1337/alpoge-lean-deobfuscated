/- Reading edition
Identifies the image of regular Kähler differentials under a frame derivation with the
space attached to the canonical divisor, by locally testing membership after dividing by
the derivative of a uniformizer.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

omit [IsCurveFunctionField k F] in
private theorem liftKaehler_smul_D (Φ : Frame k F) (q s : F) :
    Φ.D.liftKaehlerDifferential (q • KaehlerDifferential.D k F s) = q * Φ.D s := by
  rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]

private theorem liftKaehler_injective (hO : derivationUnique) (Φ : Frame k F) :
    Function.Injective Φ.D.liftKaehlerDifferential := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ω hω
  rw [← Module.forall_dual_apply_eq_zero_iff F ω]
  intro ψ
  have hD := hO k F Φ.D (ψ.compDer (KaehlerDifferential.D k F)) Φ.x Φ.hD
  have hψ : ψ = (ψ.compDer (KaehlerDifferential.D k F) Φ.x) • Φ.D.liftKaehlerDifferential := by
    apply LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation k F)
    intro s
    have hs := congrArg (fun d : Derivation k F F => d s) hD
    simp only [Derivation.smul_apply, smul_eq_mul] at hs
    rw [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, ← hs]
    rfl
  rw [hψ, LinearMap.smul_apply, hω, smul_zero]

private theorem deriv_div_deriv_uniformizer_mem (hE : ExistsDerivationOfNonconstant) (hO : derivationUnique) (hX : derivationLaurentCoeffs)
    (hC : orderConstZero) (Φ : Frame k F) (P : Place5 k F) {z : F} (hz : P.order3 z = 1) {s : F}
    (hs : s ∈ P.R) : Φ.D s / Φ.D z ∈ P.R := by
  have hDz := Φ.derivation_ne_zero_of_order_one3 hC hE hO P hz
  let a : Derivation ℤ F F := ((Φ.D z)⁻¹ • Φ.D).restrictScalars ℤ
  have ha : ∀ f, a f = Φ.D f / Φ.D z := fun f => by
    simp [a, div_eq_inv_mul]
  have hb : ∀ c : k, a (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
    intro c
    simp [ha]
  have h1 := (hX k F P z a 0 hz hb).1.mpr (by rw [ha, div_self hDz]; exact P.R.one_mem)
  simpa [ha] using h1 s hs

private theorem regular_differential_iff_derivative_ratio_mem (hE : ExistsDerivationOfNonconstant) (hO : derivationUnique) (hX : derivationLaurentCoeffs)
    (hC : orderConstZero) (hR : memRingIffUpperTail) (Φ : Frame k F) (P : Place5 k F) {z : F} (hz : P.order3 z = 1)
    (ω : Ω[F⁄k]) :
    ω ∈ AddSubmonoid.closure {η | ∃ r ∈ P.R, ∃ s ∈ P.R, η = r • KaehlerDifferential.D k F s} ↔
      Φ.D.liftKaehlerDifferential ω / Φ.D z ∈ P.R := by
  have hDz := Φ.derivation_ne_zero_of_order_one3 hC hE hO P hz
  constructor
  · intro h
    induction h using AddSubmonoid.closure_induction with
    | mem η hη =>
      obtain ⟨r, hr, s, hs, rfl⟩ := hη
      rw [liftKaehler_smul_D, mul_div_assoc]
      exact P.R.mul_mem _ _ hr (deriv_div_deriv_uniformizer_mem hE hO hX hC Φ P hz hs)
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, add_div]
      exact P.R.add_mem _ _ ha hb
  · intro h
    apply AddSubmonoid.subset_closure
    refine ⟨_, h, z, (hR k F P z).mpr (Or.inr (by omega)), ?_⟩
    apply liftKaehler_injective hO Φ
    rw [liftKaehler_smul_D, div_mul_cancel₀ _ hDz]

private theorem upperTail_canonical_iff_div_mem (hE : ExistsDerivationOfNonconstant) (hO : derivationUnique) (hK : canonicalOrderUniformizer) (hM : OrderMul)
    (hC : orderConstZero) (hR : memRingIffUpperTail) (Φ : Frame k F) (P : Place5 k F) {z : F} (hz : P.order3 z = 1)
    (f : F) : P.OrderAtLeast3 (-(Φ.K P)) f ↔ f / Φ.D z ∈ P.R := by
  have hDz := Φ.derivation_ne_zero_of_order_one3 hC hE hO P hz
  rw [hK k F Φ P z hz, neg_neg, hR k F P]
  by_cases hf : f = 0
  · simp [hf, Place5.OrderAtLeast3]
  · rw [P.upperTail_iff_of_ne_zero hf, P.upperTail_iff_of_ne_zero (div_ne_zero hf hDz), P.order_div9 hM hf hDz]
    omega

private theorem kaehler_image_eq_canonical_space (hE : ExistsDerivationOfNonconstant) (hO : derivationUnique) (hK : canonicalOrderUniformizer) (hX : derivationLaurentCoeffs)
    (hM : OrderMul) (hC : orderConstZero) (hR : memRingIffUpperTail) (hP : existsUniformizer) (Φ : Frame k F) :
    (regularDifferentials4 k F).map (Φ.D.liftKaehlerDifferential.restrictScalars k) = riemannRochSpace2 k Φ.K := by
  unfold regularDifferentials4 riemannRochSpace2
  rw [Submodule.map_span]
  congr 1
  ext f
  simp only [Set.mem_image, Set.mem_ofPred_eq, LinearMap.coe_restrictScalars]
  constructor
  · rintro ⟨ω, hω, rfl⟩ P
    have hz := P.order_uniformizer hP
    rw [upperTail_canonical_iff_div_mem hE hO hK hM hC hR Φ P hz]
    exact (regular_differential_iff_derivative_ratio_mem hE hO hX hC hR Φ P hz ω).mp (hω P)
  · intro hf
    refine ⟨f • KaehlerDifferential.D k F Φ.x, fun P => ?_, ?_⟩
    · have hz := P.order_uniformizer hP
      rw [regular_differential_iff_derivative_ratio_mem hE hO hX hC hR Φ P hz, liftKaehler_smul_D, Φ.hD, mul_one,
        ← upperTail_canonical_iff_div_mem hE hO hK hM hC hR Φ P hz]
      exact hf P
    · rw [liftKaehler_smul_D, Φ.hD, mul_one]

theorem regular_differentials_finrank_eq : GenusCanonicalStep := by
  intro hE hO hK _ _ hX hM _ hC hR hP k F _ _ _ _ Φ
  rw [← kaehler_image_eq_canonical_space hE hO hK hX hM hC hR hP Φ]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (Φ.D.liftKaehlerDifferential.restrictScalars k)
    (liftKaehler_injective hO Φ) (regularDifferentials4 k F)))

end ArithmeticCore.ValuedFunctionFields
