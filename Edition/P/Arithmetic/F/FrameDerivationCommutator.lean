/- Reading edition
Defines the commutator of the frame derivation with a lifted derivation as a derivation
over the base, computes it explicitly, and shows twisted cubic differential spaces are
stable.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.curve2.LabelSymmetryViaExponential

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

noncomputable def commutatorDerivation (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : ExtendsDerivation d a) : Derivation Ω F F :=
  Derivation.mk'
    { toFun := fun f => X.D (a f) - a (X.D f)
      map_add' := fun f g => by simp only [map_add]; ring
      map_smul' := fun c f => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        simp only [Derivation.leibniz, smul_eq_mul, map_add, ha c, Derivation.map_algebraMap,
          mul_zero, add_zero]
        ring }
    fun f g => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Derivation.leibniz, smul_eq_mul, map_add]
      ring

theorem frame_derivation_commute (hL : FunctionFieldInputs) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : ExtendsDerivation d a) (f : F) : X.D (a f) = a (X.D f) + X.D (a X.x) * X.D f := by
  have h := hL.valInv Ω F X.D (commutatorDerivation X ha) X.x X.hD
  have hf := congrArg (fun δ : Derivation Ω F F => δ f) h
  simp only [Derivation.smul_apply, smul_eq_mul] at hf
  change X.D (a f) - a (X.D f) = (X.D (a X.x) - a (X.D X.x)) * X.D f at hf
  rw [X.hD, Derivation.map_one_eq_zero, sub_zero] at hf
  linear_combination hf

theorem cubic_space_stable_under_twist (hL : FunctionFieldInputs) (X : Frame Ω F) {d : Derivation ℤ Ω Ω} {a : Derivation ℤ F F}
    (ha : ExtendsDerivation d a) (hBaseVal : ∀ P : Place5 Ω F, P.OrderAtLeast3 0 (a P.uniformizer5)) {q : F} (hq : q ∈ X.R 3 0) :
    a q + 3 * q * X.D (a X.x) ∈ X.R 3 0 := by
  have hM := hL.existence3
  unfold Frame.R at hq ⊢
  rw [hL.spaceMono] at hq ⊢
  intro P
  have hqP := hq P
  simp only [Finsupp.smul_apply, add_zero, smul_eq_mul] at hqP ⊢
  have hz : P.order3 P.uniformizer5 = 1 := P.order_uniformizer hL.valNeZero
  obtain ⟨hw, hK⟩ := X.canonical_order_eq_neg_order_deriv hL.valZero hL.valMul2 hL.valInv hL.valSub2 P hz
  have hDiffMem := frame_derivation_commute hL X ha P.uniformizer5
  have hValMem : a P.uniformizer5 ∈ P.R := (hL.hMemIff Ω F P _).mpr (hBaseVal P)
  rw [hK] at hqP ⊢
  set z := P.uniformizer5
  set w := X.D z
  have hQuotMem : q / w ^ 3 ∈ P.R := by
    rw [hL.hMemIff]
    rcases hqP with h0 | h0
    · left; rw [h0, zero_div]
    · by_cases hqNe21 : q = 0
      · left; rw [hqNe21, zero_div]
      · right
        rw [P.order_div9 hM hqNe21 (pow_ne_zero 3 hw), P.order_pow18 hM hw]
        push_cast
        linarith
  set h := q / w ^ 3 with hh
  have hqEq : q = w ^ 3 * h := by rw [hh]; field_simp
  have hDerivMem := ((hL.latticeFrame Ω F P z a d hz ha).1).mpr hValMem
  let e : Derivation ℤ F F := w⁻¹ • X.D.restrictScalars ℤ
  have he : ∀ f, e f = w⁻¹ * X.D f := fun f => rfl
  have he0 : ∀ c : Ω, e (algebraMap Ω F c) = algebraMap Ω F ((0 : Derivation ℤ Ω Ω) c) := by
    intro c
    rw [he, Derivation.map_algebraMap, mul_zero, Derivation.zero_apply, map_zero]
  have hFrameImp := ((hL.latticeFrame Ω F P z e 0 hz he0).1).mpr
    (by rw [he, inv_mul_cancel₀ hw]; exact P.R.one_mem)
  have hSumMem : a h + 3 * h * e (a z) ∈ P.R := by
    refine add_mem (hDerivMem h hQuotMem) (mul_mem (mul_mem ?_ hQuotMem) (hFrameImp _ hValMem))
    rw [show (3 : F) = 1 + 1 + 1 by norm_num]
    exact add_mem (add_mem P.R.one_mem P.R.one_mem) P.R.one_mem
  have heq : a q + 3 * q * X.D (a X.x) = w ^ 3 * (a h + 3 * h * e (a z)) := by
    rw [he, hDiffMem, hqEq, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  rw [heq, show -(3 * -P.order3 w) = 3 * P.order3 w + 0 by ring]
  refine P.bounded_mul67 hM ?_ ((hL.hMemIff Ω F P _).mp hSumMem)
  right
  rw [P.order_pow18 hM hw]
  push_cast
  rfl

end ArithmeticCore.ValuedFunctionFields.curve2.LabelSymmetryViaExponential
