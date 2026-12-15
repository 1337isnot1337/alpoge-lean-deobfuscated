/- Reading edition
Conjugates a derivation by a field automorphism compatible with a constant field
automorphism, and shows that such a twist keeps the frame derivative of the image
coordinate nonzero and preserves the cubic regularity space.
-/

import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.curve2.ValuedField2

open ArithmeticCore.ValuedFunctionFields

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F]

def conjugateDerivation2 (D : Derivation Ω F F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) : Derivation Ω F F where
  toFun f := τ (D (τ.symm f))
  map_add' a b := by simp
  map_smul' c f := by
    have hs : τ.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := by
      apply τ.injective; simp [hτ]
    simp only [Algebra.smul_def, map_mul, hs, RingHom.id_apply, Derivation.leibniz,
      Derivation.map_algebraMap]
    simp [hτ]
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [Derivation.leibniz, smul_eq_mul]

omit [IsCurveFunctionField Ω F] in
theorem conjugate_derivation_apply2 (D : Derivation Ω F F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) (f : F) :
    conjugateDerivation2 D σ τ hτ f = τ (D (τ.symm f)) := rfl

theorem automorphism_twist_frame_conditions (L : FunctionFieldInputs) (X : Frame Ω F) (σ : Ω ≃+* Ω) (τ : F ≃+* F)
    (hτ : ∀ c, τ (algebraMap Ω F c) = algebraMap Ω F (σ c)) :
    X.D (τ X.x) ≠ 0 ∧ ∀ q ∈ X.R 3 0, τ q * X.D (τ X.x) ^ 3 ∈ X.R 3 0 := by
  set d := X.D (τ X.x) with hd
  have hD' : conjugateDerivation2 X.D σ τ hτ (τ X.x) = 1 := by simp [conjugate_derivation_apply2, X.hD]
  have hExtend := L.valInv Ω F (conjugateDerivation2 X.D σ τ hτ) X.D (τ X.x) hD'
  have hDf : ∀ f, X.D f = d * τ (X.D (τ.symm f)) := fun f => by
    conv_lhs => rw [hExtend]
    rfl
  have hDNeZero : d ≠ 0 := by
    intro h0
    have := hDf X.x
    rw [X.hD, h0, zero_mul] at this
    exact one_ne_zero this
  refine ⟨hDNeZero, fun q hq => ?_⟩
  have hsymm : ∀ c, τ.symm (algebraMap Ω F c) = algebraMap Ω F (σ.symm c) := fun c => by
    apply τ.injective; simp [hτ]
  let φ : SemilinearFieldIso Ω F F := ⟨τ.symm, σ.symm, hsymm⟩
  have hE : ∀ (P : Place5 Ω F), ((3 : ℤ) • X.K + 0 : Divisor2 Ω F) P = 3 * X.K P := fun P => by
    simp
  have hq' := (L.spaceMono Ω F _ q).mp hq
  refine (L.spaceMono Ω F _ _).mpr fun P' => ?_
  rw [hE]
  by_cases hqZero8 : q = 0
  · rw [hqZero8, map_zero, zero_mul]; exact Or.inl rfl
  set P := P'.mapPlace φ
  have hValEq : ∀ g : F, P'.order3 (τ g) = P.order3 g := fun g => by
    have := (L.inertiaBase Ω F F φ P' (τ g)).1
    simpa [φ] using this.symm
  obtain ⟨z, hz⟩ := L.valNeZero Ω F P
  have hz' : P'.order3 (τ z) = 1 := by rw [hValEq, hz]
  obtain ⟨hDz, hKP⟩ := X.canonical_order_eq_neg_order_deriv L.valZero L.valMul2 L.valInv L.valSub2 P hz
  obtain ⟨-, hPointSpec7⟩ := X.canonical_order_eq_neg_order_deriv L.valZero L.valMul2 L.valInv L.valSub2 P' hz'
  have hDerivTau : X.D (τ z) = d * τ (X.D z) := by rw [hDf]; simp
  have hTauDzNe : τ (X.D z) ≠ 0 := by simpa using hDz
  have hTauNe : τ q ≠ 0 := by simpa using hqZero8
  have h1 : P'.order3 (X.D (τ z)) = P'.order3 d + P.order3 (X.D z) := by
    rw [hDerivTau, L.existence3 Ω F P' _ _ hDNeZero hTauDzNe, hValEq]
  have h2 : P'.order3 (τ q * d ^ 3) = P.order3 q + 3 * P'.order3 d := by
    rw [L.existence3 Ω F P' _ _ hTauNe (pow_ne_zero 3 hDNeZero), hValEq, P'.order_pow18 L.existence3 hDNeZero]
    push_cast; ring
  have h3 := ((hq' P).resolve_left hqZero8)
  rw [hE, hKP] at h3
  right
  rw [hPointSpec7, h1, h2]
  linarith

end ArithmeticCore.ValuedFunctionFields.curve2.ValuedField2
