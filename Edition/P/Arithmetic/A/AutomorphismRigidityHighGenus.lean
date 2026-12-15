/- Reading edition
Shows automorphisms act compatibly with frame derivatives and fix quadratic differentials
under a nondegenerate pairing, concluding that in genus at least three every automorphism
is trivial.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2

namespace AutomorphismRigidity

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_zero_eq_zero (P : Place5 k F) : P.order3 (0 : F) = 0 := by
  have hZeroPowAll : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    exact ⟨fun _ => trivial, fun _ => ⟨P.R.zero_mem, Ideal.zero_mem _⟩⟩
  have hn : P.idealOrder2 0 = 0 := by
    unfold Place5.idealOrder2
    rw [hZeroPowAll]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [Place5.order3, P.R.zero_mem, hn]

theorem uniformizer_ne_constant [IsCurveFunctionField k F] (hL : FunctionFieldInputs) (P : Place5 k F) {z : F}
    (hz : P.order3 z = 1) (c : k) : z ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, valuation_zero_eq_zero] at hz
    exact absurd hz (by norm_num)
  · rw [hL.valZero k F P c hc] at hz
    exact absurd hz (by norm_num)

theorem frame_deriv_uniformizer_ne_zero [IsCurveFunctionField k F] (hL : FunctionFieldInputs) (X : Frame k F) (P : Place5 k F)
    {z : F} (hz : P.order3 z = 1) : X.D z ≠ 0 := by
  intro h0
  obtain ⟨D', hD'⟩ := hL.valMul2 k F z (uniformizer_ne_constant hL P hz)
  have hD := hL.valInv k F D' X.D z hD'
  rw [h0, zero_smul] at hD
  have := X.hD
  rw [hD] at this
  simp at this

def conjugateDerivation3 (j : F ≃ₐ[k] F) (D : Derivation k F F) : Derivation k F F :=
  Derivation.mk' (j.toLinearMap ∘ₗ D.toLinearMap ∘ₗ j.symm.toLinearMap) fun a b => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply,
      Derivation.coeFn_coe, map_mul]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rfl

theorem conjugate_derivation_apply3 (j : F ≃ₐ[k] F) (D : Derivation k F F) (f : F) :
    conjugateDerivation3 j D f = j (D (j.symm f)) := rfl

theorem frame_deriv_automorphism_chain [IsCurveFunctionField k F] (hL : FunctionFieldInputs) (X : Frame k F) (j : F ≃ₐ[k] F) (f : F) :
    X.D (j f) = X.D (j X.x) * j (X.D f) := by
  have h1 : conjugateDerivation3 j X.D (j X.x) = 1 := by
    rw [conjugate_derivation_apply3, AlgEquiv.symm_apply_apply, X.hD, map_one]
  have hD := hL.valInv k F (conjugateDerivation3 j X.D) X.D (j X.x) h1
  conv_lhs => rw [hD]
  rw [Derivation.smul_apply, conjugate_derivation_apply3, AlgEquiv.symm_apply_apply, smul_eq_mul]

theorem frame_deriv_image_ne_zero [IsCurveFunctionField k F] (hL : FunctionFieldInputs) (X : Frame k F) (j : F ≃ₐ[k] F) :
    X.D (j X.x) ≠ 0 := by
  intro h0
  have h := frame_deriv_automorphism_chain hL X j (j.symm X.x)
  rw [AlgEquiv.apply_symm_apply, X.hD, h0, zero_mul] at h
  exact one_ne_zero h

theorem pullback_mem_quadratic_differentials [IsCurveFunctionField k F] (hL : FunctionFieldInputs) (X : Frame k F) (j : F ≃ₐ[k] F) {q : F}
    (hq : q ∈ X.R 2 0) : j q * X.D (j X.x) ^ 2 ∈ X.R 2 0 := by
  unfold Frame.R at hq ⊢
  rw [hL.spaceMono] at hq ⊢
  intro Q
  let ψ : SemilinearFieldIso k F F := ⟨j.symm.toRingEquiv, RingEquiv.refl k, fun c => by simp⟩
  set P := Q.mapPlace ψ
  have hSecondEq : ∀ g, Q.order3 g = P.order3 (j.symm g) := fun g =>
    ((hL.inertiaBase k F F ψ Q g).1).symm
  obtain ⟨z, hz⟩ := hL.valNeZero k F P
  have hz' : Q.order3 (j z) = 1 := by rw [hSecondEq, AlgEquiv.symm_apply_apply, hz]
  have hValSubQ := hL.valSub2 k F X Q (j z) hz'
  have hKP := hL.valSub2 k F X P z hz
  set c := X.D (j X.x)
  have hc0 : c ≠ 0 := frame_deriv_image_ne_zero hL X j
  set u := j.symm c with hu
  have hu0 : u ≠ 0 := by simpa [hu] using hc0
  have hDz := frame_deriv_uniformizer_ne_zero hL X P hz
  have hqP := hq P
  by_cases hqZero9 : q = 0
  · left
    simp [hqZero9]
  right
  have e1 : Q.order3 (X.D (j z)) = P.order3 u + P.order3 (X.D z) := by
    rw [frame_deriv_automorphism_chain hL X j z, hSecondEq, map_mul, AlgEquiv.symm_apply_apply,
      hL.existence3 k F P _ _ hu0 hDz]
  have e2 : Q.order3 (j q * c ^ 2) = P.order3 q + 2 * P.order3 u := by
    rw [hSecondEq, map_mul, map_pow, AlgEquiv.symm_apply_apply, pow_two,
      hL.existence3 k F P _ _ hqZero9 (mul_ne_zero hu0 hu0), hL.existence3 k F P _ _ hu0 hu0]
    ring
  rcases hqP with h | h
  · exact absurd h hqZero9
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, add_zero] at h ⊢
  rw [e2]
  rw [hKP] at h
  rw [hValSubQ, e1]
  linarith

theorem automorphism_fixes_quadratic_diff [IsCurveFunctionField k F] (hL : FunctionFieldInputs) (hP : DerivationLiftProperty) (X : Frame k F) (hV : IsPairingNondegenerate X)
    (j : F ≃ₐ[k] F) {q : F} (hq : q ∈ X.R 2 0) : j q * X.D (j X.x) ^ 2 = q := by
  obtain ⟨-, θ, hTheta, -, -, hlast⟩ := hP k F X
  have hq' := pullback_mem_quadratic_differentials hL X j hq
  have hθ : ∀ d : Derivation ℤ k k,
      θ d ⟨j q * X.D (j X.x) ^ 2, hq'⟩ = θ d ⟨q, hq⟩ := fun d =>
    hlast j.toRingEquiv (RingEquiv.refl k) (fun c => by simp) d d (fun c => rfl) ⟨q, hq⟩
      ⟨j q * X.D (j X.x) ^ 2, hq'⟩ rfl
  have hsub := Submodule.sub_mem _ hq' hq
  have h0 := hV _ hsub fun d a ha => by
    rw [hTheta d a ha ⟨_, hsub⟩]
    have : (⟨j q * X.D (j X.x) ^ 2 - q, hsub⟩ : X.R 2 0) =
        ⟨j q * X.D (j X.x) ^ 2, hq'⟩ - ⟨q, hq⟩ := rfl
    rw [this, map_sub, hθ, sub_self]
  exact sub_eq_zero.mp h0

end AutomorphismRigidity

open AutomorphismRigidity in
theorem trivial_automorphism_step_holds : TrivialAutomorphismStep := by
  intro hL hP k F _ _ _ _ X hg hV j
  have hDiscSqNeZero : X.D (j X.x) ^ 2 ≠ 0 := pow_ne_zero 2 (frame_deriv_image_ne_zero hL X j)
  have hgen := hL.weightAux k F X 2 (Or.inl ⟨rfl, hg⟩)
  have key : ∀ f ∈ IntermediateField.adjoin k
      {f : F | ∃ q ∈ X.R 2 0, ∃ q' ∈ X.R 2 0, q' ≠ 0 ∧ f = q / q'}, j f = f := fun f hf => by
    induction hf using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨q, hq, q', hq', -, rfl⟩ := hx
      rw [map_div₀, eq_div_of_mul_eq hDiscSqNeZero (automorphism_fixes_quadratic_diff hL hP X hV j hq),
        eq_div_of_mul_eq hDiscSqNeZero (automorphism_fixes_quadratic_diff hL hP X hV j hq'), div_div_div_cancel_right₀ hDiscSqNeZero]
    | algebraMap x => exact j.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  ext f
  rw [AlgEquiv.one_apply]
  exact key f (hgen ▸ IntermediateField.mem_top)

end ArithmeticCore.ValuedFunctionFields.curve2
