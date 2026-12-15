/- Reading edition
Studies a finite Weil-type action on functions of vectors modulo p, proves linearity and
slash compatibility, and shows transformation laws for T and S imply invariance under all
of SL2(ℤ).
-/

module
public import P.Arithmetic.T.ThetaComponentTransformationStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.HasNormalizerImage

open ArithmeticResults Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace ThetaModularity

variable {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)

theorem tensor_action_one4 (φ : (Fin 3 → ZMod p) → ℂ) : tensorAction ρ 1 φ = φ := by
  funext x
  simp only [tensorAction, map_one, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp [← funext_iff, Finset.sum_ite_eq]

theorem action_smul (g : SL(2, ZMod p)) (c : ℂ) (φ : (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) : tensorAction ρ g (fun y => c * φ y) x = c * tensorAction ρ g φ x := by
  simp only [tensorAction, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem action_zero2 (g : SL(2, ZMod p)) : tensorAction ρ g (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [tensorAction]

theorem slash_action_smul (k : ℤ) (F : (Fin 3 → ZMod p) → ℍ → ℂ) (g : SL(2, ZMod p)) (c : ℂ)
    (γ : SL(2, ℤ)) (x : Fin 3 → ZMod p) (τ : ℍ) :
    ((fun τ => c * tensorAction ρ g (fun y => F y τ) x) ∣[k] γ) τ =
      c * tensorAction ρ g (fun y => (F y ∣[k] γ) τ) x := by
  simp only [ModularForm.SL_slash_apply, tensorAction, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

def transformsBy (k : ℤ) (F : (Fin 3 → ZMod p) → ℍ → ℂ) (c : ℂ) (γ : SL(2, ℤ)) : Prop :=
  ∀ x τ, (F x ∣[k] γ) τ =
    c * tensorAction ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x

theorem transformsBy.mul (hm : TensorActionMultiplicative) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {c d : ℂ}
    {γ δ : SL(2, ℤ)} (hγ : transformsBy ρ k F c γ) (hδ : transformsBy ρ k F d δ) : transformsBy ρ k F (c * d) (γ * δ) := by
  intro x τ
  have hSlashGamma : F x ∣[k] γ = fun τ =>
      c * tensorAction ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x :=
    funext (hγ x)
  rw [SlashAction.slash_mul, hSlashGamma, slash_action_smul]
  simp only [hδ _ τ, action_smul, map_mul, hm p ρ]
  ring

theorem transformsBy.inv2 (hm : TensorActionMultiplicative) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {γ : SL(2, ℤ)}
    (hγ : transformsBy ρ k F 1 γ) : transformsBy ρ k F 1 γ⁻¹ := by
  intro x τ
  have hSlashSInv : ∀ y, F y τ = tensorAction ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun z => (F z ∣[k] γ⁻¹) τ) y := by
    intro y
    have hSlashGamma : F y ∣[k] γ = fun τ =>
        1 * tensorAction ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun z => F z τ) y :=
      funext (hγ y)
    have h1 : F y = (F y ∣[k] γ) ∣[k] γ⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [congrFun h1 τ, hSlashGamma, slash_action_smul, one_mul]
  rw [one_mul, show (fun y => F y τ) = tensorAction ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun z => (F z ∣[k] γ⁻¹) τ) from funext hSlashSInv, ← hm p ρ, ← map_mul, inv_mul_cancel, map_one,
    tensor_action_one4]

theorem st_cube_eq_s_sq : ModularGroup.S * ModularGroup.T * (ModularGroup.S * ModularGroup.T) *
    (ModularGroup.S * ModularGroup.T) = ModularGroup.S * ModularGroup.S := by
  decide

theorem s_pow_four_eq_one : ModularGroup.S * ModularGroup.S * (ModularGroup.S * ModularGroup.S) = 1 := by
  decide

theorem multiplier_eq_one (hm : TensorActionMultiplicative) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {C : ℂ}
    (hNonzero : ∃ x τ, F x τ ≠ 0) (hT : transformsBy ρ k F 1 ModularGroup.T) (hS : transformsBy ρ k F C ModularGroup.S) :
    C = 1 := by
  obtain ⟨x₀, τ₀, h₀⟩ := hNonzero
  have hST := hS.mul ρ hm hT
  have h3 := (hST.mul ρ hm hST).mul ρ hm hST
  rw [st_cube_eq_s_sq] at h3
  have h2 := hS.mul ρ hm hS
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (ModularGroup.S * ModularGroup.S)
    with hg
  have hinv : ∀ φ, tensorAction ρ g (tensorAction ρ g φ) = φ := by
    intro φ
    rw [← hm p ρ, hg, ← map_mul, s_pow_four_eq_one, map_one, tensor_action_one4]
  obtain ⟨x, hx⟩ : ∃ x, tensorAction ρ g (fun y => F y τ₀) x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have e := hinv (fun y => F y τ₀)
    rw [funext hcon, action_zero2] at e
    exact h₀ (congrFun e x₀).symm
  have e : C * 1 * (C * 1) * (C * 1) = C * C := mul_right_cancel₀ hx ((h3 x τ₀).symm.trans (h2 x τ₀))
  have hCubic : C ^ 2 * (C - 1) = 0 := by linear_combination e
  rcases mul_eq_zero.1 hCubic with h | h
  · have hC : C = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h
    have hSlashS : F x₀ ∣[k] ModularGroup.S = 0 := funext fun τ => by rw [hS, hC, zero_mul]; rfl
    have hSlashSInv : F x₀ = (F x₀ ∣[k] ModularGroup.S) ∣[k] ModularGroup.S⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [hSlashS, SlashAction.zero_slash] at hSlashSInv
    exact absurd (congrFun hSlashSInv τ₀) h₀
  · exact sub_eq_zero.1 h

end ThetaModularity

open ThetaModularity in
theorem invariance_of_generators (h : TensorActionMultiplicative) : ThetaModularity := by
  intro p _ k ρ F C hNonzero hT hS γ x τ
  have hTransformT : transformsBy ρ k F 1 ModularGroup.T := fun x τ => by rw [hT, one_mul]
  have hTransformS : transformsBy ρ k F C ModularGroup.S := hS
  obtain rfl := multiplier_eq_one ρ h hNonzero hTransformT hTransformS
  have hTransformAll : ∀ γ : SL(2, ℤ), transformsBy ρ k F 1 γ := by
    intro γ
    have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      simp [SpecialLinearGroup.SL2Z_generators]
    induction hmem using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact hTransformS
      · exact hTransformT
    | one =>
      intro x τ
      simp [tensor_action_one4]
    | mul g g' _ _ hg hg' =>
      have hMul := hg.mul ρ h hg'
      rwa [one_mul] at hMul
    | inv g _ hg => exact hg.inv2 ρ h
  rw [hTransformAll γ x τ, one_mul]

end ArithmeticCore.ExtendedVars.HasNormalizerImage
