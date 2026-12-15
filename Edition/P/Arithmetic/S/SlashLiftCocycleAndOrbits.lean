/- Reading edition
Defines the automorphy denominator cτ + d, proves its cocycle law, and deduces that the
SL2(ℤ) action on functions of ℍ × ℂ is a right action used for point relations.
-/

module
public import P.Arithmetic.W.WeightedModularAlgebraGaloisCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.ExtendedVars.HasNormalizerImage.GaloisPointRelation

open ArithmeticResults UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm

def automorphyDenom (γ : SL(2, ℤ)) (τ : ℍ) : ℂ := ((γ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((γ 1 1 : ℤ) : ℂ)

lemma denom_eq_automorphyDenom (γ : SL(2, ℤ)) (τ : ℍ) :
    denom (γ : GL (Fin 2) ℝ) τ = automorphyDenom γ τ := by
  simp [automorphyDenom, ModularGroup.denom_apply]

lemma automorphyDenom_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : automorphyDenom γ τ ≠ 0 := by
  rw [← denom_eq_automorphyDenom]
  exact denom_ne_zero _ τ

lemma automorphyDenom_mul (α β : SL(2, ℤ)) (τ : ℍ) :
    automorphyDenom (α * β) τ = automorphyDenom α (β • τ) * automorphyDenom β τ := by
  have hβ := automorphyDenom_ne_zero β τ
  have hz : ((β • τ : ℍ) : ℂ) * automorphyDenom β τ = ((β 0 0 : ℤ) : ℂ) * τ + ((β 0 1 : ℤ) : ℂ) := by
    rw [coe_specialLinearGroup_apply]
    simp only [automorphyDenom] at hβ ⊢
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    exact div_mul_cancel₀ _ hβ
  simp only [automorphyDenom, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    Int.cast_add, Int.cast_mul] at hz ⊢
  linear_combination (-((α 1 0 : ℤ) : ℂ)) * hz

lemma slashLift_apply (γ : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) (x : ℍ × ℂ) :
    weightedSlashAction γ F x = F (γ • x.1, x.2 / automorphyDenom γ x.1) := rfl

lemma slashLift_one (F : ℍ × ℂ → ℂ) : weightedSlashAction 1 F = F := by
  funext x
  simp [slashLift_apply, automorphyDenom]

lemma slashLift_mul (α β : SL(2, ℤ)) (F : ℍ × ℂ → ℂ) :
    weightedSlashAction (α * β) F = weightedSlashAction β (weightedSlashAction α F) := by
  funext x
  simp only [slashLift_apply, mul_smul, automorphyDenom_mul, div_div, mul_comm]

end ArithmeticCore.ExtendedVars.HasNormalizerImage.GaloisPointRelation

namespace ArithmeticCore.ExtendedVars.HasNormalizerImage

open ArithmeticResults UpperHalfPlane Matrix CongruenceSubgroup GaloisPointRelation
open scoped MatrixGroups ModularForm

theorem galois_point_relation : GaloisPointRelation := by
  intro hHomog hIterRegular hInv hPhiExists N ι _ k g σ u hN hk hSpan hσ c₄ c₆ τ τ' μ μ' minConjHeight hxSpec
  have hstab : ∀ F ∈ weightedModularAlgebra k (fun i => g i), ∀ γ : SL(2, ℤ),
      weightedSlashAction γ F ∈ weightedModularAlgebra k (fun i => g i) ∧ (γ ∈ Gamma N → weightedSlashAction γ F = F) :=
    hIterRegular N ι k g hN hSpan
  let B := weightedModularAlgebra k (fun i => g i)
  let action : MulSemiringAction SL(2, ℤ) B :=
    { smul := fun γ b => ⟨weightedSlashAction γ⁻¹ b, (hstab b b.2 γ⁻¹).1⟩
      one_smul := fun b => Subtype.ext (by
        change weightedSlashAction 1⁻¹ (b : ℍ × ℂ → ℂ) = b
        rw [inv_one, slashLift_one])
      mul_smul := fun α β b => Subtype.ext (by
        change weightedSlashAction (α * β)⁻¹ (b : ℍ × ℂ → ℂ) = weightedSlashAction α⁻¹ (weightedSlashAction β⁻¹ b)
        rw [_root_.mul_inv_rev, slashLift_mul])
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl
      smul_one := fun _ => rfl
      smul_mul := fun _ _ _ => rfl }
  have : SMulCommClass SL(2, ℤ) ℂ B := ⟨fun _ _ _ => rfl⟩
  have : NeZero N := ⟨by omega⟩
  have hSmulCoe : ∀ (γ : SL(2, ℤ)) (b : B), ((γ • b : B) : ℍ × ℂ → ℂ) = weightedSlashAction γ⁻¹ b := fun _ _ => rfl
  obtain ⟨φ, hφ, hPhiAux, hPhiMain⟩ := hPhiExists N ι k g σ u τ μ hN hk hσ
  let ψ : B →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ : ℍ × ℂ => ℂ) (τ', μ')).comp B.val
  have hψ : ∀ b : B, ψ b = (b : ℍ × ℂ → ℂ) (τ', μ') := fun _ => rfl
  have hGammaFix : ∀ h ∈ Gamma N, ∀ b : B, h • b = b := fun h hh b =>
    Subtype.ext ((hstab b b.2 h⁻¹).2 (inv_mem hh))
  have hInvariantEq : ∀ b : B, (∀ γ : SL(2, ℤ), γ • b = b) → φ b = ψ b := by
    intro b hb
    have hfix : ∀ γ : SL(2, ℤ), weightedSlashAction γ (b : ℍ × ℂ → ℂ) = b := fun γ => by
      simpa [hSmulCoe] using congrArg Subtype.val (hb γ⁻¹)
    have hmem := hInv N ι k g hN b b.2 hfix
    let s : Set B := {weightedGenerator k (fun i => g i) (.inr 0), weightedGenerator k (fun i => g i) (.inr 1)}
    have hImage : B.val '' s = {weightLift2 4 ModularForm.E₄, weightLift2 6 ModularForm.E₆} := by
      simp [s, weightedGenerator, weightedGenerators]
    rw [← hImage, Algebra.adjoin_image] at hmem
    obtain ⟨c, hc, hcb⟩ := hmem
    have hcEqb : c = b := Subtype.val_injective hcb
    subst hcEqb
    have hle : Algebra.adjoin ℂ s ≤ AlgHom.equalizer φ ψ := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | rfl)
      · change φ _ = ψ _
        rw [hPhiAux, hψ, ← minConjHeight.2.1, hxSpec.2.1]
        simp [weightedGenerator, weightedGenerators, weightLift2]
      · change φ _ = ψ _
        rw [hPhiMain, hψ, ← minConjHeight.2.2, hxSpec.2.2]
        simp [weightedGenerator, weightedGenerators, weightLift2]
    exact hle hc
  obtain ⟨γ, hγ⟩ := hHomog SL(2, ℤ) (Gamma N) B φ ψ inferInstance hGammaFix hInvariantEq
  refine ⟨γ, fun i => ?_⟩
  have hGammaApp := hγ (γ⁻¹ • weightedGenerator k (fun i => g i) (.inl (u i)))
  rw [smul_inv_smul, hφ, hψ, hSmulCoe, inv_inv, slashLift_apply] at hGammaApp
  rw [hGammaApp]
  simp only [weightedGenerator, weightedGenerators, Sum.elim_inl, weightLift2, ModularForm.SL_slash_apply, hk]
  rw [show denom (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) τ' =
      automorphyDenom γ τ' from denom_eq_automorphyDenom γ τ', _root_.zpow_neg, zpow_natCast, div_pow,
    div_eq_mul_inv]
  ring

end ArithmeticCore.ExtendedVars.HasNormalizerImage
