/- Reading edition
Proves products, adjugate entries and inverse entries of holomorphic matrix families are
holomorphic, then uses the Cayley coordinate to build a holomorphic chart for each
compatible locus.
-/

import Mathlib
import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria
import P.Siegel.C.CayleyChartsOnSiegelSpace
import P.Siegel.S.SubalgebraGradientModelAssembly
import P.Siegel.S.SliceCharacterizationOfWeakLoci
set_option autoImplicit false

noncomputable section
namespace Siegel2
open Matrix

private lemma differentiableAt_finset_prod2 {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (s : Finset ι) (f : ι → E → ℂ) (x : E) (h : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun w => ∏ i ∈ s, f i w) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma differentiableAt_det3 {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) :
    DifferentiableAt ℂ (fun w => (F w).det) x := by
  simp only [Matrix.det_apply]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  exact (differentiableAt_const _).mul
    (differentiableAt_finset_prod2 _ (fun i w => F w (σ i) i) x fun i _ => hF _ _)

private lemma differentiableAt_adjugate_entry {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w).adjugate i j) x := by
  simp only [Matrix.adjugate_apply]
  refine differentiableAt_det3 (fun w => (F w).updateRow j (Pi.single i 1)) x fun a b => ?_
  by_cases h : a = j
  · subst h
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne h]
    exact hF a b

private lemma differentiableAt_inv_entry {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype n] [DecidableEq n] (F : E → Matrix n n ℂ) (x : E)
    (hF : ∀ i j, DifferentiableAt ℂ (fun w => F w i j) x) (holomorphic_det2 : (F x).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (F w)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((differentiableAt_det3 F x hF).inv holomorphic_det2).mul (differentiableAt_adjugate_entry F x hF i j)

theorem exists_holomorphic_locus_chart : hHost := by
  intro g 𝔩 τ₀ hN
  have h₀ : τ₀ ∈ siegelProof g := hN.1
  obtain ⟨hTauSpec, hTauMem, hTauAux, hconv, ⟨O, hO, hdisc⟩, hLocalChart, -⟩ := cayley_chart_properties g τ₀ h₀
  obtain ⟨-, -, -, h7⟩ := subalgebra_gradient_models g τ₀ h₀
  obtain ⟨hSliceSpec, -, hrank, -⟩ := h7 𝔩 hN
  let b : Module.Basis (Fin (hFinMod 𝔩 τ₀)) ℂ (slice 𝔩 τ₀) := Module.finBasisOfFinrankEq ℂ _ hrank
  let E : (Fin (hFinMod 𝔩 τ₀) → ℂ) →ₗ[ℂ] CoordinateFamily g := (slice 𝔩 τ₀).subtype ∘ₗ b.equivFun.symm.toLinearMap
  let E' : (Fin (hFinMod 𝔩 τ₀) → ℂ) →L[ℂ] (Fin g → Fin g → ℂ) :=
    LinearMap.toContinuousLinearMap ((Matrix.ofLinearEquiv ℂ).symm.toLinearMap ∘ₗ E)
  have hEPrimeEq : ∀ w, E' w = E w := fun w => rfl
  have hEMem : ∀ w, E w ∈ slice 𝔩 τ₀ := fun w => (b.equivFun.symm w).2
  have hEInj : Function.Injective E := Subtype.val_injective.comp b.equivFun.symm.injective
  have hECont : Continuous E := E'.continuous
  have hESymm : ∀ w, (E w).IsSymm := fun w => ((hSliceSpec _).1 (hEMem w)).1
  have hEDiff : ∀ w (i j : Fin g), DifferentiableAt ℂ (fun w => E w i j) w := fun w i j =>
    differentiableAt_pi.1 (differentiableAt_pi.1 E'.differentiableAt i) j
  have hD : E ⁻¹' additional_joint_input_proof τ₀ = E ⁻¹' O := by
    ext w
    simp [hdisc, hESymm w]
  have hPreimageOpen : IsOpen (E ⁻¹' additional_joint_input_proof τ₀) := hD ▸ hECont.isOpen_preimage _ hO
  have hD0 : (0 : Fin (hFinMod 𝔩 τ₀) → ℂ) ∈ E ⁻¹' additional_joint_input_proof τ₀ := by
    show E 0 ∈ additional_joint_input_proof τ₀
    rw [map_zero, ← hTauAux]
    exact (hTauSpec τ₀ h₀).1
  have hdiff : ∀ w ∈ E ⁻¹' additional_joint_input_proof τ₀,
      DifferentiableAt ℂ (fun w (i j : Fin g) => sliceToPoint τ₀ (E w) i j) w := by
    intro w hw
    rw [differentiableAt_pi]
    intro i
    rw [differentiableAt_pi]
    intro j
    simp only [sliceToPoint, Matrix.add_apply]
    exact (differentiableAt_const _).add (differentiableAt_inv_entry
      (fun w => (τ₀ - conjugateTauMatrix τ₀)⁻¹ + E w) w (fun a c => (differentiableAt_const _).add (hEDiff w a c))
      (hTauMem (E w) hw).2.2 i j)
  have hDetNe : (τ₀ - conjugateTauMatrix τ₀).det ≠ 0 := by
    intro h
    have := (hTauMem (E 0) hD0).2.2
    rw [map_zero, add_zero, Matrix.det_nonsing_inv, h, Ring.inverse_zero] at this
    exact this rfl
  refine ⟨E ⁻¹' additional_joint_input_proof τ₀, fun w => sliceToPoint τ₀ (E w),
    ⟨hPreimageOpen, hconv.linear_preimage (E.restrictScalars ℝ), hD0, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show sliceToPoint τ₀ (E 0) = τ₀
    rw [map_zero, ← hTauAux]
    exact (hTauSpec τ₀ h₀).2
  · exact fun w hw => (hdiff w hw).differentiableWithinAt
  · ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hu := hTauMem (E w) hw
      exact (mem_locus_iff_coordinate_mem_slice g 𝔩 τ₀ hN _ hu.1).2 (by rw [hu.2.1]; exact hEMem w)
    · intro hτ
      have hTauMem2 : τ ∈ siegelProof g := hτ.1
      have hCoMem := (mem_locus_iff_coordinate_mem_slice g 𝔩 τ₀ hN τ hTauMem2).1 hτ
      have hE : E (b.equivFun ⟨co τ₀ τ, hCoMem⟩) = co τ₀ τ := by simp [E]
      refine ⟨b.equivFun ⟨co τ₀ τ, hCoMem⟩, ?_, ?_⟩
      · show E _ ∈ additional_joint_input_proof τ₀
        rw [hE]
        exact (hTauSpec τ hTauMem2).1
      · show sliceToPoint τ₀ (E _) = τ
        rw [hE]
        exact (hTauSpec τ hTauMem2).2
  · obtain ⟨F, hF⟩ := E.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hEInj)
    refine ⟨fun τ => F (co τ₀ τ), (LinearMap.continuous_of_finiteDimensional F).comp_continuousOn hLocalChart,
      fun w hw => ?_⟩
    show F (co τ₀ (sliceToPoint τ₀ (E w))) = w
    rw [(hTauMem (E w) hw).2.1]
    exact LinearMap.congr_fun hF w
  · let ψ : (Fin g → Fin g → ℂ) → (Fin g → Fin g → ℂ) := fun X i j =>
      ((Matrix.of X - conjugateTauMatrix τ₀)⁻¹ - (τ₀ - conjugateTauMatrix τ₀)⁻¹) i j
    have hE0Eq : (fun (i j : Fin g) => sliceToPoint τ₀ (E 0) i j) = τ₀ := by
      rw [map_zero, ← hTauAux, (hTauSpec τ₀ h₀).2]
    have hPsiDiff : DifferentiableAt ℂ ψ (fun (i j : Fin g) => sliceToPoint τ₀ (E 0) i j) := by
      rw [differentiableAt_pi]
      intro i
      rw [differentiableAt_pi]
      intro j
      simp only [ψ, Matrix.sub_apply]
      refine DifferentiableAt.sub ?_ (differentiableAt_const _)
      refine differentiableAt_inv_entry (fun X => Matrix.of X - conjugateTauMatrix τ₀) _ (fun a c => ?_) ?_ i j
      · simp only [Matrix.sub_apply, Matrix.of_apply]
        exact DifferentiableAt.sub (by fun_prop) (differentiableAt_const _)
      · rw [hE0Eq]
        exact hDetNe
    have hcomp : ψ ∘ (fun w (i j : Fin g) => sliceToPoint τ₀ (E w) i j) =ᶠ[nhds 0] E' := by
      filter_upwards [hPreimageOpen.mem_nhds hD0] with w hw
      show (co τ₀ (sliceToPoint τ₀ (E w)) : Fin g → Fin g → ℂ) = E w
      rw [(hTauMem (E w) hw).2.1]
    have key : (fderiv ℂ ψ (fun (i j : Fin g) => sliceToPoint τ₀ (E 0) i j)).comp
        (fderiv ℂ (fun w (i j : Fin g) => sliceToPoint τ₀ (E w) i j) 0) = E' := by
      rw [← fderiv_comp 0 hPsiDiff (hdiff 0 hD0), hcomp.fderiv_eq, E'.fderiv]
    intro v v' h
    have := congrArg (fderiv ℂ ψ (fun (i j : Fin g) => sliceToPoint τ₀ (E 0) i j)) h
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, key] at this
    exact hEInj this

end Siegel2
