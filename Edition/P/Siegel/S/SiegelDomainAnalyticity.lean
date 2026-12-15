/- Reading edition
Proves analyticity closure lemmas for block, negated and summed matrix functions,
characterizes the Siegel domain by positive definite imaginary parts, and assembles
openness and analyticity of the symplectic action.
-/

import Mathlib
import P.Siegel.A.AnalyticGeometryInputStatements

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

variable {g : ℕ}

private lemma exists_sym_index2 (i j : Fin g) : ∃ p : archimedeanSum g, ∀ w : Point3 g, sym w i j = w p := by
  by_cases h : i ≤ j
  · exact ⟨⟨(i, j), h⟩, fun w => by simp [sym, h]⟩
  · exact ⟨⟨(j, i), le_of_not_ge h⟩, fun w => by simp [sym, h]⟩

private lemma isOpen_posDef_of_continuous {X : Type} [TopologicalSpace X] {n : Type} [Fintype n]
    (M : X → Matrix n n ℝ) (hM : Continuous M) (hS : ∀ x, (M x).IsHermitian) :
    IsOpen {x | (M x).PosDef} := by
  rw [isOpen_iff_mem_nhds]
  intro x0 hx0
  have hc : Continuous fun z : X × (n → ℝ) => z.2 ⬝ᵥ (M z.1 *ᵥ z.2) :=
    continuous_snd.dotProduct ((hM.comp continuous_fst).matrix_mulVec continuous_snd)
  have hEventuallyPosOnSphere : ∀ᶠ x in 𝓝 x0, ∀ y ∈ sphere (0 : n → ℝ) 1, 0 < y ⬝ᵥ (M x *ᵥ y) := by
    apply (isCompact_sphere (0 : n → ℝ) 1).eventually_forall_of_forall_eventually
    intro y hy
    have hy0 : y ≠ 0 := by
      rintro rfl
      simp at hy
    have hpos : 0 < y ⬝ᵥ (M x0 *ᵥ y) := by
      simpa using hx0.dotProduct_mulVec_pos hy0
    exact (hc.tendsto (x0, y)).eventually (lt_mem_nhds hpos)
  filter_upwards [hEventuallyPosOnSphere] with x hx
  refine PosDef.of_dotProduct_mulVec_pos (hS x) fun y hy => ?_
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hu : ‖y‖⁻¹ • y ∈ sphere (0 : n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h := hx _ hu
  rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h
  have hi : 0 < ‖y‖⁻¹ := inv_pos.mpr hn
  simp only [star_trivial]
  by_contra hq
  replace hq := not_lt.mp hq
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_pos hi hi).le hq]

private lemma analytic_fromBlocks {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {l m n o : Type} {A : E → Matrix n l 𝕜} {B : E → Matrix n m 𝕜}
    {C : E → Matrix o l 𝕜} {D : E → Matrix o m 𝕜} (hA : matrixAnalyticOn 𝕜 A s) (hB : matrixAnalyticOn 𝕜 B s)
    (hC : matrixAnalyticOn 𝕜 C s) (hD : matrixAnalyticOn 𝕜 D s) :
    matrixAnalyticOn 𝕜 (fun x => fromBlocks (A x) (B x) (C x) (D x)) s := by
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · simpa using hA i j
  · simpa using hB i j
  · simpa using hC i j
  · simpa using hD i j

private lemma analytic_neg {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A : E → Matrix m n 𝕜} (hA : matrixAnalyticOn 𝕜 A s) :
    matrixAnalyticOn 𝕜 (fun x => -A x) s := fun i j => fun x hx => (hA i j x hx).neg

private lemma analytic_add {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} {A B : E → Matrix m n 𝕜} (hA : matrixAnalyticOn 𝕜 A s)
    (hB : matrixAnalyticOn 𝕜 B s) : matrixAnalyticOn 𝕜 (fun x => A x + B x) s := fun i j =>
  fun x hx => (hA i j x hx).add (hB i j x hx)

private lemma analytic_const_matrix2 {𝕜 E : Type} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] {s : Set E} {m n : Type} (A : Matrix m n 𝕜) : matrixAnalyticOn 𝕜 (fun _ : E => A) s :=
  fun _ _ => analyticOnNhd_const

private lemma analytic_sym (s : Set (Point3 g)) : matrixAnalyticOn ℂ (fun v : Point3 g => sym v) s := by
  intro i j
  obtain ⟨p, hp⟩ := exists_sym_index2 (g := g) i j
  simp only [hp]
  exact (ContinuousLinearMap.proj (R := ℂ) p).analyticOnNhd s

private lemma analytic_re_im_sym (s : Set (Point3 g)) :
    matrixAnalyticOn ℝ (fun v : Point3 g => (sym v).map re) s ∧ matrixAnalyticOn ℝ (fun v : Point3 g => (sym v).map im) s := by
  constructor <;>
  · intro i j
    obtain ⟨p, hp⟩ := exists_sym_index2 (g := g) i j
    simp only [map_apply, hp]
    first
    | exact (reCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s
    | exact (imCLM.comp (ContinuousLinearMap.proj (R := ℝ) p)).analyticOnNhd s

private lemma mem_domain_iff_im_posDef (hJ2 : hLambdaBounds) (v : Point3 g) :
    v ∈ heightSubmodule g ↔ ((sym v).map im).PosDef := by
  have hs := ((hJ2 g).2.1 v).2
  exact ⟨fun h => h.2, fun h => ⟨hs, h⟩⟩

private lemma conj_map_ofReal (γ : SubFamily g) (b : MatrixFamily g ℝ) :
    (conjAction3 ℝ γ b).map ofReal = repMatrix ℂ γ * b.map ofReal * repMatrix ℂ γ⁻¹ := by
  have hMapOfReal : ∀ δ : SubFamily g, (repMatrix ℝ δ).map ofReal = repMatrix ℂ δ := fun δ => by
    ext i j
    simp [repMatrix]
  have hm : ∀ M N : MatrixFamily g ℝ, (M * N).map ofReal = M.map ofReal * N.map ofReal :=
    fun M N => Matrix.map_mul (f := ofRealHom)
  simp only [conjAction3, hm, hMapOfReal]

private lemma inv_mul_cast_eq_one (γ : SubFamily g) : repMatrix ℂ γ⁻¹ * repMatrix ℂ γ = 1 := by
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have h2 : repMatrix ℂ γ⁻¹ * repMatrix ℂ γ = ((γ⁻¹).1 * γ.1).map (Int.castRingHom ℂ) :=
    (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  rw [h2, h1]
  simp

theorem siegel_analyticity_proof : SiegelAnalyticityFromInputs := by
  intro indexSet hJ1 hJ2 g
  refine ⟨?_, ?_, fun γ => ⟨?_, fun v hWitness => ?_⟩⟩
  ·
    have hDomainEqPosDef : heightSubmodule g = {v : Point3 g | ((sym v).map im).PosDef} :=
      Set.ext fun v => mem_domain_iff_im_posDef hJ2 v
    rw [hDomainEqPosDef]
    refine isOpen_posDef_of_continuous _ ?_ fun v => ?_
    · refine continuous_pi fun i => continuous_pi fun j => ?_
      obtain ⟨p, hp⟩ := exists_sym_index2 (g := g) i j
      simp only [map_apply, hp]
      exact continuous_im.comp (continuous_apply p)
    · refine IsHermitian.ext fun i j => ?_
      simp only [star_trivial, map_apply]
      rw [((hJ2 g).2.1 v).2.apply i j]
  ·
    obtain ⟨hmul, -, hinv⟩ := indexSet ℝ (Point3 g) (heightSubmodule g)
    obtain ⟨hSymRegular, hImRegular⟩ := analytic_re_im_sym (g := g) (heightSubmodule g)
    have hY : matrixAnalyticOn ℝ (fun v : Point3 g => ((sym v).map im)⁻¹) (heightSubmodule g) :=
      (hinv _ _ hImRegular).2.2 fun v hWitness => ((mem_domain_iff_im_posDef hJ2 v).1 hWitness).det_pos.ne'
    have hXY := (hmul _ _ _ _ _ hSymRegular hY).1
    have hXYMul := (hmul _ _ _ _ _ hXY hSymRegular).1
    have hYX := (hmul _ _ _ _ _ hY hSymRegular).1
    exact analytic_fromBlocks hXY (analytic_neg (analytic_add hImRegular hXYMul)) hY (analytic_neg hYX)
  ·
    obtain ⟨hmul, -, hinv⟩ := indexSet ℂ (Point3 g) (heightSubmodule g)
    have hs := analytic_sym (g := g) (heightSubmodule g)
    have hden : matrixAnalyticOn ℂ (fun v : Point3 g => den γ.1 (sym v)) (heightSubmodule g) :=
      analytic_add (hmul _ _ _ _ _ (analytic_const_matrix2 _) hs).1 (analytic_const_matrix2 _)
    have hDenInvRegular : matrixAnalyticOn ℂ (fun v : Point3 g => (den γ.1 (sym v))⁻¹) (heightSubmodule g) :=
      (hinv _ _ hden).2.2 fun v hWitness => ((hJ2 g).2.2.2 γ v hWitness).1
    have hnum : matrixAnalyticOn ℂ (fun v : Point3 g =>
        (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * sym v + (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₁₂)
        (heightSubmodule g) :=
      analytic_add (hmul _ _ _ _ _ (analytic_const_matrix2 _) hs).1 (analytic_const_matrix2 _)
    have hact := (hmul _ _ _ _ _ hnum hDenInvRegular).1
    exact AnalyticOnNhd.pi fun p => hact p.1.1 p.1.2
  ·
    obtain ⟨hd, hmem, heq, -⟩ := (hJ2 g).2.2.2 γ v hWitness
    have hτ : sym v ∈ siegelProof g := hWitness
    have hτ' : sym (act5 γ v) ∈ siegelProof g := hmem
    have hcx := (hJ1 g _ hτ).1
    obtain ⟨hMapSpec, -, hinj⟩ := hJ1 g _ hτ'
    set P := fromRows (sym v) (1 : CoordinateFamily g)
    set P' := fromRows (sym (act5 γ v)) (1 : CoordinateFamily g)
    set d := den γ.1 (sym v)
    have hMulInv : d * d⁻¹ = 1 := mul_nonsing_inv d (isUnit_iff_ne_zero.mpr hd)
    have hP' : P' = repMatrix ℂ γ * P * d⁻¹ := by
      rw [heq, Matrix.mul_assoc, hMulInv, Matrix.mul_one]
    have hComplexStructureEigen : (conjAction3 ℝ γ (imagPartMatrix v)).map ofReal * P' = I • P' := by
      rw [conj_map_ofReal, hP']
      calc repMatrix ℂ γ * (imagPartMatrix v).map ofReal * repMatrix ℂ γ⁻¹ * (repMatrix ℂ γ * P * d⁻¹)
          = repMatrix ℂ γ * ((evalSup (sym v)).map ofReal * P) * d⁻¹ := by
            simp only [imagPartMatrix, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (repMatrix ℂ γ⁻¹), inv_mul_cast_eq_one, Matrix.one_mul]
        _ = I • (repMatrix ℂ γ * P * d⁻¹) := by
            rw [hcx, Matrix.mul_smul, Matrix.smul_mul]
    symm
    rw [← sub_eq_zero]
    apply hinj
    have hEigenI : (imagPartMatrix (act5 γ v)).map ofReal * P' = I • P' := hMapSpec
    rw [Matrix.map_sub, Matrix.sub_mul, hComplexStructureEigen, hEigenI, sub_self]
    exact fun a b => ofReal_sub a b

end Siegel2.AnalyticUniformization
