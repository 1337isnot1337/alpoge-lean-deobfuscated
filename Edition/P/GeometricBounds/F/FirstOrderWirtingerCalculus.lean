/- Reading edition
Splits real derivatives into complex linear and conjugate linear parts and proves
coordinate formulas, differentiation rules, norm bounds, and a criterion for complex
differentiability.
-/

import P.GeometricBounds.W.WeightedExtensionProofDependencies

noncomputable section

namespace ArithmeticCore.MilnorWood2.TensorValuationExtension

open Hyperbolic2 (leviFormCalculus holomorphicMeanValueAndMontel weakHormanderBasicEstimate weylLemmaDbar)

namespace first_order_complex_calculus

open Hyperbolic2 Complex
open scoped ComplexConjugate ContDiff

section Linear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def complexLinearPart (L : E →L[ℝ] ℂ) (v : E) : ℂ := (L v - I * L (I • v)) / 2

def conjugateLinearPart (L : E →L[ℝ] ℂ) (v : E) : ℂ := (L v + I * L (I • v)) / 2

theorem complex_smul_eq_re_add_im (c : ℂ) (v : E) : c • v = c.re • v + c.im • (I • v) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

theorem real_linear_map_complex_smul (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) :
    L (c • v) = c.re * L v + c.im * L (I • v) := by
  rw [complex_smul_eq_re_add_im, map_add, L.map_smul, L.map_smul, Complex.real_smul, Complex.real_smul]

theorem real_linear_map_I_smul (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) :
    L (I • c • v) = c.re * L (I • v) - c.im * L v := by
  rw [smul_comm I c v, real_linear_map_complex_smul, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  ring

theorem linear_part_smul (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) : complexLinearPart L (c • v) = c * complexLinearPart L v := by
  unfold complexLinearPart
  rw [real_linear_map_I_smul, real_linear_map_complex_smul]
  have hc : c = c.re + c.im * I := (Complex.re_add_im c).symm
  linear_combination (-((L v - I * L (I • v)) / 2)) * hc + (c.im * L (I • v) / 2) * I_sq

theorem antilinear_part_smul (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) : conjugateLinearPart L (c • v) = conj c * conjugateLinearPart L v := by
  unfold conjugateLinearPart
  rw [real_linear_map_I_smul, real_linear_map_complex_smul]
  have hc : conj c = c.re - c.im * I := by apply Complex.ext <;> simp
  linear_combination (-((L v + I * L (I • v)) / 2)) * hc + (c.im * L (I • v) / 2) * I_sq

theorem linear_part_sum {ι : Type} (s : Finset ι) (L : E →L[ℝ] ℂ) (w : ι → E) :
    complexLinearPart L (∑ i ∈ s, w i) = ∑ i ∈ s, complexLinearPart L (w i) := by
  unfold complexLinearPart
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]

theorem antilinear_part_sum {ι : Type} (s : Finset ι) (L : E →L[ℝ] ℂ) (w : ι → E) :
    conjugateLinearPart L (∑ i ∈ s, w i) = ∑ i ∈ s, conjugateLinearPart L (w i) := by
  unfold conjugateLinearPart
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]

theorem fderiv_ofReal_comp (f : E → ℝ) (y : E) :
    fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) := by
  by_cases hf : DifferentiableAt ℝ f y
  · have h := (ofRealCLM.hasFDerivAt (x := f y)).comp y hf.hasFDerivAt
    have e : (⇑ofRealCLM ∘ f) = fun z => (f z : ℂ) := by funext z; simp
    rw [e] at h
    exact h.fderiv
  · have h : ¬ DifferentiableAt ℝ (fun z => (f z : ℂ)) y := by
      intro h'
      apply hf
      have h2 := reCLM.differentiableAt.comp y h'
      have e : (⇑reCLM ∘ fun z => (f z : ℂ)) = f := by funext z; simp
      rwa [e] at h2
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hf,
      ContinuousLinearMap.comp_zero]

end Linear

variable {n : ℕ}

theorem eq_sum_smul_basis (v : ComplexVec n) : v = ∑ j, v j • restrictToVar j := by
  ext k
  simp [restrictToVar, Pi.single_apply]

theorem wirtinger_derivatives_eq_coord_sum (g : ComplexVec n → ℂ) (y v : ComplexVec n) :
    exists_conjugating g y v = ∑ j, v j * exists_conjugating g y (restrictToVar j) ∧ wirtingerDbar g y v = pair2 (dbar g y) v := by
  constructor
  · show complexLinearPart (fderiv ℝ g y) v = ∑ j, v j * complexLinearPart (fderiv ℝ g y) (restrictToVar j)
    conv_lhs => rw [eq_sum_smul_basis v]
    rw [linear_part_sum]
    exact Finset.sum_congr rfl fun j _ => linear_part_smul _ _ _
  · show conjugateLinearPart (fderiv ℝ g y) v = ∑ j, conjugateLinearPart (fderiv ℝ g y) (restrictToVar j) * conj (v j)
    conv_lhs => rw [eq_sum_smul_basis v]
    rw [antilinear_part_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [antilinear_part_smul, mul_comm]

theorem star (g : ComplexVec n → ℂ) (y v : ComplexVec n) :
    exists_conjugating (fun z => conj (g z)) y v = conj (wirtingerDbar g y v) ∧
      wirtingerDbar (fun z => conj (g z)) y v = conj (exists_conjugating g y v) := by
  have e : (fun z => conj (g z)) = ⇑conjCLE ∘ g := by funext z; simp
  have hfd : fderiv ℝ (fun z => conj (g z)) y = (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g y) := by
    rw [e, ContinuousLinearEquiv.comp_fderiv]
  simp only [exists_conjugating, wirtingerDbar, hfd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_sub, map_mul, conj_I, map_ofNat]
  constructor <;> ring

theorem ring (f g : ComplexVec n → ℂ) (y v : ComplexVec n) (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    exists_conjugating (fun z => f z + g z) y v = exists_conjugating f y v + exists_conjugating g y v ∧
      wirtingerDbar (fun z => f z + g z) y v = wirtingerDbar f y v + wirtingerDbar g y v ∧
      exists_conjugating (fun z => f z - g z) y v = exists_conjugating f y v - exists_conjugating g y v ∧
      wirtingerDbar (fun z => f z - g z) y v = wirtingerDbar f y v - wirtingerDbar g y v ∧
      exists_conjugating (fun z => f z * g z) y v = f y * exists_conjugating g y v + exists_conjugating f y v * g y ∧
      wirtingerDbar (fun z => f z * g z) y v = f y * wirtingerDbar g y v + wirtingerDbar f y v * g y := by
  have ha : fderiv ℝ (fun z => f z + g z) y = fderiv ℝ f y + fderiv ℝ g y := fderiv_add hf hg
  have hs : fderiv ℝ (fun z => f z - g z) y = fderiv ℝ f y - fderiv ℝ g y := fderiv_sub hf hg
  have hm : fderiv ℝ (fun z => f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
    fderiv_mul hf hg
  simp only [exists_conjugating, wirtingerDbar, ha, hs, hm, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem dbar_eq_zero_iff_fderiv_commutes_I (g : ComplexVec n → ℂ) (y : ComplexVec n) :
    dbar g y = 0 ↔ ∀ v, fderiv ℝ g y (I • v) = I * fderiv ℝ g y v := by
  constructor
  · intro h v
    have h1 : wirtingerDbar g y v = 0 := by
      rw [(wirtinger_derivatives_eq_coord_sum g y v).2, h]
      simp [pair2]
    simp only [wirtingerDbar] at h1
    linear_combination (-2 * I) * h1 + fderiv ℝ g y (I • v) * I_sq
  · intro h
    funext j
    simp only [dbar, wirtingerDbar, h, Pi.zero_apply]
    linear_combination (fderiv ℝ g y (restrictToVar j) / 2) * I_sq

theorem holomorphic_criterion (g : ComplexVec n → ℂ) (y : ComplexVec n) (hg : DifferentiableAt ℝ g y) :
    DifferentiableAt ℂ g y ↔ dbar g y = 0 := by
  rw [differentiableAt_iff_restrictScalars ℝ hg, dbar_eq_zero_iff_fderiv_commutes_I]
  constructor
  · rintro ⟨g', hg'⟩ v
    rw [← hg']
    simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  · intro h
    have hCLinear : ∀ (c : ℂ) (v : ComplexVec n),
        fderiv ℝ g y (c • v) = (RingHom.id ℂ) c • fderiv ℝ g y v := by
      intro c v
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [real_linear_map_complex_smul, h]
      have hc : c = c.re + c.im * I := (Complex.re_add_im c).symm
      linear_combination (-(fderiv ℝ g y v)) * hc
    let g' : ComplexVec n →L[ℂ] ℂ :=
      { toFun := fderiv ℝ g y
        map_add' := (fderiv ℝ g y).map_add
        map_smul' := hCLinear
        cont := (fderiv ℝ g y).continuous }
    exact ⟨g', by ext v; rfl⟩

theorem dbar_comp_complex_differentiable (h : ℂ → ℂ) (l : ComplexVec n → ℂ) (y v : ComplexVec n) (hh : DifferentiableAt ℝ h (l y))
    (hl : DifferentiableAt ℂ l y) :
    wirtingerDbar (fun z => h (l z)) y v = wirtingerDbar h (l y) 1 * conj (fderiv ℂ l y v) := by
  have hDiffReal : DifferentiableAt ℝ l y := hl.restrictScalars ℝ
  have hc : fderiv ℝ (fun z => h (l z)) y = (fderiv ℝ h (l y)).comp (fderiv ℝ l y) :=
    fderiv_comp y hh hDiffReal
  have hr : fderiv ℝ l y = (fderiv ℂ l y).restrictScalars ℝ := hl.fderiv_restrictScalars ℝ
  have h1 : fderiv ℝ l y v = fderiv ℂ l y v := by rw [hr]; rfl
  have h2 : fderiv ℝ l y (I • v) = I * fderiv ℂ l y v := by
    rw [hr, ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  have h3 : wirtingerDbar (fun z => h (l z)) y v = conjugateLinearPart (fderiv ℝ h (l y)) (fderiv ℂ l y v) := by
    simp only [wirtingerDbar, conjugateLinearPart, hc, ContinuousLinearMap.comp_apply, h1, h2, smul_eq_mul]
  have h4 := antilinear_part_smul (fderiv ℝ h (l y)) (fderiv ℂ l y v) 1
  simp only [smul_eq_mul, mul_one] at h4
  rw [h3, h4, mul_comm]
  rfl

theorem complex_deriv_real_comp (χ : ℝ → ℝ) (f : ComplexVec n → ℝ) (y v : ComplexVec n) (hf : DifferentiableAt ℝ f y)
    (hχ : DifferentiableAt ℝ χ (f y)) :
    realWirtingerDeriv (fun z => χ (f z)) y v = (deriv χ (f y) : ℝ) * realWirtingerDeriv f y v := by
  have hd : fderiv ℝ (fun z => χ (f z)) y = deriv χ (f y) • fderiv ℝ f y :=
    (hχ.hasDerivAt.comp_hasFDerivAt y hf.hasFDerivAt).fderiv
  simp only [realWirtingerDeriv, exists_conjugating, fderiv_ofReal_comp, hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ofRealCLM_apply, ofReal_mul]
  ring

theorem norm_real_wirtinger_deriv_le (f : ComplexVec n → ℝ) (y v : ComplexVec n) :
    ‖realWirtingerDeriv f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  set D := fderiv ℝ f y
  have ha : |D v| ≤ ‖D‖ * ‖v‖ := by simpa [Real.norm_eq_abs] using D.le_opNorm v
  have hb : |D (I • v)| ≤ ‖D‖ * ‖v‖ := by
    have h := D.le_opNorm (I • v)
    rwa [norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs] at h
  have e : realWirtingerDeriv f y v = ((D v : ℂ) - I * (D (I • v) : ℂ)) / 2 := by
    simp only [realWirtingerDeriv, exists_conjugating, fderiv_ofReal_comp, ContinuousLinearMap.comp_apply, ofRealCLM_apply, D]
  rw [e, norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have h3 : ‖(D v : ℂ) - I * (D (I • v) : ℂ)‖ ≤ |D v| + |D (I • v)| := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

theorem norm_pair_sq_le (v a : ComplexVec n) : ‖pair2 v a‖ ^ 2 ≤ normSq2 v * normSq2 a := by
  unfold pair2 normSq2
  have h1 : ‖∑ j, v j * conj (a j)‖ ≤ ∑ j, ‖v j‖ * ‖a j‖ :=
    (norm_sum_le _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [norm_mul, Complex.norm_conj]))
  calc ‖∑ j, v j * conj (a j)‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖a j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem norm_sq_le_sum_sq (v : ComplexVec n) : ‖v‖ ^ 2 ≤ normSq2 v := by
  have hs : 0 ≤ normSq2 v := Finset.sum_nonneg fun j _ => by positivity
  have h : ‖v‖ ≤ Real.sqrt (normSq2 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ j)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (normSq2 v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = normSq2 v := Real.sq_sqrt hs

theorem sum_sq_le_dim_mul_norm_sq (v : ComplexVec n) : normSq2 v ≤ n * ‖v‖ ^ 2 := by
  calc normSq2 v = ∑ j, ‖v j‖ ^ 2 := rfl
    _ ≤ ∑ _j : Fin n, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
    _ = n * ‖v‖ ^ 2 := by simp

theorem smooth_wirtinger_derivatives (g : ComplexVec n → ℂ) (y v : ComplexVec n) (hg : ContDiffAt ℝ ∞ g y) :
    ContDiffAt ℝ ∞ (fun z => exists_conjugating g z v) y ∧ ContDiffAt ℝ ∞ (fun z => wirtingerDbar g z v) y := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) y := hg.fderiv_right (m := ∞) (by simp)
  have h1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g z v) y := hd.clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g z (I • v)) y := hd.clm_apply contDiffAt_const
  exact ⟨(h1.sub (contDiffAt_const.mul h2)).div_const 2,
    (h1.add (contDiffAt_const.mul h2)).div_const 2⟩

end first_order_complex_calculus

theorem first_order_complex_calculus : FirstOrderComplexCalculus where
  coords := fun _ g y v => first_order_complex_calculus.wirtinger_derivatives_eq_coord_sum g y v
  star := fun _ g y v => first_order_complex_calculus.star g y v
  ring := fun _ f g y v hf hg => first_order_complex_calculus.ring f g y v hf hg
  holomorphic_criterion := fun _ g y hg => first_order_complex_calculus.holomorphic_criterion g y hg
  chain := fun _ h l y v hh hl => first_order_complex_calculus.dbar_comp_complex_differentiable h l y v hh hl
  real := fun _ χ f y v hf hχ => first_order_complex_calculus.complex_deriv_real_comp χ f y v hf hχ
  bound := fun _ f y v a => ⟨first_order_complex_calculus.norm_real_wirtinger_deriv_le f y v, first_order_complex_calculus.norm_pair_sq_le v a,
    first_order_complex_calculus.norm_sq_le_sum_sq v, first_order_complex_calculus.sum_sq_le_dim_mul_norm_sq v⟩
  smooth := fun _ g y v hg => first_order_complex_calculus.smooth_wirtinger_derivatives g y v hg

end ArithmeticCore.MilnorWood2.TensorValuationExtension
