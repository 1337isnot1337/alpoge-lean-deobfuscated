/- Reading edition
Uses Ramanujan derivative formulas for E2, E4 and E6 to compute three derivatives of j on
the upper half-plane and verify its third-order Schwarzian differential equation.
-/

module
public import P.AdditionalResults.S.SinglePublicImportForwarder

@[expose] public section

namespace ArithmeticResults

open PowerSeries Complex Filter Topology

open UpperHalfPlane hiding I
open scoped Manifold

private noncomputable def e2OnComplex (z : ℂ) : ℂ := EisensteinSeries.E2 (ofComplex z)

private noncomputable def e4OnComplex (z : ℂ) : ℂ := ModularForm.E₄ (ofComplex z)

private noncomputable def e6OnComplex (z : ℂ) : ℂ := ModularForm.E₆ (ofComplex z)

private lemma hasDerivAt_comp_ofComplex {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) {z : ℂ}
    (hz : 0 < z.im) :
    HasDerivAt (F ∘ ofComplex)
      (2 * Real.pi * I * Derivative.normalizedDerivOfComplex F (ofComplex z)) z := by
  have hd : DifferentiableAt ℂ (F ∘ ofComplex) z :=
    ((UpperHalfPlane.mdifferentiable_iff.mp hF) z hz).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  convert hd.hasDerivAt using 1
  have h2 : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  simp only [Derivative.normalizedDerivOfComplex, ofComplex_apply_of_im_pos hz]
  field_simp

private lemma hasDerivAt_e2OnComplex {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt e2OnComplex (2 * Real.pi * I * ((e2OnComplex z ^ 2 - e4OnComplex z) / 12)) z := by
  have h := hasDerivAt_comp_ofComplex E2_mdifferentiable hz
  rw [Derivative.normalizedDerivOfComplex_E₂] at h
  have h' : HasDerivAt e2OnComplex _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul, e2OnComplex, e4OnComplex]
  ring

private lemma hasDerivAt_e4OnComplex {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt e4OnComplex (2 * Real.pi * I * ((e2OnComplex z * e4OnComplex z - e6OnComplex z) / 3)) z := by
  have h := hasDerivAt_comp_ofComplex (F := ModularForm.E₄) ModularForm.E₄.holo' hz
  rw [Derivative.normalizedDerivOfComplex_E₄] at h
  have h' : HasDerivAt e4OnComplex _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, e2OnComplex, e4OnComplex, e6OnComplex]
  ring

private lemma hasDerivAt_e6OnComplex {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt e6OnComplex (2 * Real.pi * I * ((e2OnComplex z * e6OnComplex z - e4OnComplex z ^ 2) / 2)) z := by
  have h := hasDerivAt_comp_ofComplex (F := ModularForm.E₆) ModularForm.E₆.holo' hz
  rw [Derivative.normalizedDerivOfComplex_E₆] at h
  have h' : HasDerivAt e6OnComplex _ z := h
  refine h'.congr_deriv ?_
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, smul_eq_mul, e2OnComplex, e4OnComplex,
    e6OnComplex]
  ring

private lemma e4_cube_sub_e6_sq_ne_zero {z : ℂ} : e4OnComplex z ^ 3 - e6OnComplex z ^ 2 ≠ 0 := by
  have h := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (ofComplex z)
  have h0 := ModularForm.discriminant_ne_zero (ofComplex z)
  intro h1
  apply h0
  rw [h]
  simp only [e4OnComplex, e6OnComplex] at h1
  rw [h1, zero_div]



private noncomputable def jFirstDeriv (z : ℂ) : ℂ :=
  -1728 * (2 * Real.pi * I) * e4OnComplex z ^ 2 * e6OnComplex z / (e4OnComplex z ^ 3 - e6OnComplex z ^ 2)

private noncomputable def jSecondDeriv (z : ℂ) : ℂ :=
  -288 * (2 * Real.pi * I) ^ 2 * e4OnComplex z *
      (e2OnComplex z * e4OnComplex z * e6OnComplex z - 3 * e4OnComplex z ^ 3 - 4 * e6OnComplex z ^ 2) /
    (e4OnComplex z ^ 3 - e6OnComplex z ^ 2)

private noncomputable def jThirdDeriv (z : ℂ) : ℂ :=
  -24 * (2 * Real.pi * I) ^ 3 *
      (3 * e2OnComplex z ^ 2 * e4OnComplex z ^ 2 * e6OnComplex z - 18 * e2OnComplex z * e4OnComplex z ^ 4 -
        24 * e2OnComplex z * e4OnComplex z * e6OnComplex z ^ 2 + 95 * e4OnComplex z ^ 3 * e6OnComplex z +
        16 * e6OnComplex z ^ 3) /
    (e4OnComplex z ^ 3 - e6OnComplex z ^ 2)

private lemma jOnComplex_eq_formula :
    complexModularJ = fun z ↦ 1728 * e4OnComplex z ^ 3 / (e4OnComplex z ^ 3 - e6OnComplex z ^ 2) := rfl

private lemma hasDerivAt_jOnComplex {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt complexModularJ (jFirstDeriv z) z := by
  have h4 := hasDerivAt_e4OnComplex hz
  have hESixDeriv := hasDerivAt_e6OnComplex hz
  have hF := e4_cube_sub_e6_sq_ne_zero (z := z)
  rw [jOnComplex_eq_formula]
  refine (((h4.pow 3).const_mul 1728).div ((h4.pow 3).sub (hESixDeriv.pow 2)) hF).congr_deriv ?_
  simp only [jFirstDeriv, Pi.pow_apply, Pi.sub_apply]
  field_simp
  ring

private lemma hasDerivAt_jFirstDeriv {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt jFirstDeriv (jSecondDeriv z) z := by
  have h4 := hasDerivAt_e4OnComplex hz
  have hESixDeriv := hasDerivAt_e6OnComplex hz
  have hF := e4_cube_sub_e6_sq_ne_zero (z := z)
  have e : jFirstDeriv = fun x ↦
      (-1728 * (2 * Real.pi * I)) * e4OnComplex x ^ 2 * e6OnComplex x / (e4OnComplex x ^ 3 - e6OnComplex x ^ 2) := by
    funext x; simp only [jFirstDeriv]
  rw [e]
  refine ((((h4.pow 2).const_mul (-1728 * (2 * Real.pi * I))).mul hESixDeriv).div
    ((h4.pow 3).sub (hESixDeriv.pow 2)) hF).congr_deriv ?_
  simp only [jSecondDeriv, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private lemma hasDerivAt_jSecondDeriv {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt jSecondDeriv (jThirdDeriv z) z := by
  have h2 := hasDerivAt_e2OnComplex hz
  have h4 := hasDerivAt_e4OnComplex hz
  have hESixDeriv := hasDerivAt_e6OnComplex hz
  have hF := e4_cube_sub_e6_sq_ne_zero (z := z)
  have e : jSecondDeriv = fun x ↦
      (-288 * (2 * Real.pi * I) ^ 2) * e4OnComplex x *
        (e2OnComplex x * e4OnComplex x * e6OnComplex x - 3 * e4OnComplex x ^ 3 - 4 * e6OnComplex x ^ 2) /
      (e4OnComplex x ^ 3 - e6OnComplex x ^ 2) := by
    funext x; simp only [jSecondDeriv]
  rw [e]
  refine (((h4.const_mul (-288 * (2 * Real.pi * I) ^ 2)).mul
    ((((h2.mul h4).mul hESixDeriv).sub ((h4.pow 3).const_mul 3)).sub ((hESixDeriv.pow 2).const_mul 4))).div
    ((h4.pow 3).sub (hESixDeriv.pow 2)) hF).congr_deriv ?_
  simp only [jThirdDeriv, Pi.pow_apply, Pi.sub_apply, Pi.mul_apply]
  field_simp
  ring

private lemma deriv_jOnComplex_eventuallyEq {z : ℂ} (hz : 0 < z.im) :
    deriv complexModularJ =ᶠ[𝓝 z] jFirstDeriv :=
  Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun _ hw ↦
    (hasDerivAt_jOnComplex hw).deriv

private lemma deriv_deriv_jOnComplex_eventuallyEq {z : ℂ} (hz : 0 < z.im) :
    deriv (deriv complexModularJ) =ᶠ[𝓝 z] jSecondDeriv :=
  Filter.eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun _ hw ↦ by
    rw [(deriv_jOnComplex_eventuallyEq hw).deriv_eq]
    exact (hasDerivAt_jFirstDeriv hw).deriv

theorem analyticAt_jOnComplex {z : ℂ} (hz : 0 < z.im) : AnalyticAt ℂ complexModularJ z := by
  have hd : DifferentiableOn ℂ complexModularJ upperHalfPlaneSet := fun w hw ↦
    (hasDerivAt_jOnComplex hw).differentiableAt.differentiableWithinAt
  exact hd.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)

theorem jOnComplex_schwarzian_equation {z : ℂ} (hz : 0 < z.im) :
    (2 * deriv complexModularJ z * deriv (deriv (deriv complexModularJ)) z -
        3 * deriv (deriv complexModularJ) z ^ 2) *
        (complexModularJ z ^ 2 * (complexModularJ z - 1728) ^ 2) +
      deriv complexModularJ z ^ 4 *
        (complexModularJ z ^ 2 - 1968 * complexModularJ z + 2654208) = 0 := by
  rw [(deriv_deriv_jOnComplex_eventuallyEq hz).deriv_eq,
    (deriv_deriv_jOnComplex_eventuallyEq hz).eq_of_nhds,
    (deriv_jOnComplex_eventuallyEq hz).eq_of_nhds, (hasDerivAt_jSecondDeriv hz).deriv]
  have hF := e4_cube_sub_e6_sq_ne_zero (z := z)
  simp only [jOnComplex_eq_formula, jFirstDeriv, jSecondDeriv, jThirdDeriv]
  generalize e2OnComplex z = X at hF ⊢
  generalize e4OnComplex z = Y at hF ⊢
  generalize e6OnComplex z = W at hF ⊢
  field_simp
  ring

end ArithmeticResults
