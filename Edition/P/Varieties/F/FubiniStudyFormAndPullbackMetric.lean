/- Reading edition
Develops the Hermitian pairing x*y and the Fubini–Study form on ℂᴺ, proving
sesquilinearity, positivity, smoothness of derived quantities, Wirtinger derivative
formulas and the transformation laws that assemble the pullback metric facts.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework

set_option autoImplicit false
noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties2.OperatorModel.twistOp
variable {n N : ℕ}
theorem gram_add_right2 (x u v : E N) : pairing2 x (u + v) = pairing2 x u + pairing2 x v := dotProduct_add _ _ _
theorem gram_smul_right4 (x : E N) (a : ℂ) (u : E N) : pairing2 x (a • u) = a * pairing2 x u := dotProduct_smul _ _ _
theorem star_gram_comm (x y : E N) : star (pairing2 x y) = pairing2 y x := by simp [pairing2, dotProduct, mul_comm]
theorem gram_add_left (x u v : E N) : pairing2 (u + v) x = pairing2 u x + pairing2 v x := by rw [← star_gram_comm, gram_add_right2, star_add, star_gram_comm, star_gram_comm]
theorem gram_smul_left (x : E N) (a : ℂ) (u : E N) : pairing2 (a • u) x = star a * pairing2 u x := by rw [← star_gram_comm, gram_smul_right4, star_mul', star_gram_comm]
theorem gram_self_pos {x : E N} (h : x ≠ 0) : 0 < pairing2 x x := dotProduct_star_self_pos_iff.2 h
def quotientDerivFunctional (x₀ x u' : E N) : E N →ₗ[ℂ] ℂ where
  toFun u := pairing2 u' u / pairing2 x₀ x - pairing2 x₀ u * pairing2 u' x / pairing2 x₀ x ^ 2
  map_add' u v := by rw [gram_add_right2, gram_add_right2]; ring
  map_smul' a u := by rw [gram_smul_right4, gram_smul_right4, RingHom.id_apply, smul_eq_mul]; ring
theorem hom_coeff_apply_base_eq_zero {x₀ x : E N} (h : pairing2 x₀ x ≠ 0) (u' : E N) : quotientDerivFunctional x₀ x u' x = 0 := by
  show pairing2 u' x / pairing2 x₀ x - pairing2 x₀ x * pairing2 u' x / pairing2 x₀ x ^ 2 = 0
  field_simp
  ring
theorem hom_coeff_apply_expand_basis (x₀ x u' : E N) (D : E n →L[ℂ] E N) (w : E n) : quotientDerivFunctional x₀ x u' (D w) = ∑ j, w j * quotientDerivFunctional x₀ x u' (D (Pi.single j 1)) := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp only [map_sum, map_smul, smul_eq_mul]
theorem hom_coeff_apply_add_base {x₀ x : E N} (h : pairing2 x₀ x ≠ 0) (u' : E N) (D : E n →L[ℂ] E N) (a : ℂ) (w : E n) :
    quotientDerivFunctional x₀ x u' (a • x + D w) = ∑ j, w j * quotientDerivFunctional x₀ x u' (D (Pi.single j 1)) := by
  rw [map_add, map_smul, hom_coeff_apply_base_eq_zero h, smul_zero, zero_add, hom_coeff_apply_expand_basis]
theorem fubiniStudy_conj_symm (x u u' : E N) : star (fubiniStudyForm x u u') = fubiniStudyForm x u' u := by
  simp only [fubiniStudyForm, star_sub, star_div₀, star_mul', star_pow, star_gram_comm]
  ring
theorem fubiniStudy_expand_conj (x v : E N) (D : E n →L[ℂ] E N) (u : E n) : fubiniStudyForm x v (D u) = ∑ l, fubiniStudyForm x v (D (Pi.single l 1)) * star (u l) := by
  rw [← fubiniStudy_conj_symm, show fubiniStudyForm x (D u) v = _ from hom_coeff_apply_expand_basis x x v D u, star_sum]
  exact Finset.sum_congr rfl fun l _ => (star_mul _ _).trans (congrArg (· * star (u l)) (fubiniStudy_conj_symm x _ v))
theorem transport_formula (p : E n → E N) (y w u : E n) : fubiniStudyForm (p y) (fderiv ℂ p y w) (fderiv ℂ p y u) = w ⬝ᵥ pullbackMetricMatrix p y *ᵥ star u :=
  (hom_coeff_apply_expand_basis _ _ _ _ w).trans (Finset.sum_congr rfl fun j _ => congrArg (w j * ·) (fubiniStudy_expand_conj (p y) _ _ u))
theorem fderiv_transition_inv_comp {s : ℂ} (s0 : s ≠ 0) {x : E N} (x0 : x ≠ 0) (u u' : E N) (a b : ℂ) : fubiniStudyForm (s • x) (s • u + a • x) (s • u' + b • x) = fubiniStudyForm x u u' := by
  have r := (gram_self_pos x0).ne'
  have t : star s ≠ 0 := star_ne_zero.2 s0
  simp only [fubiniStudyForm, gram_add_right2, gram_add_left, gram_smul_right4, gram_smul_left]
  generalize star s = s' at t
  field_simp
  ring
theorem det_pos_of_rightInverse {x u : E N} (x0 : x ≠ 0) (h : ∀ a : ℂ, a • x + u ≠ 0) : 0 < fubiniStudyForm x u u := by
  have r := gram_self_pos x0
  obtain ⟨a, z⟩ : ∃ a : ℂ, pairing2 x (u + a • x) = 0 := ⟨-(pairing2 x u / pairing2 x x), by rw [gram_add_right2, gram_smul_right4, neg_mul, div_mul_cancel₀ _ r.ne', add_neg_cancel]⟩
  have e := fderiv_transition_inv_comp one_ne_zero x0 u u a a
  rw [one_smul, one_smul] at e
  rw [← e, fubiniStudyForm, z, zero_mul, zero_div, sub_zero, div_eq_mul_inv]
  exact mul_pos (gram_self_pos ((add_comm _ _).trans_ne (h a))) (RCLike.inv_pos_of_pos r)
theorem vecMul_inv_eq_iff {M : SquareMatrix n} (h : M.det ≠ 0) (b w : E n) : b ᵥ* M⁻¹ = w ↔ b = w ᵥ* M :=
  ⟨fun e => by rw [← e, vecMul_vecMul, nonsing_inv_mul _ h.isUnit, vecMul_one], fun e => by rw [e, vecMul_vecMul, mul_nonsing_inv _ h.isUnit, vecMul_one]⟩

section
variable {𝕜 X : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {k : WithTop ℕ∞} {y : X} {M : X → SquareMatrix n}
theorem contDiffAt_det (h : ∀ i j, ContDiffAt 𝕜 k (M · i j) y) : ContDiffAt 𝕜 k (fun z => (M z).det) y := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h _ _)
theorem contDiffAt_vecMul_inv (h : ∀ i j, ContDiffAt 𝕜 k (M · i j) y) (d : (M y).det ≠ 0) {b : X → E n} (hb : ∀ i, ContDiffAt 𝕜 k (b · i) y) (j : Fin n) :
    ContDiffAt 𝕜 k (fun z => (b z ᵥ* (M z)⁻¹) j) y := by
  show ContDiffAt 𝕜 k (fun z => ∑ i, b z i * (M z)⁻¹ i j) y
  refine ContDiffAt.sum fun i _ => (hb i).mul ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((contDiffAt_det h).inv d).mul (contDiffAt_det fun i' j' => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact h _ _
theorem contDiffAt_hom_coeff {x₀ x u u' : X → E N} (h : ∀ a ∈ [x₀, u'], ∀ b ∈ [x, u], ContDiffAt 𝕜 k (fun z => pairing2 (a z) (b z)) y) (r : pairing2 (x₀ y) (x y) ≠ 0) :
    ContDiffAt 𝕜 k (fun z => quotientDerivFunctional (x₀ z) (x z) (u' z) (u z)) y := by
  have a := (h x₀ (by simp) x (by simp)).inv r
  have e : (fun z => quotientDerivFunctional (x₀ z) (x z) (u' z) (u z)) = fun z => pairing2 (u' z) (u z) * (pairing2 (x₀ z) (x z))⁻¹ - pairing2 (x₀ z) (u z) * pairing2 (u' z) (x z) * (pairing2 (x₀ z) (x z))⁻¹ ^ 2 :=
    funext fun z => by rw [inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv]; rfl
  rw [e]
  exact ((h u' (by simp) u (by simp)).mul a).sub (((h x₀ (by simp) u (by simp)).mul (h u' (by simp) x (by simp))).mul (a.pow 2))
end

variable {p Y f g : E n → E N} {y : E n}
theorem contDiffAt_gram (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y) : ContDiffAt ℝ ∞ (fun z => pairing2 (f z) (g z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => conjCLE (f z i) * g z i) fun i _ =>
    (conjCLE.contDiff.contDiffAt.comp y (contDiffAt_pi.1 hf i)).mul (contDiffAt_pi.1 hg i)
theorem contDiffAt_gram_const_left (x : E N) (hg : AnalyticAt ℂ g y) : ContDiffAt ℂ ω (fun z => pairing2 x (g z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => star (x i) * g z i) fun i _ => contDiffAt_const.mul (contDiffAt_pi.1 hg.contDiffAt i)
theorem contDiffAt_real_of_analyticAt (h : AnalyticAt ℂ f y) : ContDiffAt ℝ ∞ f y := h.contDiffAt.restrict_scalars ℝ
theorem analyticAt_partial_deriv (h : AnalyticAt ℂ p y) (j : Fin n) : AnalyticAt ℂ (partialDeriv3 p · j) y :=
  ((ContinuousLinearMap.apply ℂ (E N) (Pi.single j 1 : E n)).analyticAt _).comp h.fderiv
theorem contDiffAt_fubiniStudy_partial (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hf : ContDiffAt ℝ ∞ f y) (l : Fin n) : ContDiffAt ℝ ∞ (fun z => fubiniStudyForm (p z) (f z) (partialDeriv3 p z l)) y := by
  have a := contDiffAt_real_of_analyticAt hp
  have b := contDiffAt_real_of_analyticAt (analyticAt_partial_deriv hp l)
  refine contDiffAt_hom_coeff (x₀ := p) (x := p) (u := f) (u' := (partialDeriv3 p · l)) ?_ (gram_self_pos p0).ne'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨contDiffAt_gram a a, contDiffAt_gram a hf⟩, contDiffAt_gram b a, contDiffAt_gram b hf⟩
theorem contDiffAt_hom_coeff_analytic (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hf : AnalyticAt ℂ f y) (u' : E N) : ContDiffAt ℂ ω (fun z => quotientDerivFunctional (p y) (p z) u' (f z)) y := by
  refine contDiffAt_hom_coeff (x₀ := fun _ => p y) (x := p) (u := f) (u' := fun _ => u') ?_ (gram_self_pos p0).ne'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨contDiffAt_gram_const_left _ hp, contDiffAt_gram_const_left _ hf⟩, contDiffAt_gram_const_left _ hp, contDiffAt_gram_const_left _ hf⟩
theorem hasFDerivAt_gram (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) : ∃ L : E n →L[ℝ] ℂ, HasFDerivAt (fun z => pairing2 (f z) (g z)) L y ∧
    ∀ v, L v = pairing2 (fderiv ℂ f y v) (g y) + pairing2 (f y) (fderiv ℂ g y v) := by
  have a := hasFDerivAt_pi'.1 (hf.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have b := hasFDerivAt_pi'.1 (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  refine ⟨_, HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (conjCLE.hasFDerivAt.comp y (a i)).fun_mul (b i), fun v => ?_⟩
  rw [_root_.sum_apply, pairing2, pairing2, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show star (f y i) * fderiv ℂ g y v i + g y i * star (fderiv ℂ f y v i) = star (fderiv ℂ f y v i) * g y i + star (f y i) * fderiv ℂ g y v i
  ring
theorem wirtinger_derivs_gram_ratio (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hg : AnalyticAt ℂ g y) (l : Fin n) :
    antiholomorphicPartial l (fun z => pairing2 (p z) (g z) / pairing2 (p z) (p z)) y = fubiniStudyForm (p y) (g y) (partialDeriv3 p y l) ∧
    holomorphicPartial l (fun z => pairing2 (p z) (g z) / pairing2 (p z) (p z)) y = pairing2 (p y) (partialDeriv3 g y l) / pairing2 (p y) (p y) - pairing2 (p y) (g y) * pairing2 (p y) (partialDeriv3 p y l) / pairing2 (p y) (p y) ^ 2 := by
  have r := (gram_self_pos p0).ne'
  obtain ⟨A, hA, eA⟩ := hasFDerivAt_gram hp hg
  obtain ⟨R, hR, hRDeriv⟩ := hasFDerivAt_gram hp hp
  have h := (hA.fun_mul ((hasDerivAt_inv r).comp_hasFDerivAt y hR)).fderiv
  have e : ∀ v, fderiv ℝ (fun z => pairing2 (p z) (g z) / pairing2 (p z) (p z)) y v = pairing2 (p y) (g y) * (-(pairing2 (p y) (p y) ^ 2)⁻¹ * R v) + (pairing2 (p y) (p y))⁻¹ * A v := fun v => by
    simp only [div_eq_mul_inv]
    exact congrArg (· v) h
  have s : (Pi.single l I : E n) = I • (Pi.single l 1 : E n) := funext fun i => by simp [Pi.single_apply]
  have e1 := e (Pi.single l 1)
  have e2 := e (Pi.single l I)
  rw [eA, hRDeriv] at e1 e2
  conv_rhs at e2 => rw [s, map_smul, map_smul, gram_smul_left, gram_smul_left, gram_smul_right4, gram_smul_right4, show star I = -I from conj_I]
  constructor
  · refine (congrArg₂ (fun a b : ℂ => 1 / 2 * (a + I * b)) e1 e2).trans ?_
    simp only [fubiniStudyForm, partialDeriv3]
    linear_combination (pairing2 (p y) (g y) * (pairing2 (p y) (p y) ^ 2)⁻¹ * (pairing2 (fderiv ℂ p y (Pi.single l 1)) (p y) - pairing2 (p y) (fderiv ℂ p y (Pi.single l 1))) +
      (pairing2 (p y) (p y))⁻¹ * (pairing2 (p y) (fderiv ℂ g y (Pi.single l 1)) - pairing2 (fderiv ℂ p y (Pi.single l 1)) (g y))) / 2 * I_mul_I
  · refine (congrArg₂ (fun a b : ℂ => 1 / 2 * (a - I * b)) e1 e2).trans ?_
    simp only [partialDeriv3]
    linear_combination -(pairing2 (p y) (g y) * (pairing2 (p y) (p y) ^ 2)⁻¹ * (pairing2 (fderiv ℂ p y (Pi.single l 1)) (p y) - pairing2 (p y) (fderiv ℂ p y (Pi.single l 1))) +
      (pairing2 (p y) (p y))⁻¹ * (pairing2 (p y) (fderiv ℂ g y (Pi.single l 1)) - pairing2 (fderiv ℂ p y (Pi.single l 1)) (g y))) / 2 * I_mul_I
theorem fderiv_fderiv_comm (hp : AnalyticAt ℂ p y) (j k : Fin n) : partialDeriv3 (partialDeriv3 p · j) y k = partialDeriv3 (partialDeriv3 p · k) y j := by
  have e : ∀ j k : Fin n, partialDeriv3 (partialDeriv3 p · j) y k = fderiv ℂ (fderiv ℂ p) y (Pi.single k 1) (Pi.single j 1) := fun j k =>
    congrArg (· (Pi.single k 1)) ((ContinuousLinearMap.apply ℂ (E N) (Pi.single j 1 : E n)).hasFDerivAt.comp y hp.fderiv.differentiableAt.hasFDerivAt).fderiv
  rw [e, e]
  exact hp.contDiffAt.isSymmSndFDerivAt_of_omega _ _

variable (h : IsConeImmersionAt p y)
include h
theorem nz : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by rw [z, smul_zero, map_zero, add_zero])).1
theorem posDef3 : (pullbackMetricMatrix p y).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨Matrix.ext fun i j => fubiniStudy_conj_symm _ _ _, fun w hwZero2 => ?_⟩
  have := det_pos_of_rightInverse (nz h) (u := fderiv ℂ p y (star w)) fun a z => hwZero2 (star_eq_zero.1 (h.2 a _ z).2)
  rwa [transport_formula, star_star] at this
theorem det_ne_zero7 : (pullbackMetricMatrix p y).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (posDef3 h).isUnit).ne_zero
theorem contDiffAt_metric_entry (i j : Fin n) : ContDiffAt ℝ ∞ (pullbackMetricMatrix p · i j) y := contDiffAt_fubiniStudy_partial h.1 (nz h) (contDiffAt_real_of_analyticAt (analyticAt_partial_deriv h.1 i)) j
theorem ev : ∀ᶠ z in 𝓝 y, IsConeImmersionAt p z := by
  filter_upwards [h.1.eventually_analyticAt, h.1.continuousAt.eventually_ne (nz h), (contDiffAt_det (contDiffAt_metric_entry h)).continuousAt.eventually_ne (det_ne_zero7 h)] with z a b c
  refine ⟨a, fun t w e => ?_⟩
  have : (0 : E n) = w ᵥ* pullbackMetricMatrix p z := funext fun l => (map_zero _).symm.trans ((congrArg (quotientDerivFunctional (p z) (p z) (partialDeriv3 p z l)) e).symm.trans (hom_coeff_apply_add_base (gram_self_pos b).ne' _ _ t w))
  have hwZero2 : w = 0 := ((vecMul_inv_eq_iff c 0 w).2 this).symm.trans (zero_vecMul _)
  rw [hwZero2, map_zero, add_zero] at e
  exact ⟨(smul_eq_zero.1 e).resolve_right b, hwZero2⟩
theorem projection_eq_iff_orthogonal (Y : E n → E N) (w : E n) : tangentProjection2 p Y y = w ↔ ∀ u, fubiniStudyForm (p y) (Y y - fderiv ℂ p y w) (fderiv ℂ p y u) = 0 := by
  have e : ∀ l, fubiniStudyForm (p y) (Y y - fderiv ℂ p y w) (partialDeriv3 p y l) = fubiniStudyForm (p y) (Y y) (partialDeriv3 p y l) - (w ᵥ* pullbackMetricMatrix p y) l := fun l =>
    (map_sub (quotientDerivFunctional (p y) (p y) (partialDeriv3 p y l)) _ _).trans (congrArg (fubiniStudyForm (p y) (Y y) (partialDeriv3 p y l) - ·) (hom_coeff_apply_expand_basis _ _ _ _ w))
  refine (vecMul_inv_eq_iff (det_ne_zero7 h) _ w).trans ⟨fun a u => ?_, fun a => funext fun l => sub_eq_zero.1 ((e l).symm.trans (a _))⟩
  rw [fubiniStudy_expand_conj]
  exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left ((e l).trans (sub_eq_zero.2 (congrFun a l))) _
theorem analyticAt_tangent_lift (hY : AnalyticAt ℂ Y y) (t : ∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), Y z = a • p z + fderiv ℂ p z u) : AnalyticAt ℂ (tangentProjection2 p Y) y := by
  let M : E n → SquareMatrix n := fun z => Matrix.of fun j l => quotientDerivFunctional (p y) (p z) (partialDeriv3 p y l) (partialDeriv3 p z j)
  have hM : ∀ i j, ContDiffAt ℂ ω (M · i j) y := fun i j => contDiffAt_hom_coeff_analytic h.1 (nz h) (analyticAt_partial_deriv h.1 i) _
  have d : (M y).det ≠ 0 := det_ne_zero7 h
  have a : ContDiffAt ℂ ω (fun z => (fun l => quotientDerivFunctional (p y) (p z) (partialDeriv3 p y l) (Y z)) ᵥ* (M z)⁻¹) y :=
    contDiffAt_pi.2 (contDiffAt_vecMul_inv hM d (b := fun z l => quotientDerivFunctional (p y) (p z) (partialDeriv3 p y l) (Y z)) fun l => contDiffAt_hom_coeff_analytic h.1 (nz h) hY _)
  refine a.analyticAt.congr ?_
  filter_upwards [t, ev h, (contDiffAt_det hM).continuousAt.eventually_ne d, (contDiffAt_gram_const_left (p y) h.1).continuousAt.eventually_ne (gram_self_pos (nz h)).ne'] with z ⟨c, u, e⟩ i d r
  refine ((vecMul_inv_eq_iff d _ u).2 (funext fun l => ?_)).trans ((vecMul_inv_eq_iff (det_ne_zero7 i) _ u).2 (funext fun l => ?_)).symm
  · rw [e]
    exact hom_coeff_apply_add_base r _ _ c u
  · rw [e]
    exact hom_coeff_apply_add_base (gram_self_pos (nz i)).ne' _ _ c u
theorem translateWitt (p' Y' : E n → E N) (τ : E n → E n) (s : E n → ℂ) (a : ℂ) (h' : IsConeImmersionAt p' (τ y)) (hτ : AnalyticAt ℂ τ y) (hs : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) : pullbackMetricMatrix p y = pull (fderiv ℝ τ y) (pullbackMetricMatrix p' (τ y)) ∧
      (Y' (τ y) = s y • Y y + a • p y → tangentProjection2 p' Y' (τ y) = fderiv ℝ τ y (tangentProjection2 p Y y)) := by
  have e0 := e.self_of_nhds
  have s0 : s y ≠ 0 := fun z => nz h' (by rw [e0, z, zero_smul])
  have d1 := h'.1.differentiableAt.hasFDerivAt.comp y hτ.differentiableAt.hasFDerivAt
  have d2 := hs.differentiableAt.hasFDerivAt.fun_smul h.1.differentiableAt.hasFDerivAt
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) (d1.unique (d2.congr_of_eventuallyEq e))
  rw [(hτ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine ⟨Matrix.ext fun j l => ?_, fun hEq => (projection_eq_iff_orthogonal h' Y' (fderiv ℂ τ y (tangentProjection2 p Y y))).2 fun u => ?_⟩
  · have := transport_formula p' (τ y) (fderiv ℂ τ y (Pi.single j 1)) (fderiv ℂ τ y (Pi.single l 1))
    rw [d, d, e0, fderiv_transition_inv_comp s0 (nz h)] at this
    rw [pull, Matrix.mul_assoc]
    exact this
  · have i : Function.Injective (fderiv ℂ τ y : E n →ₗ[ℂ] E n) := (injective_iff_map_eq_zero _).2 fun w z => by
      have := d w
      rw [show fderiv ℂ τ y w = 0 from z, map_zero, ← map_smul, add_comm] at this
      exact (smul_eq_zero.1 (h.2 _ _ this.symm).2).resolve_left s0
    obtain ⟨u, rfl⟩ : ∃ v, fderiv ℂ τ y v = u := LinearMap.surjective_of_injective i u
    rw [d, d, e0, hEq, add_sub_add_comm, ← smul_sub, ← sub_smul, fderiv_transition_inv_comp s0 (nz h)]
    exact (projection_eq_iff_orthogonal h Y _).1 rfl u
end ProjectiveVarieties2.OperatorModel.twistOp

namespace ProjectiveVarieties2.OperatorModel
open twistOp
theorem pullback_metric_facts_hold : pullbackMetricFacts := by
  intro n N p Y y h
  refine ⟨twistOp.ev h, posDef3 h, (twistOp.ev h).mono fun z i => ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨(wirtinger_derivs_gram_ratio i.1 (nz i) (analyticAt_partial_deriv i.1 j) k).1, ?_⟩⟩, fun w => congrArg re (transport_formula p y w w).symm, projection_eq_iff_orthogonal h Y,
    fun hY => contDiffAt_pi.2 (contDiffAt_vecMul_inv (contDiffAt_metric_entry h) (det_ne_zero7 h) (b := fun z l => fubiniStudyForm (p z) (Y z) (partialDeriv3 p z l)) (contDiffAt_fubiniStudy_partial h.1 (nz h) hY)),
    fun hY => ⟨fun l => (wirtinger_derivs_gram_ratio h.1 (nz h) hY l).1.trans (congrFun ((vecMul_inv_eq_iff (det_ne_zero7 h) _ _).1 (rfl : tangentProjection2 p Y y = _)) l), analyticAt_tangent_lift h hY⟩, twistOp.translateWitt h⟩
  · simp only [distancePotential, div_eq_mul_inv]
    exact (contDiffAt_gram (contDiffAt_real_of_analyticAt i.1) (contDiffAt_real_of_analyticAt (analyticAt_partial_deriv i.1 j))).mul ((contDiffAt_gram (contDiffAt_real_of_analyticAt i.1) (contDiffAt_real_of_analyticAt i.1)).inv (gram_self_pos (nz i)).ne')
  · refine (wirtinger_derivs_gram_ratio i.1 (nz i) (analyticAt_partial_deriv i.1 j) k).2.trans (Eq.trans ?_ (wirtinger_derivs_gram_ratio i.1 (nz i) (analyticAt_partial_deriv i.1 k) j).2.symm)
    rw [fderiv_fderiv_comm i.1 j k, mul_comm]
end ProjectiveVarieties2.OperatorModel
