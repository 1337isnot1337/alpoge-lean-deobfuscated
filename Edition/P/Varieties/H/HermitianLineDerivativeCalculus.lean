/- Reading edition
Provides line-derivative rules for the Hermitian pairing x̄·y, products and analytic maps,
sesquilinearity lemmas, and nonvanishing of norms at immersion points, assembled into
consequences of immersion metric facts.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework
set_option autoImplicit false

noncomputable section
open Filter Topology Complex Matrix
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel
namespace tangentDeriv
variable {n N : ℕ} {y v : E n}

theorem hasLineDerivAt_gram {f g : E n → E N} {f' g' : E N} (hf : HasLineDerivAt ℝ f f' y v) (hg : HasLineDerivAt ℝ g g' y v) :
    HasLineDerivAt ℝ (fun z => pairing2 (f z) (g z)) (pairing2 f' (g y) + pairing2 (f y) g') y v := by
  have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hasDerivAt_pi.1 hf i).star.fun_mul (hasDerivAt_pi.1 hg i)
  simp only [zero_smul, add_zero, Finset.sum_add_distrib] at this
  exact this

theorem has_line_deriv_mul {f g : E n → ℂ} {f' g' : ℂ} (hf : HasLineDerivAt ℝ f f' y v) (hg : HasLineDerivAt ℝ g g' y v) :
    HasLineDerivAt ℝ (fun z => f z * g z) (f' * g y + f y * g') y v := by
  have := HasDerivAt.fun_mul hf hg
  simp only [zero_smul, add_zero] at this
  exact this

theorem has_line_deriv_of_analytic {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} (h : AnalyticAt ℂ f y) (v : E n) :
    HasLineDerivAt ℝ f (fderiv ℂ f y v) y v := (h.differentiableAt.hasFDerivAt.restrictScalars ℝ).hasLineDerivAt v

theorem hasLineDerivAt_apply {c : E n → E n →L[ℂ] E N} {c' : E n →L[ℂ] E N} {w : E n → E n} {w' : E n} (hc : HasLineDerivAt ℝ c c' y v)
    (hw : HasLineDerivAt ℝ w w' y v) : HasLineDerivAt ℝ (fun z => c z (w z)) (c' (w y) + c y w') y v := by
  have := ((ContinuousLinearMap.restrictScalarsL ℂ (E n) (E N) ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc).clm_apply hw
  simp only [Function.comp, zero_smul, add_zero] at this
  exact this

theorem herm_inner_smul_left (c : ℂ) (a b : E N) : pairing2 (c • a) b = star c * pairing2 a b := by rw [pairing2, pairing2, star_smul, smul_dotProduct, smul_eq_mul]
theorem herm_inner_smul_right (c : ℂ) (a b : E N) : pairing2 a (c • b) = c * pairing2 a b := by rw [pairing2, pairing2, dotProduct_smul, smul_eq_mul]
theorem gram_add (a b b' : E N) : pairing2 a (b + b') = pairing2 a b + pairing2 a b' := dotProduct_add _ _ _
theorem gram_sub (a b b' : E N) : pairing2 a (b - b') = pairing2 a b - pairing2 a b' := dotProduct_sub _ _ _
theorem gram_self_ne_zero3 {p : E n → E N} (h : IsConeImmersionAt p y) : pairing2 (p y) (p y) ≠ 0 := fun z =>
  one_ne_zero (h.2 1 0 (by rw [one_smul, map_zero, add_zero]; open scoped ComplexOrder in exact dotProduct_star_self_eq_zero.1 z)).1
theorem clear {x a b : E N} (h : pairing2 x x ≠ 0) : fubiniStudyForm x a b = (pairing2 b a * pairing2 x x - pairing2 x a * pairing2 b x) / pairing2 x x ^ 2 := by
  rw [fubiniStudyForm]; field_simp
end tangentDeriv
open tangentDeriv

theorem immersion_metric_consequence : pullbackMetricFacts → tangentProjectionDerivative := by
  intro fs n N p Y y u u' hp hY
  obtain ⟨ev, -, -, -, -, hTangent, -⟩ := fs n N p Y y hp
  have z0 : ∀ z, IsConeImmersionAt p z → ∀ a, pairing2 (fderiv ℂ p z a) (Y z - fderiv ℂ p z (tangentProjection2 p Y z)) * pairing2 (p z) (p z) -
      pairing2 (p z) (Y z - fderiv ℂ p z (tangentProjection2 p Y z)) * pairing2 (fderiv ℂ p z a) (p z) = 0 := fun z hz a => by
    have := ((fs n N p Y z hz).2.2.2.2.1 _).1 rfl a
    rw [clear (gram_self_ne_zero3 hz)] at this
    exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (gram_self_ne_zero3 hz))
  have hw := ((hTangent (hY.contDiffAt.restrict_scalars ℝ)).differentiableAt (by simp)).hasFDerivAt
  have hq : AnalyticAt ℂ (fun z => fderiv ℂ p z u') y :=
    ((ContinuousLinearMap.apply ℂ (E N) u').analyticAt _).comp hp.1.fderiv
  have hV := fun v => HasDerivAt.fun_sub (has_line_deriv_of_analytic hY v) (hasLineDerivAt_apply (has_line_deriv_of_analytic hp.1.fderiv v) (hw.hasLineDerivAt v))
  have key := fun v => HasDerivAt.unique
    (HasDerivAt.fun_sub (has_line_deriv_mul (hasLineDerivAt_gram (g := fun z => Y z - fderiv ℂ p z (tangentProjection2 p Y z)) (has_line_deriv_of_analytic hq v) (hV v)) (hasLineDerivAt_gram (has_line_deriv_of_analytic hp.1 v) (has_line_deriv_of_analytic hp.1 v)))
      (has_line_deriv_mul (hasLineDerivAt_gram (g := fun z => Y z - fderiv ℂ p z (tangentProjection2 p Y z)) (has_line_deriv_of_analytic hp.1 v) (hV v)) (hasLineDerivAt_gram (has_line_deriv_of_analytic hq v) (has_line_deriv_of_analytic hp.1 v))))
    (((hasFDerivAt_const (𝕜 := ℝ) (0 : ℂ) y).congr_of_eventuallyEq (ev.mono fun z hz => z0 z hz u')).hasLineDerivAt v)
  have hKeyU := key u
  have hKeyIU := key (I • u)
  have a1 := z0 y hp u
  have a2 := z0 y hp u'
  have hDbar : complexLinearPart3 (fderiv ℝ (tangentProjection2 p Y) y) u = (1 / 2 : ℂ) • (fderiv ℝ (tangentProjection2 p Y) y u + I • fderiv ℝ (tangentProjection2 p Y) y (I • u)) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp, Complex.coe_smul]
    rfl
  rw [clear (gram_self_ne_zero3 hp), clear (gram_self_ne_zero3 hp), hDbar]
  congr 1
  generalize Y y - fderiv ℂ p y (tangentProjection2 p Y y) = V at *
  simp only [map_smul, map_add, _root_.smul_apply, _root_.zero_apply, herm_inner_smul_left, herm_inner_smul_right, gram_add, gram_sub,
    star_def, conj_I] at hKeyU hKeyIU ⊢
  refine mul_left_cancel₀ (gram_self_ne_zero3 hp) ?_
  have hII := I_mul_I
  grind

end ProjectiveVarieties2.OperatorModel
