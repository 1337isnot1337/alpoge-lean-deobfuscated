/- Reading edition
Defines the determinant of the complex-linear part of a real-linear map and Jacobian
factors of homeomorphisms, proving multiplicativity, identity normalization and a growth
assembly result.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework

set_option autoImplicit false
noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties2.OperatorModel
namespace selectionLocal
variable {n : ℕ}

def complexPartDet (A : E n →L[ℝ] E n) : ℂ := (toMatrix5 (A - complexLinearPart3 A)).det

theorem isComplexLinear_sub_lowerPart (X : E n →L[ℝ] E n) : isComplexLinear (X - complexLinearPart3 X) := fun y => by
  have e : I • I • y = -y := by rw [smul_smul, I_mul_I, neg_one_smul]
  funext i
  simp only [complexLinearPart3, complexStructure3, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, e, map_neg, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    Pi.neg_apply, smul_eq_mul, real_smul]
  push_cast
  linear_combination (1 / 2 * X (I • y) i) * I_mul_I

theorem complexMatrix_id : toMatrix5 (.id ℝ (E n)) = 1 := by
  ext i j
  simp [toMatrix5, Pi.single_apply, Matrix.one_apply]

theorem continuous_complexPartDet : Continuous (complexPartDet : (E n →L[ℝ] E n) → ℂ) := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  have h : ∀ v : E n, Continuous fun A : E n →L[ℝ] E n => A v := fun v => continuous_id.clm_apply continuous_const
  exact (continuous_apply i).comp ((h _).sub (((h _).add ((complexStructure3 n).continuous.comp (h _))).const_smul (1 / 2 : ℝ)))

section
variable (g : ComplexLinearPullFacts)
include g
theorem linearDet_comp_left {A : E n →L[ℝ] E n} (h : isComplexLinear A) (X : E n →L[ℝ] E n) : complexPartDet (A ∘L X) = (toMatrix5 A).det * complexPartDet X := by
  obtain ⟨-, -, a, b, -⟩ := (g n).1 A h
  rw [complexPartDet, (b X).1, ← ContinuousLinearMap.comp_sub, a, Matrix.det_mul, complexPartDet]
theorem linearDet_comp_right {A : E n →L[ℝ] E n} (h : isComplexLinear A) (X : E n →L[ℝ] E n) : complexPartDet (X ∘L A) = complexPartDet X * (toMatrix5 A).det := by
  rw [complexPartDet, (((g n).1 A h).2.2.2.1 X).2, ← ContinuousLinearMap.sub_comp, ((g n).1 _ (isComplexLinear_sub_lowerPart X)).2.2.1, Matrix.det_mul, complexPartDet]
theorem linearDet_id : complexPartDet (.id ℝ (E n)) = 1 := by
  rw [complexPartDet, ((g n).1 (.id ℝ _) fun _ => rfl).2.2.2.2.1, sub_zero, complexMatrix_id, Matrix.det_one]
end

variable {Z₀ Z : KahlerManifold n}
def chartJacobianDet (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) : ℂ :=
  complexPartDet (fderiv ℝ (chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm) (chartAt (E n) x x))

theorem jacobianDet_refl (g : ComplexLinearPullFacts) (d : HolomorphicChartLaws) (x : Z.M) : chartJacobianDet (Homeomorph.refl Z.M) x = 1 := by
  have := ((d n Z).2.1 x).1
  rw [toP, (chartAt (E n) x).left_inv (mem_chart_source _ x)] at this
  exact (congrArg complexPartDet this).trans (linearDet_id g)

theorem chartJacobianDet_mul_det (g : ComplexLinearPullFacts) (d : HolomorphicChartLaws) (Φ : Z₀.M ≃ₜ Z.M) {c₀ : ComplexChart n Z₀.M} {c : ComplexChart n Z.M} (h₀ : IsHolomorphicChart c₀) (h : IsHolomorphicChart c)
    {x : Z₀.M} (m₀ : x ∈ c₀.source) {ψ : E n → E n} {A : E n →L[ℝ] E n} (hψ : HasFDerivAt ψ A (c₀ x))
    (e : ∀ᶠ y in 𝓝 (c₀ x), Φ (c₀.symm y) ∈ c.source ∧ c (Φ (c₀.symm y)) = ψ y) :
    chartJacobianDet Φ x * (toMatrix5 (toP c₀ (c₀ x))).det = (toMatrix5 (toP c (c (Φ x)))).det * complexPartDet A := by
  obtain ⟨m, e₀⟩ := e.self_of_nhds
  rw [c₀.left_inv m₀] at m e₀
  have p := mem_chart_source (E n) x
  have li := (chartAt (E n) x).left_inv p
  have d1 : HasFDerivAt (c₀ ∘ (chartAt (E n) x).symm) (fromChartDeriv c₀ (c₀ x)) (chartAt (E n) x x) := by
    rw [fromChartDeriv, c₀.left_inv m₀]
    exact ((h₀ x x ⟨m₀, p⟩).2.restrictScalars ℝ).hasFDerivAt
  have d2 : HasFDerivAt (chartAt (E n) (Φ x) ∘ c.symm) (toP c (c (Φ x))) (c (Φ x)) := by
    rw [toP, c.left_inv m]
    exact ((h (Φ x) (Φ x) ⟨m, mem_chart_source _ _⟩).1.restrictScalars ℝ).hasFDerivAt
  have d3 := HasFDerivAt.comp (g := ψ) (g' := A) _ (by rwa [Function.comp_apply, li]) d1
  have hDeriv := HasFDerivAt.comp (g := chartAt (E n) (Φ x) ∘ c.symm) (g' := toP c (c (Φ x))) _
    (by rwa [Function.comp_apply, Function.comp_apply, li, ← e₀]) d3
  have t := (chartAt (E n) x).tendsto_symm p
  have q : chartAt (E n) (Φ x) ∘ Φ ∘ (chartAt (E n) x).symm =ᶠ[𝓝 (chartAt (E n) x x)]
      (chartAt (E n) (Φ x) ∘ c.symm) ∘ ψ ∘ c₀ ∘ (chartAt (E n) x).symm := by
    filter_upwards [t.eventually (c₀.open_source.mem_nhds m₀), t.eventually ((c₀.continuousAt m₀).eventually e)] with z a b
    rw [c₀.left_inv a] at b
    simp only [Function.comp_apply]
    rw [← b.2, c.left_inv b.1]
  obtain ⟨s₀, l₀⟩ := (d n Z₀).1 c₀ h₀
  have l := (l₀ _ (c₀.map_source m₀)).2
  rw [chartJacobianDet, q.fderiv_eq, hDeriv.fderiv, linearDet_comp_left g (((d n Z).1 c h).2 _ (c.map_source m)).1, linearDet_comp_right g l, mul_assoc, mul_assoc,
    ← Matrix.det_mul, ← ((g n).1 _ l).2.2.1, ((d n Z₀).2.2.1 c₀ s₀ _ (c₀.map_source m₀)).2.1, complexMatrix_id, Matrix.det_one, mul_one]

def Good (a : ℕ) (Γ₀ : Z₀.M → ℂ) (Γ : Z.M → ℂ) (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) : Prop :=
  ∃ (c₀ : ComplexChart n Z₀.M) (c : ComplexChart n Z.M) (l r : Z₀.M → ℂ), IsHolomorphicChart c₀ ∧ IsHolomorphicChart c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
    ContinuousAt l x ∧ ContinuousAt r x ∧ 0 < (r x).re ∧ ∀ᶠ x' in 𝓝 x, chartJacobianDet Φ x' * (toMatrix5 (toP c₀ (c₀ x'))).det =
      (toMatrix5 (toP c (c (Φ x')))).det * l x' ∧ (toMatrix5 (toP c₀ (c₀ x'))).det ≠ 0 ∧ chartJacobianDet Φ x' ^ a * Γ (Φ x') / Γ₀ x' = r x'

theorem global_of_pointwise {a : ℕ} {Γ₀ : Z₀.M → ℂ} {Γ : Z.M → ℂ} {Φ : Z₀.M ≃ₜ Z.M} (p : IsCoverDatum a Z₀ Γ₀) (h : ∀ x, Good a Γ₀ Γ Φ x) :
    twistedFunctionsCompatible a Γ₀ Γ Φ := by
  have d0 : ∀ x, chartJacobianDet Φ x ≠ 0 := fun x z => by
    obtain ⟨_, _, _, _, -, -, -, -, -, -, hRatio18, e⟩ := h x
    rw [← e.self_of_nhds.2.2, z, zero_pow p.1.ne', zero_mul, zero_div] at hRatio18
    exact lt_irrefl _ hRatio18
  refine ⟨fun x => (chartJacobianDet Φ x ^ a * Γ (Φ x) / Γ₀ x) ^ (a⁻¹ : ℂ) / chartJacobianDet Φ x, fun x => ⟨?_, ?_⟩⟩
  · have := (p.2 x).1
    have := d0 x
    rw [div_pow, cpow_nat_inv_pow _ p.1.ne']
    field_simp
  obtain ⟨c₀, c, l, r, h₀, h₁, m₀, m, cl, cr, hRatio18, e⟩ := h x
  have hlNeZero : ∀ᶠ x' in 𝓝 x, l x' ≠ 0 := e.mono fun x' q => right_ne_zero_of_mul (q.1 ▸ mul_ne_zero (d0 x') q.2.1)
  refine ⟨c₀, c, h₀, h₁, m₀, m,
    ((cr.cpow (continuousAt_const (y := (a⁻¹ : ℂ))) (Or.inl hRatio18)).div cl hlNeZero.self_of_nhds).congr ?_⟩
  filter_upwards [e, hlNeZero] with x' q z
  obtain ⟨hLeft, hMid, hRight⟩ := q
  have := d0 x'
  rw [hRight, Pi.div_apply, mul_div_assoc', div_div, hLeft, mul_div_mul_left _ _ (left_ne_zero_of_mul (hLeft ▸ mul_ne_zero this hMid))]

end selectionLocal
open selectionLocal

theorem jacobian_growth_of_hypotheses : ChartAnalysisLaws → powerFunctionLocalFacts → CoverFamilyLocallyConstant := by
  intro K hField n a B _ _ _ O Z s Φ Γ hs hp H
  have hpApplied := hp s s.2
  refine (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun t x => ∀ ht : t ∈ O, Good a (Γ s) (Γ t) (Φ ⟨t, ht⟩) x) fun x _ => ?_).mono
      fun t h ht => global_of_pointwise hpApplied fun x => h x trivial ht
  obtain ⟨D, c₀, c, φ, F, hDProp, hDBound, h₀, hc, hPhiSteps, cF, m, wittOrder, e⟩ := H x
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : E n × B → ℂ, Λ = fun q => complexPartDet (fderiv ℝ φ q ∘L ContinuousLinearMap.inl ℝ (E n) B) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : E n × B → ℂ, R = fun q => F q * Λ q ^ a / valid4 a (Γ s) c₀ q.1 := ⟨_, rfl⟩
  have hLambdaContAt : ∀ q ∈ D, ContinuousAt Λ q := fun q h => hΛ ▸ (continuous_complexPartDet.comp_continuousOn
    ((hPhiSteps.continuousOn_fderiv_of_isOpen hDProp (by simp)).clm_comp continuousOn_const)).continuousAt (hDProp.mem_nhds h)
  have hRContAt : ∀ x' ∈ c₀.source, ∀ t, (c₀ x', t) ∈ D → ContinuousAt R (c₀ x', t) := fun x' m t h => by
    obtain ⟨u, v, -⟩ := (hField n a _ _ hpApplied).1 c₀ x' h₀ m
    rw [hR]
    exact ((cF.continuousAt (hDProp.mem_nhds h)).mul ((hLambdaContAt _ h).pow a)).div
      (ContinuousAt.comp (g := valid4 a (Γ s) c₀) (f := Prod.fst) (x := (c₀ x', t)) u.self_of_nhds.continuousAt continuousAt_fst) v
  have key : ∀ (t : O), ∀ x' ∈ c₀.source, (c₀ x', t.1) ∈ D → chartJacobianDet (Φ t) x' * (toMatrix5 (toP c₀ (c₀ x'))).det =
      (toMatrix5 (toP (c t) (c t (Φ t x')))).det * Λ (c₀ x', t.1) ∧ (toMatrix5 (toP c₀ (c₀ x'))).det ≠ 0 ∧
        chartJacobianDet (Φ t) x' ^ a * Γ t (Φ t x') / Γ s x' = R (c₀ x', t.1) := fun t x' m h => by
    have k := chartJacobianDet_mul_det K.hGNonneg8 K.D1 (Φ t) h₀ (hc t) m (ψ := fun y => φ (y, t.1))
      (HasFDerivAt.comp (g := φ) (f := fun y => (y, t.1)) (c₀ x')
        ((hPhiSteps.contDiffAt (hDProp.mem_nhds h)).differentiableAt (by simp)).hasFDerivAt (hasFDerivAt_prodMk_left _ _))
      (((Continuous.prodMk_left t.1).continuousAt.eventually (hDProp.mem_nhds h)).mono fun y z => ⟨(e t y z).1, (e t y z).2.1⟩)
    replace k : chartJacobianDet (Φ t) x' * (toMatrix5 (toP c₀ (c₀ x'))).det = (toMatrix5 (toP (c t) (c t (Φ t x')))).det * Λ (c₀ x', t.1) := by
      rw [hΛ]
      exact k
    have v' : (toMatrix5 (toP c₀ (c₀ x'))).det ^ a ≠ 0 := left_ne_zero_of_mul ((hField n a _ _ hpApplied).1 c₀ x' h₀ m).2.1
    obtain ⟨e1, e2, hEqRest⟩ := e t _ h
    rw [c₀.left_inv m] at e1 e2
    refine ⟨k, fun z => v' (by rw [z, zero_pow hpApplied.1.ne']), ?_⟩
    rw [hR]
    simp only
    rw [← hEqRest, ← e2, valid4, valid4, c₀.left_inv m, (c t).left_inv e1, mul_right_comm, ← mul_pow, ← k, mul_pow, mul_comm (chartJacobianDet _ _ ^ a) (_ ^ a),
      mul_assoc, mul_div_mul_left _ _ v']
  have r1 : R (c₀ x, s.1) = 1 := by
    rw [← (key s x m wittOrder).2.2, hs, jacobianDet_refl K.hGNonneg8 K.D1, one_pow, one_mul]
    exact div_self (hpApplied.2 x).1
  have T₀ : Tendsto (fun z : B × (Z s).M => z.2) (𝓝 (s.1, x)) (𝓝 x) := continuousAt_snd
  have T₁ : Tendsto (fun z : B × (Z s).M => z.1) (𝓝 (s.1, x)) (𝓝 s.1) := continuousAt_fst
  have T : Tendsto (fun z : B × (Z s).M => (c₀ z.2, z.1)) (𝓝 (s.1, x)) (𝓝 (c₀ x, s.1)) :=
    ((c₀.continuousAt m).tendsto.comp T₀).prodMk_nhds T₁
  have pos : ∀ᶠ q in 𝓝 (c₀ x, s.1), 0 < (R q).re :=
    (continuous_re.continuousAt.comp (hRContAt x m _ wittOrder)).tendsto.eventually_const_lt (by rw [Function.comp_apply, r1]; exact zero_lt_one)
  filter_upwards [T₀.eventually (c₀.open_source.mem_nhds m), T.eventually (hDProp.mem_nhds wittOrder), T.eventually pos]
    with z m' h hRatio18 ht
  have T' : ContinuousAt (fun x' => (c₀ x', z.1)) z.2 := (c₀.continuousAt m').prodMk continuousAt_const
  refine ⟨c₀, c ⟨_, ht⟩, fun x' => Λ (c₀ x', z.1), fun x' => R (c₀ x', z.1), h₀, hc _, m', ?_,
    (hLambdaContAt _ h).tendsto.comp T', (hRContAt _ m' _ h).tendsto.comp T', hRatio18, ?_⟩
  · have := (e ⟨_, ht⟩ _ h).1
    rwa [c₀.left_inv m'] at this
  · filter_upwards [c₀.open_source.mem_nhds m', T'.eventually (hDProp.mem_nhds h)] with x' a b
    exact key ⟨_, ht⟩ x' a b

end ProjectiveVarieties2.OperatorModel
