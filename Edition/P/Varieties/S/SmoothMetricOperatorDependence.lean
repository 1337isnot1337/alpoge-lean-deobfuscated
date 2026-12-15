/- Reading edition
Collects smoothness lemmas for determinants, inverses of positive definite matrices,
conjugated metrics and polynomial operator expressions, assembling them into smooth
dependence of metric-built operators and an endomorphism field representation.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
set_option autoImplicit false
noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties2.OperatorModel
namespace auxInput10
section
variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} {y : B}
theorem smooth_fderiv_cont_diff_at {φ : B → B} (h : ContDiffAt ℝ ∞ φ y) : ContDiffAt ℝ ∞ (fderiv ℝ φ) y := h.fderiv_right (le_of_eq rfl)
theorem contDiffAt_gamma_conjugate {Γ : (B →L[ℝ] B) → V →L[ℂ] V} (hΓ : ContDiff ℝ ∞ Γ) {φ ψ : B → B} {R : B → V →L[ℂ] V} (h1 : ContDiffAt ℝ ∞ φ y) (h2 : ContDiffAt ℝ ∞ ψ (φ y))
    (h3 : ContDiffAt ℝ ∞ R (φ y)) : ContDiffAt ℝ ∞ (fun y => Γ (fderiv ℝ φ y) * R (φ y) * Γ (fderiv ℝ ψ (φ y))) y :=
  ((hΓ.contDiffAt.comp y (smooth_fderiv_cont_diff_at h1)).mul (h3.comp y h1)).mul (hΓ.contDiffAt.comp y ((smooth_fderiv_cont_diff_at h2).comp y h1))
variable {g : B → Matrix (Fin n) (Fin n) ℂ}
theorem contDiffAt_metric_pullback_entry {A : B → (Fin n → ℂ) →L[ℝ] Fin n → ℂ} (hA : ContDiffAt ℝ ∞ A y) (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (j k : Fin n) :
    ContDiffAt ℝ ∞ (fun z => ((Matrix.of fun i j => A z (Pi.single j 1) i)ᵀ * g z * (Matrix.of fun i j => A z (Pi.single j 1) i).map (starRingEnd ℂ)) j k) y := by
  have e : ∀ i j, ContDiffAt ℝ ∞ (fun z => A z (Pi.single j 1) i) y := fun i j => contDiffAt_pi.1 (hA.clm_apply contDiffAt_const) i
  simp only [Matrix.mul_apply, transpose_apply, Matrix.map_apply, of_apply]
  exact ContDiffAt.sum fun l _ => (ContDiffAt.sum fun i _ => (e i j).mul (hg i l)).mul (conjCLE.contDiff.contDiffAt.comp y (e l k))
theorem cont_diff_at_det (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) : ContDiffAt ℝ ∞ (fun z => (g z).det) y := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hg _ _)
theorem contDiffAt_inv_entry (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (p : (g y).PosDef) (j k : Fin n) : ContDiffAt ℝ ∞ (fun z => (g z)⁻¹ j k) y := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((cont_diff_at_det hg).inv p.det_pos.ne').mul (cont_diff_at_det fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hg a b
theorem cont_diff_at_const_smul (c : ℂ) {X : B → V →L[ℂ] V} (h : ContDiffAt ℝ ∞ X y) : ContDiffAt ℝ ∞ (fun z => c • X z) y := h.const_smul c
theorem cont_diff_at_smul_double_sum {f : B → Fin n → Fin n → ℂ} (hf : ∀ j k, ContDiffAt ℝ ∞ (fun z => f z j k) y) (c : ℂ) (X : Fin n → Fin n → V →L[ℂ] V) :
    ContDiffAt ℝ ∞ (fun z => c • ∑ j, ∑ k, f z j k • X j k) y :=
  cont_diff_at_const_smul c (ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => (hf j k).smul contDiffAt_const)
theorem cont_diff_at_poly_eval_sum {T : B → V →L[ℂ] V} (h : ContDiffAt ℝ ∞ T y) (s : Finset ℕ) (c : ℕ → ℂ) (p : ℕ → Polynomial ℂ) :
    ContDiffAt ℝ ∞ (fun z => ∑ k ∈ s, c k • Polynomial.aeval (T z) (p k)) y := by
  simp only [Polynomial.aeval_eq_sum_range]
  exact ContDiffAt.sum fun k _ => cont_diff_at_const_smul _ (ContDiffAt.sum fun i _ => cont_diff_at_const_smul _ (h.pow i))
theorem continuousOn_posDef_of_contDiffAt {σ : Matrix (Fin n) (Fin n) ℂ → V →L[ℂ] V} (h : ∀ y : Fin n → Fin n → ℂ, (∀ j k, ContDiffAt ℝ ∞ (fun z : Fin n → Fin n → ℂ => Matrix.of z j k) y) →
    (Matrix.of y).PosDef → ContDiffAt ℝ ∞ (fun z => σ (Matrix.of z)) y) : ContinuousOn σ {g | g.PosDef} := fun g p =>
  (h g (fun j k => contDiffAt_pi.1 (contDiffAt_pi.1 contDiffAt_id j) k) p).continuousAt.continuousWithinAt
theorem eventually_of_chart_overlap {M : Type} [TopologicalSpace M] (c c' : OpenPartialHomeomorph M B) {x : M} (h : x ∈ c.source) (h' : x ∈ c'.source) {P : B → Prop}
    (p : ∀ x ∈ c.source ∩ c'.source, P (c x)) : ∀ᶠ y in 𝓝 (c x), P y := by
  filter_upwards [(c.isOpen_inter_preimage_symm c'.open_source).mem_nhds ⟨c.map_source h, by simpa [c.left_inv h] using h'⟩] with y m
  exact c.right_inv m.1 ▸ p _ ⟨c.map_target m.1, m.2⟩
theorem mul_mul_eq_of_intertwine {R : Type} [Monoid R] {a b X Y : R} (i : a * b = 1) (h : a * X = Y * a) : a * X * b = Y := by rw [h, mul_assoc, i, mul_one]
end

variable {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ} (G : FormFiberModel n V) {g : B → SquareMatrix n} {y : B}
theorem cont_diff_at_metric_operators (hg : ∀ j k, ContDiffAt ℝ ∞ (fun z => g z j k) y) (p : (g y).PosDef) :
    ContDiffAt ℝ ∞ (fun z => G.L (g z)) y ∧ ContDiffAt ℝ ∞ (fun z => G.Λ (g z)) y ∧ ContDiffAt ℝ ∞ (fun z => G.σ (g z)) y := by
  have h1 : ContDiffAt ℝ ∞ (fun z => G.L (g z)) y := cont_diff_at_smul_double_sum (f := fun z j k => g z j k) hg I fun j k => G.a j * G.b k
  have h2 : ContDiffAt ℝ ∞ (fun z => G.Λ (g z)) y := cont_diff_at_smul_double_sum (f := fun z j k => (g z)⁻¹ k j) (fun j k => contDiffAt_inv_entry hg p k j) (-I) fun j k => G.b' k * G.a' j
  have h3 : ContDiffAt ℝ ∞ (fun z => G.T (g z)) y := contDiffAt_const.add (cont_diff_at_const_smul I (h1.sub h2))
  exact ⟨h1, h2, cont_diff_at_poly_eval_sum h3 (Finset.range (n + 1)) (fun k => (-1) ^ k) fun k => Lagrange.basis (Finset.range (n + 1)) (sl2Weight n) k⟩
end auxInput10
open auxInput10

theorem endomorphism_field_representation_of_charts : BaseLaws2 → HolomorphicChartLaws → ChartTransitionCompatibility → endomorphismFieldRepresentation := by
  intro l d1 d3 n V _ _ _ G Z
  obtain ⟨c1, -, finiteness_branch_of_auxiliary_results, slotLabels, -⟩ := d1 n Z
  obtain ⟨g1, g2, hComp10, -, -, hGLe4⟩ := l.G2 n V G
  obtain ⟨-, -, -, hFirstTerm, hPowMem, kTwo, -⟩ := l.contractionIds n V G
  have one_le_I_two : ∀ c : ComplexChart n Z.M, IsOrientedSmoothChart c → ∀ y ∈ c.target, G.Γ (toP c y) * G.Γ (fromChartDeriv c y) = 1 := fun c s y m => by rw [← g2, (finiteness_branch_of_auxiliary_results c s y m).2.1, g1]
  have alpha_add_three_le_two_pow_I_two : ∀ c : ComplexChart n Z.M, IsOrientedSmoothChart c → ∀ y ∈ c.target, G.Γ (fromChartDeriv c y) * G.Γ (toP c y) = 1 := fun c s y m => by rw [← g2, (finiteness_branch_of_auxiliary_results c s y m).1, g1]
  have segre_closed_of_polynomial_maps : ∀ (a : Z.M → V →L[ℂ] V) (c : ComplexChart n Z.M), IsOrientedSmoothChart c → ∀ y ∈ c.target, (∃ c', IsOrientedSmoothChart c' ∧ c.symm y ∈ c'.source ∧ ContDiffAt ℝ ∞ (G.chartOperator a c') (c' (c.symm y))) →
      ContDiffAt ℝ ∞ (G.chartOperator a c) y := by
    rintro a c s y m ⟨c', s', m', h⟩
    have h1 := (slotLabels c c' s s' _ ⟨c.map_target m, m'⟩).1
    have e := eventually_of_chart_overlap c c' (c.map_target m) m' (P := fun y => G.chartOperator a c y =
        G.Γ (fderiv ℝ (c' ∘ c.symm) y) * G.chartOperator a c' ((c' ∘ c.symm) y) * G.Γ (fderiv ℝ (c ∘ c'.symm) ((c' ∘ c.symm) y))) fun x k => by
      simp only [Function.comp_apply, FormFiberModel.chartOperator, c.left_inv k.1, c'.left_inv k.2, (slotLabels c c' s s' x k).2.2.1, (slotLabels c' c s' s x k.symm).2.2.2.1, g2, mul_assoc, translateWitt]
    rw [c.right_inv m] at h1 e
    exact (contDiffAt_gamma_conjugate hComp10 h1 (slotLabels c' c s' s _ ⟨m', c.map_target m⟩).1 h).congr_of_eventuallyEq e
  have loc : ∀ a : Z.M → V →L[ℂ] V, (∀ c : ComplexChart n Z.M, IsHolomorphicChart c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (G.chartOperator a c) y) → IsLocallySmoothRep (G.chartOperator a) := fun a h x =>
    ⟨_, Z.holomorphic x, mem_chart_source _ x, eventually_of_mem (chart_target_mem_nhds _ x) (h _ (Z.holomorphic x))⟩
  have hFactor7 : ∀ (a : Z.M → V →L[ℂ] V) (F : ComplexChart n Z.M → E n → V →L[ℂ] V), (∀ c, IsHolomorphicChart c → ∀ y ∈ c.target, G.chartOperator a c y = F c y ∧ ContDiffAt ℝ ∞ (F c) y) →
      IsLocallySmoothRep (G.chartOperator a) := fun a F h => loc a fun c s y m => (h c s y m).2.congr_of_eventuallyEq (eventually_of_mem (c.open_target.mem_nhds m) fun z k => (h c s z k).1)
  have limitForm : ∀ c : ComplexChart n Z.M, IsOrientedSmoothChart c → ∀ y ∈ c.target, G.chartOperator (fun _ => G.h) c y = G.h := fun c s y m => mul_mul_eq_of_intertwine (one_le_I_two c s y m) (by
    rw [kTwo, mul_sub, sub_mul, (hFirstTerm (toP c y) (.id ℝ _) (.id ℝ _) rfl).1, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
  have exponentR : ∀ c : ComplexChart n Z.M, IsHolomorphicChart c → ∀ y ∈ c.target, G.chartOperator (fun _ => G.N) c y = G.N := fun c s y m => mul_mul_eq_of_intertwine (one_le_I_two c (c1 c s).1 y m) (by
    rw [hPowMem, mul_smul_comm, smul_mul_assoc, (hFirstTerm (toP c y) (complexStructure3 n) (complexStructure3 n) (ContinuousLinearMap.ext fun w => (((c1 c s).2 y m).1 w).symm)).1])
  have satisfies_zero_iff_complex := fun (c : ComplexChart n Z.M) (s : IsHolomorphicChart c) y (m : y ∈ c.target) =>
    (l.lefschetzTriple n V G _ (Z.pos (c.symm y))).2.2.2.2.2.2.2 (toP c y) ((c1 c s).2 y m).1 (finiteness_branch_of_auxiliary_results c (c1 c s).1 y m).2.2.ne'
  have scaleOfGrowthBound : ∀ c : ComplexChart n Z.M, IsHolomorphicChart c → ∀ y ∈ c.target, ∀ j k, ContDiffAt ℝ ∞ (fun z => chartMetric Z.g c z j k) y := fun c s y m j k => by
    obtain ⟨c', θ, s', m', p⟩ := Z.distancePotential (c.symm y)
    have h1 := (slotLabels c c' (c1 c s).1 (c1 c' s').1 _ ⟨c.map_target m, m'⟩).1
    have e := eventually_of_chart_overlap c c' (c.map_target m) m' (P := fun y => chartMetric Z.g c y j k = pull (fderiv ℝ (c' ∘ c.symm) y) (chartMetric Z.g c' ((c' ∘ c.symm) y)) j k) fun x q => by
      rw [Function.comp_apply, c.left_inv q.1, (d3 n Z c c' x s s' q.1 q.2).2.2.2]
      rfl
    rw [c.right_inv m] at h1 e
    have h2 := ((l.E8 n V G).1 _ θ _ p).self_of_nhds.1
    exact (contDiffAt_metric_pullback_entry (g := fun z => chartMetric Z.g c' ((c' ∘ c.symm) z)) (smooth_fderiv_cont_diff_at h1) (fun a b => ContDiffAt.comp (g := fun z => chartMetric Z.g c' z a b) y (h2 a b) h1) j k).congr_of_eventuallyEq e
  have rhoLinear : ∀ c : ComplexChart n Z.M, IsHolomorphicChart c → ∀ y ∈ c.target, G.chartOperator (fun x => G.L (Z.g x)) c y = G.L (chartMetric Z.g c y) ∧ G.chartOperator (fun x => G.Λ (Z.g x)) c y = G.Λ (chartMetric Z.g c y) ∧
      G.chartOperator (fun x => G.σ (Z.g x)) c y = G.σ (chartMetric Z.g c y) := fun c s y m =>
    ⟨mul_mul_eq_of_intertwine (one_le_I_two c (c1 c s).1 y m) (satisfies_zero_iff_complex c s y m).2.2.1, mul_mul_eq_of_intertwine (one_le_I_two c (c1 c s).1 y m) (satisfies_zero_iff_complex c s y m).2.2.2.1, mul_mul_eq_of_intertwine (one_le_I_two c (c1 c s).1 y m) (satisfies_zero_iff_complex c s y m).2.2.2.2⟩
  have hSTrans := fun (c : ComplexChart n Z.M) (s : IsHolomorphicChart c) y (m : y ∈ c.target) => cont_diff_at_metric_operators G (g := chartMetric Z.g c) (scaleOfGrowthBound c s y m) (satisfies_zero_iff_complex c s y m).1
  refine ⟨fun a h => loc a fun c s y m => segre_closed_of_polynomial_maps a c (c1 c s).1 y m (h _), fun c s y m => ⟨fun a => ⟨fun h => segre_closed_of_polynomial_maps a c s y m ?_, fun u => ?_, fun a' => ?_⟩,
    mul_mul_eq_of_intertwine (one_le_I_two c s y m) ((mul_one _).trans (one_mul _).symm), limitForm c s y m, fun η => mul_mul_eq_of_intertwine (one_le_I_two c s y m) (G.conj4 _ _)⟩, fun c s y m => ?_, ?_, continuousOn_posDef_of_contDiffAt fun y h p => (cont_diff_at_metric_operators G h p).2.2⟩
  · obtain ⟨c', s', m', h'⟩ := h (c.symm y)
    exact ⟨c', (c1 c' s').1, m', h'.self_of_nhds⟩
  · have e : G.Γ (fromChartDeriv c y) (G.Γ (toP c y) (u (c.symm y))) = u (c.symm y) := DFunLike.congr_fun (alpha_add_three_le_two_pow_I_two c s y m) _
    change G.Γ (toP c y) (a (c.symm y) (u (c.symm y))) = G.Γ (toP c y) (a (c.symm y) (G.Γ (fromChartDeriv c y) (G.Γ (toP c y) (u (c.symm y)))))
    rw [e]
  · simp only [FormFiberModel.chartOperator, Pi.mul_apply, mul_assoc]
    rw [← mul_assoc (G.Γ (fromChartDeriv c y)), alpha_add_three_le_two_pow_I_two c s y m, one_mul]
  · have i := one_le_I_two c (c1 c s).1 y m
    have lin := ((c1 c s).2 y m).1
    have t := (finiteness_branch_of_auxiliary_results c (c1 c s).1 y m).1
    refine ⟨(satisfies_zero_iff_complex c s y m).1, scaleOfGrowthBound c s y m, exponentR c s y m, (rhoLinear c s y m).1, (rhoLinear c s y m).2.1, (rhoLinear c s y m).2.2, fun μ => ?_, fun w => mul_mul_eq_of_intertwine i ?_, fun Ω => ?_⟩
    · have := (hFirstTerm (toP c y) (μ (c.symm y)) (chartEndo μ c y) (by rw [chartEndo, ← ContinuousLinearMap.comp_assoc, t, ContinuousLinearMap.id_comp])).2 lin
      exact ⟨mul_mul_eq_of_intertwine i this.1, mul_mul_eq_of_intertwine i this.2⟩
    · have e : toP c y (chartVector w c y) = w (c.symm y) := DFunLike.congr_fun t _
      have := (hGLe4 _ lin).2.2.1 (chartVector w c y)
      rwa [e] at this
    · change G.Γ (toP c y) (Ω (c.symm y) • G.top) = _
      rw [map_smul, (hGLe4 _ lin).1, smul_smul, mul_comm]
      rfl
  · simp only [List.forall_mem_cons]
    exact ⟨hFactor7 _ (fun _ _ => G.N) fun c s y m => ⟨exponentR c s y m, contDiffAt_const⟩, hFactor7 _ (fun _ _ => G.h) fun c s y m => ⟨limitForm c (c1 c s).1 y m, contDiffAt_const⟩,
      hFactor7 _ (fun c y => G.L (chartMetric Z.g c y)) fun c s y m => ⟨(rhoLinear c s y m).1, (hSTrans c s y m).1⟩, hFactor7 _ (fun c y => G.Λ (chartMetric Z.g c y)) fun c s y m => ⟨(rhoLinear c s y m).2.1, (hSTrans c s y m).2.1⟩,
      hFactor7 _ (fun c y => G.σ (chartMetric Z.g c y)) fun c s y m => ⟨(rhoLinear c s y m).2.2, (hSTrans c s y m).2.2⟩, fun _ h => absurd h List.not_mem_nil⟩
end ProjectiveVarieties2.OperatorModel
