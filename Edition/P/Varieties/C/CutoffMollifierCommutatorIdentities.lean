/- Reading edition
Shows that smooth compactly supported functions stay so under cutoff multiplication,
products and differences, and derives Leibniz and commutator identities for
chart-localized operators that express the smoothing family as a sum of local
mollifications.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel.MaskPayloadIndex
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : FormFiberModel n V} {Z : KahlerManifold n}
  {A A' : Set (E n)} {χ : E n → ℝ} {α β : E n → V →L[ℂ] V} {f f' : E n → V} {c : ComplexChart n Z.M} {F F₁ F₂ : (E n → V) → E n → V}

abbrev cutoffMul (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (χ : E n → ℝ) : E n → V →L[ℂ] V := fun y => χ y • 1
def cutoffDerivOp (G : FormFiberModel n V) (χ : E n → ℝ) : E n → V →L[ℂ] V := fun y => G.e (fderiv ℝ (fun z => (χ z : ℂ)) y)
def IsCompatible3 (F : (E n → V) → E n → V) : Prop := ∀ A f, IsTestFunction A f → (∃ A', IsTestFunction A' (F f)) ∧
  ∀ A' f' (a : ℂ), IsTestFunction A' f' → F (a • f + f') = a • F f + F f'

theorem uniformizationHoms_of_bounded {M : ℝ} (h : boundedLocalOperator F M) : IsCompatible3 F := fun A f hf => ⟨(h A f hf).1, (h A f hf).2.2⟩
theorem compactSupp_cutoffScalar (h : IsTestFunction A χ) : IsTestFunction A (cutoffMul V χ) :=
  ⟨h.1, h.2.1.smul contDiff_const, fun y hy => by simp only [cutoffMul, h.2.2 y hy, zero_smul]⟩
theorem contDiff_ofReal_comp2 (h : IsTestFunction A χ) : ContDiff ℝ ∞ fun z => (χ z : ℂ) := ofRealCLM.contDiff.comp h.2.1
theorem compactSupp_cutoffSymbol (h : IsTestFunction A χ) : IsTestFunction A (cutoffDerivOp G χ) := by
  refine ⟨h.1, (G.e.restrictScalars ℝ).contDiff.comp (contDiff_infty_iff_fderiv.1 (contDiff_ofReal_comp2 h)).2, fun y hy => ?_⟩
  have : (fun z => (χ z : ℂ)) =ᶠ[𝓝 y] fun _ => 0 :=
    Filter.mem_of_superset (h.1.isClosed.isOpen_compl.mem_nhds hy) fun z hz => by simp [h.2.2 z hz]
  simp only [cutoffDerivOp, this.fderiv_eq, fderiv_fun_const, Pi.zero_apply, map_zero]
theorem contDiff_apply_family (h : ContDiff ℝ ∞ α) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun y => α y (f y) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp h).clm_apply hf
theorem compactSupp_apply_family (h : IsTestFunction A α) (hf : ContDiff ℝ ∞ f) : IsTestFunction A fun y => α y (f y) :=
  ⟨h.1, contDiff_apply_family h.2.1 hf, fun y hy => by simp only [h.2.2 y hy, ContinuousLinearMap.zero_apply]⟩
theorem contDiff_mul_family (h : ContDiff ℝ ∞ α) (h' : ContDiff ℝ ∞ β) : ContDiff ℝ ∞ fun y => α y * β y :=
  (((ContinuousLinearMap.compL ℂ V V V).bilinearRestrictScalars ℝ).contDiff.comp h).clm_apply h'
theorem compactSupp_mul_family (h : IsTestFunction A α) (h' : ContDiff ℝ ∞ β) : (IsTestFunction A fun y => α y * β y) ∧ IsTestFunction A fun y => β y * α y :=
  ⟨⟨h.1, contDiff_mul_family h.2.1 h', fun y hy => by simp only [h.2.2 y hy, zero_mul]⟩,
    h.1, contDiff_mul_family h' h.2.1, fun y hy => by simp only [h.2.2 y hy, mul_zero]⟩
theorem compactSupp_sub (h : IsTestFunction A f) (h' : IsTestFunction A' f') : IsTestFunction (A ∪ A') fun y => f y - f' y :=
  ⟨h.1.union h'.1, h.2.1.sub h'.2.1, fun y hy => by
    simp only [h.2.2 y fun q => hy (Or.inl q), h'.2.2 y fun q => hy (Or.inr q), sub_zero]⟩
theorem fullOperator_smul_add (h : IsTestFunction A f) (h' : IsTestFunction A' f') (a : ℂ) : G.fullOperator (a • f + f') = a • G.fullOperator f + G.fullOperator f' := by
  funext y
  have e : fderiv ℝ (a • f + f') y = a • fderiv ℝ f y + fderiv ℝ f' y :=
    (((h.2.1.differentiable (by simp) y).hasFDerivAt.const_smul a).add (h'.2.1.differentiable (by simp) y).hasFDerivAt).fderiv
  have hz : ∀ j, holomorphicPartial j (a • f + f') y = a • holomorphicPartial j f y + holomorphicPartial j f' y := fun j => by
    simp only [holomorphicPartial, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module
  have hb : ∀ j, antiholomorphicPartial j (a • f + f') y = a • antiholomorphicPartial j f y + antiholomorphicPartial j f' y := fun j => by
    simp only [antiholomorphicPartial, e, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply]
    module
  simp only [FormFiberModel.fullOperator, FormFiberModel.delOp, FormFiberModel.zerothOrderOp, hz, hb, map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    Pi.add_apply, Pi.smul_apply, smul_add]
  abel
theorem ext_add (f f' : E n → V) : G.ext c (fun y => f y + f' y) = G.ext c f + G.ext c f' := by
  funext x
  by_cases h : x ∈ c.source
  · simp only [FormFiberModel.ext, Pi.add_apply, Set.indicator_of_mem h, map_add]
  · simp only [FormFiberModel.ext, Pi.add_apply, Set.indicator_of_notMem h, add_zero]
theorem localOp_add_of_eq {u : Z.M → V} (h : F (fun z => β z (G.rep u c z)) = F₁ (fun z => β z (G.rep u c z)) + F₂ fun z => β z (G.rep u c z)) :
    chartConjugate G c α F β u = chartConjugate G c α F₁ β u + chartConjugate G c α F₂ β u := by
  unfold chartConjugate
  rw [h, ← ext_add]
  simp only [Pi.add_apply, map_add]
theorem localOp_congr_of_eq {u : Z.M → V} (h : F (fun z => β z (G.rep u c z)) = F₁ fun z => β z (G.rep u c z)) :
    chartConjugate G c α F β u = chartConjugate G c α F₁ β u := by
  unfold chartConjugate
  rw [h]
theorem one_div_succ_pos (k : ℕ) : (1 / ((k : ℝ) + 1)) > 0 := by positivity
theorem le_abs_mul_l2Norm {a C : ℝ} (h : a ≤ C * l2Norm f) : a ≤ |C| * l2Norm f := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))

variable [FiniteDimensional ℂ V] (H : ChartAnalysisLaws) (K : SectionHilbertModel G Z)
include H

theorem compactSupp_operator_apply (h : IsTestFunction A f) : IsTestFunction A (G.fullOperator f) := by
  obtain ⟨κ, hκ⟩ := H.integralEstimate.1 n
  obtain ⟨C, h5⟩ := H.integralEstimate.2 n V G κ hκ
  exact (h5 1 one_pos A f h).2.2.2.2.1
theorem bounded_operator_comp {C : ℝ} (hF : IsCompatible3 F) (h : ∀ A f, IsTestFunction A f → l2Norm (G.fullOperator (F f)) ≤ C * l2Norm f) : boundedLocalOperator (fun f => G.fullOperator (F f)) |C| := by
  intro A f hf
  obtain ⟨⟨B, hB⟩, e⟩ := hF A f hf
  refine ⟨⟨B, compactSupp_operator_apply H hB⟩, le_abs_mul_l2Norm (h A f hf), fun A' f' a hf' => ?_⟩
  obtain ⟨⟨B', hB'⟩, -⟩ := hF A' f' hf'
  change G.fullOperator (F (a • f + f')) = a • G.fullOperator (F f) + G.fullOperator (F f')
  rw [e A' f' a hf', fullOperator_smul_add hB hB']
theorem mollify_bounded_one (G : FormFiberModel n V) {κ : E n → ℝ} (hκ : isRadialMollifier κ) {ε : ℝ} (hε : ε > 0) : boundedLocalOperator (mollify2 κ ε : (E n → V) → E n → V) 1 := by
  obtain ⟨C, h5⟩ := H.integralEstimate.2 n V G κ hκ
  intro A f hf
  have := h5 ε hε A f hf
  exact ⟨⟨_, this.1⟩, by rw [one_mul]; exact this.2.2.1, fun A' f' a hf' => (this.2.2.2.2.2.2.2 A' f' a hf').1⟩
theorem operator_cutoff_leibniz (h : IsTestFunction A χ) {y : E n} (hf : ContDiffAt ℝ ∞ f y) :
    G.fullOperator (fun z => cutoffMul V χ z (f z)) y = cutoffMul V χ y (G.fullOperator f y) + cutoffDerivOp G χ y (f y) :=
  ((H.delBarIds n V G f y hf).2.2.2.2.2.2.2.2.2.1 _ (contDiff_ofReal_comp2 h).contDiffAt).1
theorem chart_rep_operator_compat (hSmoothChart : IsOrientedSmoothChart c) (s : K.S) {y : E n} (hy : y ∈ c.target) :
    ContDiffAt ℝ ∞ (G.rep (K.ι s) c) y ∧ G.rep (K.ι (K.d s)) c y = G.fullOperator (G.rep (K.ι s) c) y := by
  rw [K.d_eq]
  exact ((H.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c hSmoothChart y hy
theorem compactSupp_rep_family (hSmoothChart : IsOrientedSmoothChart c) (sub : A ⊆ c.target) (h : IsTestFunction A β) (s : K.S) : IsTestFunction A fun z => β z (G.rep (K.ι s) c z) :=
  (H.SmoothBump.2 n V A c.target (G.rep (K.ι s) c) h.1 c.open_target sub fun _ hy => (chart_rep_operator_compat H K hSmoothChart s hy).1.contDiffWithinAt).2
    (V →L[ℂ] V) V (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ) β h
theorem differential_localOp_commutator (hSmoothChart : IsOrientedSmoothChart c) (sub : A ⊆ c.target) (h : IsTestFunction A χ) (hβ : IsTestFunction A β) (hF : IsCompatible3 F) {s w : K.S}
    (e : K.ι w = chartConjugate G c (cutoffMul V χ) F β (K.ι s)) :
    K.ι (K.d w) = chartConjugate G c (cutoffMul V χ) (fun f => G.fullOperator (F f)) β (K.ι s) + chartConjugate G c (cutoffDerivOp G χ) F β (K.ι s) := by
  obtain ⟨⟨B, hB⟩, -⟩ := hF _ _ (compactSupp_rep_family H K hSmoothChart sub hβ s)
  rw [K.d_eq, e]
  unfold chartConjugate
  rw [((H.D2 n V G Z).2.2.2 c A _ hSmoothChart sub (compactSupp_apply_family (compactSupp_cutoffScalar h) hB.2.1)).2.2, ← ext_add]
  exact congrArg _ (funext fun y => operator_cutoff_leibniz H h hB.2.1.contDiffAt)
theorem localOp_cutoff_commutator (hSmoothChart : IsOrientedSmoothChart c) (sub : A ⊆ c.target) (h : IsTestFunction A χ) (hF : IsCompatible3 F) (s : K.S) :
    chartConjugate G c α (fun f => F (G.fullOperator f)) (cutoffMul V χ) (K.ι s) = chartConjugate G c α F (cutoffMul V χ) (K.ι (K.d s)) + chartConjugate G c α F (cutoffDerivOp G χ) (K.ι s) := by
  have t0 := compactSupp_rep_family H K hSmoothChart sub (compactSupp_cutoffScalar h) s
  have t1 := compactSupp_rep_family H K hSmoothChart sub (compactSupp_cutoffScalar h) (K.d s)
  have t2 := compactSupp_rep_family H K hSmoothChart sub (compactSupp_cutoffSymbol (G := G) h) s
  have e : (G.fullOperator fun z => cutoffMul V χ z (G.rep (K.ι s) c z)) =
      (1 : ℂ) • (fun z => cutoffMul V χ z (G.rep (K.ι (K.d s)) c z)) + fun z => cutoffDerivOp G χ z (G.rep (K.ι s) c z) := by
    rw [one_smul]
    funext y
    by_cases hy : y ∈ A
    · have r := chart_rep_operator_compat H K hSmoothChart s (sub hy)
      rw [operator_cutoff_leibniz H h r.1, ← r.2]
      rfl
    · rw [(compactSupp_operator_apply H t0).2.2 y hy]
      exact ((congrArg₂ (· + ·) (t1.2.2 y hy) (t2.2.2 y hy)).trans (add_zero 0)).symm
  unfold chartConjugate
  rw [← ext_add]
  refine congrArg _ (funext fun y => ?_)
  change α y (F (G.fullOperator fun z => cutoffMul V χ z (G.rep (K.ι s) c z)) y) = _
  rw [e, (hF _ _ t1).2 _ _ 1 t2, one_smul, Pi.add_apply, map_add]
omit H [FiniteDimensional ℂ V] in
theorem smoothing_eq_sum_local {m : ℕ} {c : Fin m → ComplexChart n Z.M} {χ : Fin m → E n → ℝ} {κ : E n → ℝ} {J : ℕ → K.S →L[ℂ] K.S} (hIndexJ : isSmoothingSequence K c χ κ J) {k : ℕ}
    {X : Fin m → K.S →L[ℂ] K.S} (e : ∀ l s, K.ι (X l s) = chartConjugate G (c l) (cutoffMul V (χ l)) (mollify2 κ (1 / ((k : ℝ) + 1))) (cutoffMul V (χ l)) (K.ι s))
    (s : K.S) : J k s = ∑ l, X l s := K.inj (by
  rw [hIndexJ, map_sum]
  exact Finset.sum_congr rfl fun l _ => (e l s).symm)

end ProjectiveVarieties2.OperatorModel.MaskPayloadIndex
