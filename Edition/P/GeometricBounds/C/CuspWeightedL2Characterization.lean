/- Reading edition
Characterizes finiteness of weighted L² integrals near cusp charts by vanishing-order
bounds, comparing weights with powers of |s| on punctured discs and using Puiseuxlike
coordinate derivatives.
-/

import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

namespace ArithmeticCore.MilnorWood2.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

namespace cusp_l2_characterization_holds

def puncturedBall (δ : ℝ) : Set ℂ := ball (0 : ℂ) δ \ {0}

lemma measurableSet_puncturedBall (δ : ℝ) : MeasurableSet (puncturedBall δ) :=
  measurableSet_ball.diff (measurableSet_singleton 0)

lemma volume_puncturedBall_lt_top (δ : ℝ) : volume (puncturedBall δ) < ⊤ :=
  (measure_mono sdiff_subset).trans_lt measure_ball_lt_top

lemma mem_puncturedBall_iff {δ : ℝ} {s : ℂ} : s ∈ puncturedBall δ ↔ s ≠ 0 ∧ ‖s‖ < δ := by
  simp [puncturedBall, and_comm]

lemma lintegral_lt_top_of_bounded {δ M : ℝ} {v : ℂ → ℝ} (h : ∀ s ∈ puncturedBall δ, v s ≤ M) :
    ∫⁻ s in puncturedBall δ, ENNReal.ofReal (v s) < ⊤ := by
  calc ∫⁻ s in puncturedBall δ, ENNReal.ofReal (v s) ≤ ∫⁻ _ in puncturedBall δ, ENNReal.ofReal M :=
        setLIntegral_mono' (measurableSet_puncturedBall δ) fun s hs => ENNReal.ofReal_le_ofReal (h s hs)
    _ = ENNReal.ofReal M * volume (puncturedBall δ) := setLIntegral_const _ _
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volume_puncturedBall_lt_top δ)

lemma lintegral_lt_top_of_le_mul {δ K : ℝ} {u v : ℂ → ℝ} (hK : 0 ≤ K) (h : ∀ s ∈ puncturedBall δ, u s ≤ K * v s)
    (hWitness : ∫⁻ s in puncturedBall δ, ENNReal.ofReal (v s) < ⊤) : ∫⁻ s in puncturedBall δ, ENNReal.ofReal (u s) < ⊤ := by
  have : ∫⁻ s in puncturedBall δ, ENNReal.ofReal (u s) ≤
      ENNReal.ofReal K * ∫⁻ s in puncturedBall δ, ENNReal.ofReal (v s) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (measurableSet_puncturedBall δ) fun s hs => ?_
    rw [← ENNReal.ofReal_mul hK]
    exact ENNReal.ofReal_le_ofReal (h s hs)
  exact this.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hWitness)

lemma lintegral_norm_rpow_lt_top_iff {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    ∫⁻ s in puncturedBall δ, ENNReal.ofReal (‖s‖ ^ y) < ⊤ ↔ -2 < y := by
  set f : ℝ → ℝ := (Ioo 0 δ).indicator fun t => t ^ y with hF4
  have hmem : ∀ s : ℂ, ‖s‖ ∈ Ioo 0 δ ↔ s ∈ puncturedBall δ := by
    intro s; rw [mem_puncturedBall_iff, mem_Ioo, norm_pos_iff]
  have hf : ∀ s : ℂ, ENNReal.ofReal (f ‖s‖) =
      (puncturedBall δ).indicator (fun s : ℂ => ENNReal.ofReal (‖s‖ ^ y)) s := by
    intro s
    by_cases hs : s ∈ puncturedBall δ
    · rw [indicator_of_mem hs, hF4, indicator_of_mem ((hmem s).2 hs)]
    · rw [indicator_of_notMem hs, hF4, indicator_of_notMem (mt (hmem s).1 hs),
        ENNReal.ofReal_zero]
  have hfm : Measurable f := (measurable_id.pow_const y).indicator measurableSet_Ioo
  have hFNonneg : ∀ t, 0 ≤ f t := fun t => by
    rw [hF4]; exact indicator_nonneg (fun t ht => Real.rpow_nonneg ht.1.le _) t
  have h1 : ∫⁻ s in puncturedBall δ, ENNReal.ofReal (‖s‖ ^ y) = ∫⁻ s : ℂ, ENNReal.ofReal (f ‖s‖) := by
    rw [← lintegral_indicator (measurableSet_puncturedBall δ)]
    exact lintegral_congr fun s => (hf s).symm
  rw [h1, lt_top_iff_ne_top, lintegral_ofReal_ne_top_iff_integrable
    (f := fun s : ℂ => f ‖s‖) (hfm.comp measurable_norm).aestronglyMeasurable
    (Eventually.of_forall fun s => hFNonneg _),
    integrable_fun_norm_addHaar volume, Complex.finrank_real_complex]
  have h2 : (fun t : ℝ => t ^ (2 - 1) • f t) = (Ioo 0 δ).indicator fun t => t ^ (y + 1) := by
    funext t
    by_cases ht : t ∈ Ioo 0 δ
    · rw [indicator_of_mem ht, hF4, indicator_of_mem ht, smul_eq_mul,
        Real.rpow_add_one ht.1.ne']
      norm_num; ring
    · rw [indicator_of_notMem ht, hF4, indicator_of_notMem ht, smul_zero]
  rw [h2, integrableOn_iff_integrable_of_support_subset, integrable_indicator_iff measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff hδ]
  · constructor <;> intro h <;> linarith
  · intro t ht
    by_contra h'
    exact ht (indicator_of_notMem (fun h'' => h' h''.1) _)

lemma puncturedBall_subset_rootDisc {e : ℕ} {r δ : ℝ} (he : 0 < e) (hδ1 : δ ≤ 1) (hδr : δ ≤ r / 2) :
    puncturedBall δ ⊆ puncturedRootDisc e (r / 2) := by
  intro s hs
  rw [mem_puncturedBall_iff] at hs
  refine ⟨hs.1, ?_⟩
  calc ‖s‖ ^ e ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (hs.2.le.trans hδ1) he.ne'
    _ < δ := hs.2
    _ ≤ r / 2 := hδr

lemma lintegral_rootDisc_iff_ball {e : ℕ} {r δ : ℝ} (he : 0 < e) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hδr : δ ≤ r / 2) {v : ℂ → ℝ} (hWitness : ContinuousOn v (puncturedRootDisc e r)) :
    ∫⁻ s in puncturedRootDisc e (r / 2), ENNReal.ofReal (v s) < ⊤ ↔
      ∫⁻ s in puncturedBall δ, ENNReal.ofReal (v s) < ⊤ := by
  have hsub := puncturedBall_subset_rootDisc he hδ1 hδr
  set K : Set ℂ := {s | δ ≤ ‖s‖ ∧ ‖s‖ ^ e ≤ r / 2} with hKDef
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le (continuous_norm.pow e) continuous_const)
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨max 1 (r / 2), fun s hs => ?_⟩
      rw [mem_closedBall, dist_zero_right]
      by_cases h : ‖s‖ ≤ 1
      · exact h.trans (le_max_left _ _)
      · push Not at h
        exact (le_self_pow₀ h.le he.ne').trans (hs.2.trans (le_max_right _ _))
  have hSubsetDisc : K ⊆ puncturedRootDisc e r := fun s hs =>
    ⟨norm_pos_iff.1 (hδ.trans_le hs.1), hs.2.trans_lt (by linarith)⟩
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (hWitness.mono hSubsetDisc)
  have hK : ∫⁻ s in K, ENNReal.ofReal (v s) < ⊤ := by
    calc ∫⁻ s in K, ENNReal.ofReal (v s) ≤ ∫⁻ _ in K, ENNReal.ofReal M :=
          setLIntegral_mono' hKc.measurableSet fun s hs => ENNReal.ofReal_le_ofReal
            ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM s hs))
      _ = ENNReal.ofReal M * volume K := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKc.measure_lt_top
  constructor
  · intro h; exact (lintegral_mono_set hsub).trans_lt h
  · intro h
    have hcov : puncturedRootDisc e (r / 2) ⊆ puncturedBall δ ∪ K := by
      intro s hs
      by_cases h1 : ‖s‖ < δ
      · exact Or.inl (mem_puncturedBall_iff.2 ⟨hs.1, h1⟩)
      · exact Or.inr ⟨not_lt.1 h1, hs.2.le⟩
    calc ∫⁻ s in puncturedRootDisc e (r / 2), ENNReal.ofReal (v s)
        ≤ ∫⁻ s in puncturedBall δ ∪ K, ENNReal.ofReal (v s) := lintegral_mono_set hcov
      _ ≤ _ := lintegral_union_le _ _ _
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨h, hK⟩

lemma norm_deriv_puiseuxCoord (β : Option ℂ) (e : ℕ) (s : ℂ) :
    ‖deriv (puiseuxCoord β e) s‖ = e * ‖s‖ ^ puiseuxDerivOrder β e := by
  cases β with
  | none =>
    have h : puiseuxCoord none e = fun s : ℂ => s ^ (-(e : ℤ)) := by
      funext s; simp [puiseuxCoord, zpow_neg, zpow_natCast]
    rw [h, deriv_zpow, norm_mul, norm_zpow]
    simp [puiseuxDerivOrder]
    left; ring_nf
  | some b =>
    have h : puiseuxCoord (some b) e = fun s : ℂ => b + s ^ ((e : ℤ)) := by
      funext s; simp [puiseuxCoord, zpow_natCast]
    rw [h, deriv_const_add, deriv_zpow, norm_mul, norm_zpow]
    simp [puiseuxDerivOrder]


def ComparableToPower (δ : ℝ) (w : ℂ → ℝ) (y : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ s ∈ puncturedBall δ, c * ‖s‖ ^ y ≤ w s ∧ w s ≤ C * ‖s‖ ^ y

lemma ComparableToPower.mono {δ δ' y : ℝ} {w : ℂ → ℝ} (h : ComparableToPower δ w y) (hδ : δ' ≤ δ) : ComparableToPower δ' w y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  exact ⟨c, C, hc, hC, fun s hs => h s (by rw [mem_puncturedBall_iff] at hs ⊢; exact ⟨hs.1, hs.2.trans_le hδ⟩)⟩

lemma ComparableToPower.congr {δ y : ℝ} {w w' : ℂ → ℝ} (h : ComparableToPower δ w y) (hw : ∀ s ∈ puncturedBall δ, w s = w' s) :
    ComparableToPower δ w' y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  exact ⟨c, C, hc, hC, fun s hs => hw s hs ▸ h s hs⟩

lemma ComparableToPower.of_exponent_eq {δ y y' : ℝ} {w : ℂ → ℝ} (h : ComparableToPower δ w y) (hy : y = y') : ComparableToPower δ w y' := hy ▸ h

lemma ComparableToPower.mul {δ y y' : ℝ} {w w' : ℂ → ℝ} (h : ComparableToPower δ w y) (h' : ComparableToPower δ w' y') :
    ComparableToPower δ (fun s => w s * w' s) (y + y') := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  obtain ⟨c', C', hc', hC', h'⟩ := h'
  refine ⟨c * c', C * C', mul_pos hc hc', mul_nonneg hC hC', fun s hs => ?_⟩
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 (mem_puncturedBall_iff.1 hs).1
  have hRpowPos := Real.rpow_pos_of_pos hs0 y
  have hRpowPosAlt := Real.rpow_pos_of_pos hs0 y'
  have a1 := h s hs
  have a2 := h' s hs
  have hWNonneg : 0 ≤ w s := (by positivity : (0 : ℝ) ≤ c * ‖s‖ ^ y).trans a1.1
  have hWPrimeNonneg : 0 ≤ w' s := (by positivity : (0 : ℝ) ≤ c' * ‖s‖ ^ y').trans a2.1
  rw [Real.rpow_add hs0]
  constructor
  · calc c * c' * (‖s‖ ^ y * ‖s‖ ^ y') = (c * ‖s‖ ^ y) * (c' * ‖s‖ ^ y') := by ring
      _ ≤ w s * w' s := mul_le_mul a1.1 a2.1 (by positivity) hWNonneg
  · calc w s * w' s ≤ (C * ‖s‖ ^ y) * (C' * ‖s‖ ^ y') := mul_le_mul a1.2 a2.2 hWPrimeNonneg (by positivity)
      _ = C * C' * (‖s‖ ^ y * ‖s‖ ^ y') := by ring

lemma lintegral_lt_top_iff_of_comparable {δ y : ℝ} (hδ : 0 < δ) {w : ℂ → ℝ} (h : ComparableToPower δ w y) :
    ∫⁻ s in puncturedBall δ, ENNReal.ofReal (w s) < ⊤ ↔ -2 < y := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  rw [← lintegral_norm_rpow_lt_top_iff hδ y]
  constructor
  · intro hw
    refine lintegral_lt_top_of_le_mul (K := c⁻¹) (inv_nonneg.2 hc.le) (fun s hs => ?_) hw
    rw [le_inv_mul_iff₀ hc]
    exact (h s hs).1
  · intro hp
    exact lintegral_lt_top_of_le_mul hC (fun s hs => (h s hs).2) hp

lemma weighted_l2_iff_power_l2 {δ y : ℝ} {w : ℂ → ℝ} (F : ℂ → ℂ) (h : ComparableToPower δ w y) :
    ∫⁻ s in puncturedBall δ, ENNReal.ofReal (‖F s‖ ^ 2 * w s) < ⊤ ↔
      ∫⁻ s in puncturedBall δ, ENNReal.ofReal (‖F s‖ ^ 2 * ‖s‖ ^ y) < ⊤ := by
  obtain ⟨c, C, hc, hC, h⟩ := h
  constructor
  · intro hw
    refine lintegral_lt_top_of_le_mul (K := c⁻¹) (inv_nonneg.2 hc.le) (fun s hs => ?_) hw
    rw [le_inv_mul_iff₀ hc]
    calc c * (‖F s‖ ^ 2 * ‖s‖ ^ y) = ‖F s‖ ^ 2 * (c * ‖s‖ ^ y) := by ring
      _ ≤ ‖F s‖ ^ 2 * w s := mul_le_mul_of_nonneg_left (h s hs).1 (by positivity)
  · intro hp
    refine lintegral_lt_top_of_le_mul hC (fun s hs => ?_) hp
    calc ‖F s‖ ^ 2 * w s ≤ ‖F s‖ ^ 2 * (C * ‖s‖ ^ y) :=
          mul_le_mul_of_nonneg_left (h s hs).2 (by positivity)
      _ = C * (‖F s‖ ^ 2 * ‖s‖ ^ y) := by ring

lemma bounded_near_zero_of_sq_integrable (l : BoxEstimates) {δ : ℝ} (hδ : 0 < δ) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (puncturedBall δ))
    (hL : ∫⁻ s in puncturedBall δ, ‖G s‖ₑ ^ 2 < ⊤) : ∃ M δ' : ℝ, 0 < δ' ∧ ∀ s ∈ puncturedBall δ', ‖G s‖ ≤ M := by
  have hball : ∀ ξ : ComplexVec 1, ξ ∈ ball (0 : ComplexVec 1) δ ↔ ‖ξ 0‖ < δ := by
    intro ξ
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ, Fin.forall_fin_one]
  have hMemFlagged : ∀ ξ : ComplexVec 1, ξ ∈ {ξ ∈ ball (0 : ComplexVec 1) δ | ξ 0 ≠ 0} ↔ ξ 0 ∈ puncturedBall δ := by
    intro ξ
    rw [mem_puncturedBall_iff, mem_ofPred_eq, hball, and_comm]
  have hDifferentiable : Differentiable ℂ (fun ξ : ComplexVec 1 => ξ 0) := differentiable_apply 0
  have hBallSubClosure : ball (0 : ComplexVec 1) δ ⊆ closure {ξ ∈ ball (0 : ComplexVec 1) δ | ξ 0 ≠ 0} := by
    have hd : Dense ((fun ξ : ComplexVec 1 => ξ 0) ⁻¹' {0}ᶜ) :=
      (dense_compl_singleton (0 : ℂ)).preimage (isOpenMap_eval 0)
    exact hd.open_subset_closure_inter isOpen_ball
  have hdiff : DifferentiableOn ℂ (fun ξ : ComplexVec 1 => G (ξ 0))
      {ξ ∈ ball (0 : ComplexVec 1) δ | ξ 0 ≠ 0} :=
    hG.comp hDifferentiable.differentiableOn (fun ξ hξ => (hMemFlagged ξ).1 hξ)
  have hint : ∀ ξ ∈ ball (0 : ComplexVec 1) δ, ∃ ρ > 0,
      ∫⁻ z in ball ξ ρ ∩ {ξ ∈ ball (0 : ComplexVec 1) δ | ξ 0 ≠ 0}, ‖G (z 0)‖ₑ ^ 2 < ⊤ := by
    intro ξ _
    refine ⟨1, one_pos, lt_of_le_of_lt (lintegral_mono_set inter_subset_right) ?_⟩
    have hE := volume_preserving_funUnique (Fin 1) ℂ
    have key := hE.setLIntegral_comp_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding (fun z => ‖G z‖ₑ ^ 2) (puncturedBall δ)
    have hSetEq : {ξ ∈ ball (0 : ComplexVec 1) δ | ξ 0 ≠ 0} =
        (MeasurableEquiv.funUnique (Fin 1) ℂ) ⁻¹' puncturedBall δ := by
      ext ξ
      exact hMemFlagged ξ
    rw [hSetEq]
    exact key.trans_lt hL
  obtain ⟨g, hg, hGSpec⟩ := l.stepBound4 1 (ball 0 δ) (fun ξ => ξ 0) (fun ξ => G (ξ 0)) isOpen_ball
    hDifferentiable.differentiableOn hBallSubClosure hdiff hint
  have hc : ContinuousAt g 0 :=
    hg.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  obtain ⟨ε, hε, hcDist⟩ := Metric.continuousAt_iff.1 hc 1 one_pos
  refine ⟨‖g 0‖ + 1, min δ ε, lt_min hδ hε, fun s hs => ?_⟩
  rw [mem_puncturedBall_iff] at hs
  have hξ : (fun _ : Fin 1 => s) ∈ {ξ ∈ ball (0 : ComplexVec 1) δ | ξ 0 ≠ 0} := by
    rw [hMemFlagged, mem_puncturedBall_iff]
    exact ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  have hgs : g (fun _ => s) = G s := hGSpec hξ
  have hd : dist (fun _ : Fin 1 => s) 0 < ε := by
    rw [dist_zero_right, pi_norm_const]
    exact hs.2.trans_le (min_le_right _ _)
  have h1 := hcDist hd
  rw [hgs, dist_eq_norm] at h1
  calc ‖G s‖ = ‖(G s - g 0) + g 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖G s - g 0‖ + ‖g 0‖ := norm_add_le _ _
    _ ≤ ‖g 0‖ + 1 := by linarith

lemma orderAtLeast_of_weighted_sq_integrable (l : BoxEstimates) {δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ} (N : ℤ)
    (hF : DifferentiableOn ℂ F (puncturedBall δ))
    (hL : ∫⁻ s in puncturedBall δ, ENNReal.ofReal (‖F s‖ ^ 2 * ‖s‖ ^ ((-2 * N : ℤ) : ℝ)) < ⊤) :
    orderBoundAtZero F N := by
  have hG : DifferentiableOn ℂ (fun s => F s * s ^ (-N)) (puncturedBall δ) :=
    hF.mul (differentiableOn_zpow (-N) _ (Or.inl fun h => (mem_puncturedBall_iff.1 h).1 rfl))
  have hIntegralFinite : ∫⁻ s in puncturedBall δ, ‖F s * s ^ (-N)‖ₑ ^ 2 < ⊤ := by
    refine lt_of_eq_of_lt (lintegral_congr fun s => ?_) hL
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul, norm_zpow,
      Real.rpow_intCast, mul_pow, ← zpow_natCast (‖s‖ ^ (-N)), ← zpow_mul]
    congr 3
    push_cast
    ring
  obtain ⟨M, δ', hDeltaPos, hM⟩ := bounded_near_zero_of_sq_integrable l hδ hG hIntegralFinite
  refine ⟨M, eventually_nhdsWithin_iff.2
    (Metric.eventually_nhds_iff.2 ⟨δ', hDeltaPos, fun s hs hs0 => ?_⟩)⟩
  have hsNeZero : s ≠ 0 := hs0
  have hsMemDisc : s ∈ puncturedBall δ' := mem_puncturedBall_iff.2 ⟨hsNeZero, by rwa [dist_zero_right] at hs⟩
  have h1 := hM s hsMemDisc
  have h2 : F s = (F s * s ^ (-N)) * s ^ N := by
    rw [mul_assoc, zpow_neg_mul_zpow_self N hsNeZero, mul_one]
  rw [h2, norm_mul, norm_zpow]
  exact mul_le_mul_of_nonneg_right h1 (by positivity)

lemma weighted_bounded_of_orderBound {F : ℂ → ℂ} {N : ℤ} (h : orderBoundAtZero F N) :
    ∃ K δ' : ℝ, 0 < δ' ∧ ∀ s ∈ puncturedBall δ', ‖F s‖ ^ 2 * ‖s‖ ^ ((-2 * N : ℤ) : ℝ) ≤ K := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨δ', hDeltaPos, hBall10⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  refine ⟨c ^ 2, δ', hDeltaPos, fun s hs => ?_⟩
  rw [mem_puncturedBall_iff] at hs
  have h1 : ‖F s‖ ≤ c * ‖s‖ ^ N := hBall10 (by rw [dist_zero_right]; exact hs.2) hs.1
  have hs0 : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs.1
  have h2 : ‖F s‖ ^ 2 ≤ (c * ‖s‖ ^ N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (c * ‖s‖ ^ N) ^ 2 * ‖s‖ ^ (-2 * N) = c ^ 2 := by
    rw [mul_pow, ← zpow_natCast (‖s‖ ^ N), ← zpow_mul, mul_assoc, ← zpow_add₀ hs0,
      show N * ((2 : ℕ) : ℤ) + -2 * N = 0 by push_cast; ring, zpow_zero, mul_one]
  rw [Real.rpow_intCast]
  calc ‖F s‖ ^ 2 * ‖s‖ ^ (-2 * N) ≤ (c * ‖s‖ ^ N) ^ 2 * ‖s‖ ^ (-2 * N) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = c ^ 2 := h3


lemma norm_deriv_puiseuxCoord_sq (β : Option ℂ) (e : ℕ) (s : ℂ) :
    ‖deriv (puiseuxCoord β e) s‖ ^ 2 = (e : ℝ) ^ 2 * ‖s‖ ^ (2 * (puiseuxDerivOrder β e : ℝ)) := by
  rw [norm_deriv_puiseuxCoord, mul_pow, ← Real.rpow_intCast,
    ← Real.rpow_natCast (‖s‖ ^ ((puiseuxDerivOrder β e : ℤ) : ℝ)) 2, ← Real.rpow_mul (norm_nonneg _)]
  congr 2
  push_cast
  ring

lemma deriv_sq_comparable_pow (β : Option ℂ) {e : ℕ} (he : 0 < e) (δ : ℝ) :
    ComparableToPower δ (fun s => ‖deriv (puiseuxCoord β e) s‖ ^ 2) (2 * (puiseuxDerivOrder β e : ℝ)) :=
  ⟨(e : ℝ) ^ 2, (e : ℝ) ^ 2, pow_pos (Nat.cast_pos.2 he) 2, by positivity, fun s _ => by
    dsimp only; rw [norm_deriv_puiseuxCoord_sq]; exact ⟨le_rfl, le_rfl⟩⟩

lemma exp_weight_comparable_of_logGrowth {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (h : HasLogGrowth σ φ a) :
    ∃ δ > 0, ComparableToPower δ (fun s => Real.exp (φ (σ s))) (2 * a) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨δ, hδ, hBall10⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hc)
  refine ⟨δ, hδ, Real.exp (-c), Real.exp c, Real.exp_pos _, (Real.exp_pos _).le, fun s hs => ?_⟩
  rw [mem_puncturedBall_iff] at hs
  have h1 := hBall10 (by rw [dist_zero_right]; exact hs.2) hs.1
  have hx : Real.exp (a * Real.log (‖s‖ ^ 2)) = ‖s‖ ^ (2 * a) := by
    rw [Real.rpow_def_of_pos (norm_pos_iff.2 hs.1), Real.log_pow]
    congr 1
    push_cast
    ring
  rw [← hx, ← Real.exp_add, ← Real.exp_add]
  rw [abs_le] at h1
  constructor <;> apply Real.exp_le_exp.2 <;> linarith [h1.1, h1.2]

lemma logGrowth_neg {X : Type} {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (h : HasLogGrowth σ φ a) :
    HasLogGrowth σ (fun x => -φ x) (-a) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, hc.mono fun s hs => ?_⟩
  rw [← abs_neg]
  convert hs using 2
  ring

lemma inv_one_add_sq_pow_comparable (β : Option ℂ) (e : ℕ) (m : ℕ) :
    ComparableToPower 1 (fun s => ((1 + ‖puiseuxCoord β e s‖ ^ 2) ^ m)⁻¹)
      (2 * (((β.elim ((m : ℤ) * (e : ℤ)) fun _ => 0 : ℤ)) : ℝ)) := by
  cases β with
  | none =>
    refine ⟨(2 ^ m)⁻¹, 1, by positivity, zero_le_one, fun s hs => ?_⟩
    rw [mem_puncturedBall_iff] at hs
    have hs0 : 0 < ‖s‖ := norm_pos_iff.2 hs.1
    set Y := ‖puiseuxCoord none e s‖ ^ 2 with hY
    have hYEq : Y = ((‖s‖ ^ e)⁻¹) ^ 2 := by
      rw [hY]; simp [puiseuxCoord, norm_inv, norm_pow]
    have hOneLeY : 1 ≤ Y := by
      rw [hYEq]
      have : ‖s‖ ^ e ≤ 1 := pow_le_one₀ (norm_nonneg _) hs.2.le
      have h2 : 1 ≤ (‖s‖ ^ e)⁻¹ := one_le_inv₀ (by positivity) |>.2 this
      nlinarith
    have hNormPowEq : ‖s‖ ^ (2 * (((none : Option ℂ).elim ((m : ℤ) * (e : ℤ)) fun _ => 0 : ℤ) : ℝ)) =
        (Y ^ m)⁻¹ := by
      rw [hYEq]
      simp only [Option.elim]
      rw [show (2 : ℝ) * (((m : ℤ) * (e : ℤ) : ℤ) : ℝ) = ((2 * m * e : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast, inv_pow, ← pow_mul, inv_pow, inv_inv, ← pow_mul]
      ring_nf
    rw [hNormPowEq]
    have hYPos : 0 < Y := by linarith
    constructor
    · rw [← mul_inv, ← mul_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) m)
    · rw [one_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hYPos.le (by linarith) m)
  | some b =>
    refine ⟨((1 + (‖b‖ + 1) ^ 2) ^ m)⁻¹, 1, by positivity, zero_le_one, fun s hs => ?_⟩
    rw [mem_puncturedBall_iff] at hs
    simp only [Option.elim, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one]
    have hb : ‖puiseuxCoord (some b) e s‖ ≤ ‖b‖ + 1 := by
      simp only [puiseuxCoord, Option.elim]
      calc ‖b + s ^ e‖ ≤ ‖b‖ + ‖s ^ e‖ := norm_add_le _ _
        _ ≤ ‖b‖ + 1 := by
          rw [norm_pow]
          linarith [pow_le_one₀ (norm_nonneg s) hs.2.le (n := e)]
    constructor
    · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
        (by nlinarith [norm_nonneg (puiseuxCoord (some b) e s)]) m)
    · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by nlinarith [norm_nonneg (puiseuxCoord (some b) e s)]))


lemma continuousOn_deriv_sq (β : Option ℂ) (e : ℕ) (r : ℝ) :
    ContinuousOn (fun s => ‖deriv (puiseuxCoord β e) s‖ ^ 2) (puncturedRootDisc e r) := by
  refine ContinuousOn.congr (f := fun s => (e : ℝ) ^ 2 * ‖s‖ ^ (2 * (puiseuxDerivOrder β e : ℝ))) ?_
    fun s _ => norm_deriv_puiseuxCoord_sq β e s
  exact continuousOn_const.mul
    (continuous_norm.continuousOn.rpow_const fun s hs => Or.inl (norm_ne_zero_iff.2 hs.1))

lemma exp_weight_integrable_iff {X : Type} {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) (β : Option ℂ)
    {σ : ℂ → X} {φ : X → ℝ} (hPhiNonzero : ContinuousOn (fun s => φ (σ s)) (puncturedRootDisc e r)) {a : ℝ}
    (ha : HasLogGrowth σ φ a) :
    ∫⁻ s in puncturedRootDisc e (r / 2), ((Real.toNNReal (Real.exp (φ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (puiseuxCoord β e) s‖ₑ ^ 2 < ⊤ ↔ -1 < a + puiseuxDerivOrder β e := by
  set W : ℂ → ℝ := fun s => Real.exp (φ (σ s)) * ‖deriv (puiseuxCoord β e) s‖ ^ 2 with hW
  have hint : ∀ s, ((Real.toNNReal (Real.exp (φ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (puiseuxCoord β e) s‖ₑ ^ 2 = ENNReal.ofReal (W s) := by
    intro s
    rw [hW, ENNReal.ofReal_mul (Real.exp_pos _).le, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    rfl
  rw [lintegral_congr hint]
  have hWCont : ContinuousOn W (puncturedRootDisc e r) :=
    (Real.continuous_exp.comp_continuousOn hPhiNonzero).mul (continuousOn_deriv_sq β e r)
  obtain ⟨δ0, hDeltaZeroPos2, hc0⟩ := exp_weight_comparable_of_logGrowth ha
  have hδ : 0 < min (min δ0 1) (r / 2) := lt_min (lt_min hDeltaZeroPos2 one_pos) (by linarith)
  have hδ1 : min (min δ0 1) (r / 2) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδr : min (min δ0 1) (r / 2) ≤ r / 2 := min_le_right _ _
  have hVanish74 : ComparableToPower (min (min δ0 1) (r / 2)) W (2 * a + 2 * (puiseuxDerivOrder β e : ℝ)) :=
    (hc0.mono ((min_le_left _ _).trans (min_le_left _ _))).mul (deriv_sq_comparable_pow β he _)
  exact (lintegral_rootDisc_iff_ball he hδ hδ1 hδr hWCont).trans ((lintegral_lt_top_iff_of_comparable hδ hVanish74).trans
    ⟨fun h => by linarith, fun h => by linarith⟩)

lemma weighted_l2_iff_orderBound (l : BoxEstimates) {X : Type} {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r)
    (β : Option ℂ) {σ : ℂ → X} {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (puncturedRootDisc e r))
    {ψ : X → ℝ} (hPsiCont : ContinuousOn (fun s => ψ (σ s)) (puncturedRootDisc e r)) {φ : X → ℝ} (m : ℕ)
    (hψ : ∀ s ∈ puncturedRootDisc e r, ψ (σ s) = φ (σ s) + m * Real.log (1 + ‖puiseuxCoord β e s‖ ^ 2))
    {a : ℤ} (ha : HasLogGrowth σ φ a) :
    ∫⁻ s in puncturedRootDisc e (r / 2), ((Real.toNNReal (‖F s‖ ^ 2 * Real.exp (-ψ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (puiseuxCoord β e) s‖ₑ ^ 2 < ⊤ ↔
      orderBoundAtZero F (a - puiseuxDerivOrder β e - β.elim ((m : ℤ) * (e : ℤ)) fun _ => 0) := by
  set N : ℤ := a - puiseuxDerivOrder β e - β.elim ((m : ℤ) * (e : ℤ)) fun _ => 0 with hN
  set W : ℂ → ℝ := fun s => Real.exp (-ψ (σ s)) * ‖deriv (puiseuxCoord β e) s‖ ^ 2 with hW
  have hint : ∀ s, ((Real.toNNReal (‖F s‖ ^ 2 * Real.exp (-ψ (σ s))) : ℝ≥0) : ℝ≥0∞) *
      ‖deriv (puiseuxCoord β e) s‖ₑ ^ 2 = ENNReal.ofReal (‖F s‖ ^ 2 * W s) := by
    intro s
    rw [hW, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
    rfl
  rw [lintegral_congr hint]
  have hWCont : ContinuousOn (fun s => ‖F s‖ ^ 2 * W s) (puncturedRootDisc e r) :=
    (hF.continuousOn.norm.pow 2).mul
      ((Real.continuous_exp.comp_continuousOn hPsiCont.neg).mul (continuousOn_deriv_sq β e r))
  obtain ⟨δ0, hDeltaZeroPos2, hc0⟩ := exp_weight_comparable_of_logGrowth (logGrowth_neg ha)
  have hδ : 0 < min (min δ0 1) (r / 2) := lt_min (lt_min hDeltaZeroPos2 one_pos) (by linarith)
  have hδ1 : min (min δ0 1) (r / 2) ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδr : min (min δ0 1) (r / 2) ≤ r / 2 := min_le_right _ _
  have hsub : ∀ {δ : ℝ}, δ ≤ 1 → δ ≤ r / 2 → puncturedBall δ ⊆ puncturedRootDisc e r := fun h1 h2 s hs => by
    have := puncturedBall_subset_rootDisc he h1 h2 hs
    exact ⟨this.1, this.2.trans (by linarith)⟩
  have hVanish74 : ComparableToPower (min (min δ0 1) (r / 2)) W ((-2 * N : ℤ) : ℝ) := by
    have h3 := ((hc0.mono ((min_le_left _ _).trans (min_le_left _ _))).mul
      ((inv_one_add_sq_pow_comparable β e m).mono hδ1)).mul (deriv_sq_comparable_pow β he (min (min δ0 1) (r / 2)))
    refine (h3.congr fun s hs => ?_).of_exponent_eq ?_
    · show Real.exp (-φ (σ s)) * ((1 + ‖puiseuxCoord β e s‖ ^ 2) ^ m)⁻¹ *
          ‖deriv (puiseuxCoord β e) s‖ ^ 2 = Real.exp (-ψ (σ s)) * ‖deriv (puiseuxCoord β e) s‖ ^ 2
      rw [hψ s (hsub hδ1 hδr hs), neg_add, Real.exp_add, Real.exp_neg ((m : ℝ) * _),
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    · rw [hN]
      push_cast
      ring
  constructor
  · intro h
    exact orderAtLeast_of_weighted_sq_integrable l hδ N (hF.mono (hsub hδ1 hδr))
      ((weighted_l2_iff_power_l2 F hVanish74).1 ((lintegral_rootDisc_iff_ball he hδ hδ1 hδr hWCont).1 h))
  · intro h
    obtain ⟨K, δ', hDeltaPos, hK⟩ := weighted_bounded_of_orderBound h
    have hm : 0 < min (min (min δ0 1) (r / 2)) δ' := lt_min hδ hDeltaPos
    have hm1 : min (min (min δ0 1) (r / 2)) δ' ≤ 1 := (min_le_left _ _).trans hδ1
    have hMinLe : min (min (min δ0 1) (r / 2)) δ' ≤ r / 2 := (min_le_left _ _).trans hδr
    refine (lintegral_rootDisc_iff_ball he hm hm1 hMinLe hWCont).2 ((weighted_l2_iff_power_l2 F (hVanish74.mono (min_le_left _ _))).2
      (lintegral_lt_top_of_bounded fun s hs => hK s ?_))
    rw [mem_puncturedBall_iff] at hs ⊢
    exact ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩

end cusp_l2_characterization_holds

theorem cusp_l2_characterization_holds : CuspCharacterizationImplication := by
  intro l X _ C k β e σ r φ hC hE hφ
  obtain ⟨hRestrictMain, -, -, -, -, -, hBoundSpec⟩ := l.restrictAux X C k β e σ r hC hE
  obtain ⟨hpc, -, -, -, -, hcont, -, -⟩ := l.hAddition3 1 X C hC
  obtain ⟨hr, -, hEndpoint, -⟩ := hE
  have hContinuousSigma : ∀ i, ContinuousOn (σ i) (puncturedRootDisc (e i) r) := fun i => (hEndpoint i).2.2.1
  have hMapsTo : ∀ i, MapsTo (σ i) (puncturedRootDisc (e i) r) C.Ω := fun i s hs => ((hEndpoint i).2.2.2 s hs).1
  have hα : ContinuousOn C.α C.Ω := by
    have hn : Continuous fun v : ComplexVec 1 => normSq2 v :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2
    refine ContinuousOn.log (continuousOn_const.add (hn.comp_continuousOn hpc)) fun x _ => ?_
    have : 0 ≤ normSq2 (C.p x) := Finset.sum_nonneg fun i _ => by positivity
    linarith
  refine ⟨fun a ha => ?_, fun a m ha => ?_⟩
  · have hg : ContinuousOn (fun x => Real.toNNReal (Real.exp (φ x))) C.Ω :=
      continuous_real_toNNReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ)
    refine (hBoundSpec _ hg).trans (forall_congr' fun i => ?_)
    exact cusp_l2_characterization_holds.exp_weight_integrable_iff (hEndpoint i).1 hr (β i) (hφ.comp (hContinuousSigma i) (hMapsTo i)) (ha i)
  · ext f
    simp only [BranchedDomain.bergmanSpaceWithPotential, BranchedDomain.weightedBergmanSpace, cuspOrderSections, mem_ofPred_eq]
    refine and_congr_right fun hf => and_congr_right fun _ => ?_
    have hfc : ContinuousOn f C.Ω := hcont f hf
    have hContinuousSum : ContinuousOn (φ + (m : ℝ) • C.α) C.Ω := hφ.add (continuousOn_const.smul hα)
    have hg : ContinuousOn (fun x => Real.toNNReal (‖f x‖ ^ 2 *
        Real.exp (-(φ + (m : ℝ) • C.α) x))) C.Ω :=
      continuous_real_toNNReal.comp_continuousOn
        ((hfc.norm.pow 2).mul (Real.continuous_exp.comp_continuousOn hContinuousSum.neg))
    have hIntegralEq : C.mass2 (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(φ + (m : ℝ) • C.α) x))) =
        C.mass2 (fun x => ((Real.toNNReal (‖f x‖ ^ 2 *
          Real.exp (-(φ + (m : ℝ) • C.α) x)) : ℝ≥0) : ℝ≥0∞)) := by
      congr 1
      funext x
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      rfl
    rw [hIntegralEq]
    refine (hBoundSpec _ hg).trans (forall_congr' fun i => ?_)
    refine cusp_l2_characterization_holds.weighted_l2_iff_orderBound (σ := σ i) (ψ := φ + (m : ℝ) • C.α) (φ := φ) l
      (hEndpoint i).1 hr (β i)
      (hRestrictMain f i hf) (hContinuousSum.comp (hContinuousSigma i) (hMapsTo i)) m
      (fun s hs => ?_) (ha i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, BranchedDomain.α, normSq2, Fin.sum_univ_one,
      ((hEndpoint i).2.2.2 s hs).2]

end ArithmeticCore.MilnorWood2.Count2
