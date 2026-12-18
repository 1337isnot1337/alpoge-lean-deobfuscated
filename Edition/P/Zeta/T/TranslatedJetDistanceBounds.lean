/- Reading edition
Shows affine maps a ↦ t·a + s are admissible reparametrizations and identifies the
resulting composition with scaling and translation. Bounds the distance between scaled
translated jets and the rounded stage filtration by b√q.
-/

module

public import P.Zeta.B.BlockFloorReparametrization
import P.Auxiliary.S.SaturatedFiltrationLocalPairing
import P.Auxiliary.J.JetPairingTranslationAndScaling
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.J.JointMeasureMarginalsAndMoments
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart2
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.JetComparison

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone
open scoped NNReal

theorem affine_isReparam (t : ℝ≥0) (s : ℝ) : Filtration2.MonotoneWithLinearGrowth fun a : ℝ => (t : ℝ) * a + s := by
  refine ⟨fun x y hxy => ?_, ⟨t + |s|, fun a => ?_⟩⟩
  · have : (t : ℝ) * x ≤ t * y := mul_le_mul_of_nonneg_left hxy t.2
    linarith
  · have h1 : |(t : ℝ) * a + s| ≤ t * |a| + |s| := by
      calc |(t : ℝ) * a + s| ≤ |(t : ℝ) * a| + |s| := abs_add_le _ _
        _ = t * |a| + |s| := by rw [abs_mul, NNReal.abs_eq]
    nlinarith [abs_nonneg a, abs_nonneg s, t.2, mul_nonneg (abs_nonneg s) (abs_nonneg a)]

theorem linear_isReparam (t : ℝ≥0) : Filtration2.MonotoneWithLinearGrowth fun a : ℝ => (t : ℝ) * a := by
  simpa using affine_isReparam t 0

theorem comp_affine_eq_smul_translate {L : Type*} [CompleteValuedLattice L] (t : ℝ≥0) (s : ℝ) (x : Filtration2 L) :
    Filtration2.comp (fun a => (t : ℝ) * a + s) (affine_isReparam t s) x = (t • x).translate2 s := by
  rw [Filtration2.smul_eq_comp t (linear_isReparam t) x]
  apply Filtration2.ext
  funext a
  rw [Filtration2.step_comp, Filtration2.step_translate, Filtration2.step_comp]
  refine iSup_congr fun y => ?_
  have e : (a ≤ (t : ℝ) * y + s) ↔ (a - s ≤ (t : ℝ) * y) := by
    constructor <;> intro h <;> linarith
  simp only [Set.mem_setOf_eq, e]

theorem dist_box_add_sq_le_gram {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (W O V : X) :
    dist W (O ⊞₂ V) ^ 2 ≤ dist W O ^ 2 + norm2 V ^ 2 - 2 * (pairing2 W V - pairing2 O V) := by
  have h1 := MetricCone.inner_box_left_of_compatible W O V
  have h2 := MetricCone.normOf_box_sq O V
  have e1 : pairing2 W (O ⊞₂ V) = (norm2 W ^ 2 + norm2 (O ⊞₂ V) ^ 2 - dist W (O ⊞₂ V) ^ 2) / 2 := rfl
  have e2 : pairing2 W O = (norm2 W ^ 2 + norm2 O ^ 2 - dist W O ^ 2) / 2 := rfl
  linarith

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}

theorem dist_scaled_jets_rounded_le (hM : M.mass2 = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b radius8 : ℕ} (hb : 1 ≤ b) {θ : ℝ} (hθ : 0 ≤ θ) (hNormEstimate : θ < b) (t : ℝ≥0)
    (ht : (t : ℝ) = κ⁻¹) (q : ℕ) :
    dist ((t • c.jets g hg q).translate2 (radius8 : ℝ)) (jetFiltration2 c g hg hκ b radius8 θ q) ≤ b * √(q : ℝ) := by
  rw [← comp_affine_eq_smul_translate t (radius8 : ℝ) (c.jets g hg q)]
  unfold jetFiltration2
  have hd := Filtration2.dist_comp_sq (fun a => (t : ℝ) * a + radius8) (blockFloor κ b radius8 θ) (affine_isReparam t radius8)
    (block_floor_frobenius_data hκ b radius8 θ) (c.jets g hg q)
  have hbPos : (0 : ℝ) < b := by exact_mod_cast hb
  have key := Filtration2.FiltrationCalculus.le_of_sq_eq_integral_sq_of_ae_bound (μ := (c.jets g hg q).extendedGroupLaw)
    (f := fun a => (t : ℝ) * a + radius8 - blockFloor κ b radius8 θ a) hbPos.le hd
    (MeasureTheory.ae_of_all _ fun a => ?_)
  · rw [Filtration2.distribution_univ, FiniteRankModel.lattice_unitDim_pi, Fintype.card_fin, hM, mul_one] at key
    exact key
  · simp only [blockFloor]
    set y : ℝ := a / κ + radius8 + θ with hy
    have h1 := Int.floor_le (y / b)
    have h2 := Int.lt_floor_add_one (y / b)
    have e : (b : ℝ) * (y / b) = y := by field_simp
    have hFloorMulLe : (b : ℝ) * ⌊y / b⌋ ≤ y := by
      have := mul_le_mul_of_nonneg_left h1 hbPos.le
      linarith
    have h2' : y - b < (b : ℝ) * ⌊y / b⌋ := by
      have := mul_lt_mul_of_pos_left h2 hbPos
      rw [mul_add, e, mul_one] at this
      linarith
    have htMulA : (t : ℝ) * a = a / κ := by rw [ht]; ring
    rw [htMulA, abs_le]
    constructor <;> linarith

theorem dist_le2 (hM : M.mass2 = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b radius8 : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * radius8) {θ : ℝ} (hθ : 0 ≤ θ) (hNormEstimate : θ < b)
    (htop : ∀ x ≤ -κ * ((radius8 : ℝ) - b), c.step x = SaturatedFamily.const ⊤)
    (hbot : ∀ x > κ * ((radius8 : ℝ) - b), c.step x = SaturatedFamily.const ⊥) {z : M.F} (hz : IsIntegerStep z radius8) (a' : M.F) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (shiftedJetFiltration (z.translate2 radius8) q) (composeLeft c g hg hκ b radius8 θ q) ≤
        √(q : ℝ) * (dist z a' + √(norm2 a' ^ 2 + c.genericInner c / κ ^ 2 - 2 * c.localPairing g a' / κ) + b + ε q) := by
  set t : ℝ≥0 := ⟨κ⁻¹, (inv_pos.2 hκ).le⟩ with ht
  have htDef : (t : ℝ) = κ⁻¹ := rfl
  set T : ℝ := norm2 a' ^ 2 + c.genericInner c / κ ^ 2 - 2 * c.localPairing g a' / κ with hT
  set F : ℕ → ℝ := fun q => norm2 a' ^ 2 + (t : ℝ) ^ 2 * c.genericInner c -
    2 * (t : ℝ) * ((pairing2 (shiftedJetFiltration a' q) (c.jets g hg q) - pairing2 (shiftedJetFiltration (0 : M.F) q) (c.jets g hg q)) / q) with hF
  have hTendsto : Filter.Tendsto F Filter.atTop (nhds T) := by
    have e1 : T = (norm2 a' ^ 2 + (t : ℝ) ^ 2 * c.genericInner c) - 2 * (t : ℝ) * c.localPairing g a' := by
      rw [hT, htDef]; ring
    rw [e1]
    refine (((SaturatedFiltration.tendsto_localPairing hg c a').const_mul (2 * (t : ℝ))).const_sub _).congr (fun q => ?_)
    simp only [hF]
  refine ⟨fun q => √(F q) - √T, ?_, fun q hq => ?_⟩
  · have h2 := ((Real.continuous_sqrt.tendsto T).comp hTendsto).sub_const (√T)
    rw [sub_self] at h2
    exact h2
  have hqPos : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : norm2 a' = dist a' 0 := rfl
  have d1 : dist (shiftedJetFiltration (z.translate2 radius8) q) (shiftedJetFiltration (a'.translate2 radius8) q) = √(q : ℝ) * dist z a' := by
    rw [dist_shiftedJetFiltration, Filtration2.dist_translate_translate]
  have d2 : dist (shiftedJetFiltration (a'.translate2 radius8) q) (shiftedJetFiltration (0 : M.F) q ⊞₂ (t • c.jets g hg q).translate2 (radius8 : ℝ)) ≤
      √(q : ℝ) * √(F q) := by
    rw [AuxiliaryTheory.LocalModels.shiftedJet_translate, MetricCone.box_comm (shiftedJetFiltration (0 : M.F) q), Filtration2.box_translate_left, Filtration2.dist_translate_translate,
      MetricCone.box_comm]
    have hsq := dist_box_add_sq_le_gram (shiftedJetFiltration a' q) (shiftedJetFiltration (0 : M.F) q) (t • c.jets g hg q)
    rw [dist_shiftedJetFiltration_sq a' 0 q, MetricCone.normOf_smul, MetricCone.inner_smul_right2, MetricCone.inner_smul_right2, mul_pow,
      SaturatedFiltration.norm_from_zero_sq_eq_mul hg c q] at hsq
    have hqMulF : (q : ℝ) * F q = q * dist a' 0 ^ 2 + (t : ℝ) ^ 2 * (q * c.genericInner c) -
        2 * ((t : ℝ) * pairing2 (shiftedJetFiltration a' q) (c.jets g hg q) - t * pairing2 (shiftedJetFiltration (0 : M.F) q) (c.jets g hg q)) := by
      simp only [hF, hn]
      field_simp
    rw [← Real.sqrt_mul hqPos.le, ← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (by rw [hqMulF]; exact hsq)
  have d3 : dist (shiftedJetFiltration (0 : M.F) q ⊞₂ (t • c.jets g hg q).translate2 (radius8 : ℝ)) (composeLeft c g hg hκ b radius8 θ q) ≤
      b * √(q : ℝ) := by
    unfold composeLeft
    calc _ ≤ dist (shiftedJetFiltration (0 : M.F) q) (shiftedJetFiltration (0 : M.F) q) +
          dist ((t • c.jets g hg q).translate2 (radius8 : ℝ)) (jetFiltration2 c g hg hκ b radius8 θ q) := MetricCone.dist_box_eq_of_compatible _ _ _ _
      _ ≤ b * √(q : ℝ) := by
        rw [dist_self, zero_add]
        exact dist_scaled_jets_rounded_le hM c hg hκ hb hθ hNormEstimate t htDef q
  have hTriangle := dist_triangle4 (shiftedJetFiltration (z.translate2 radius8) q) (shiftedJetFiltration (a'.translate2 radius8) q)
    (shiftedJetFiltration (0 : M.F) q ⊞₂ (t • c.jets g hg q).translate2 (radius8 : ℝ)) (composeLeft c g hg hκ b radius8 θ q)
  have e : √(q : ℝ) * (dist z a' + √T + b + (√(F q) - √T)) =
      √(q : ℝ) * dist z a' + √(q : ℝ) * √(F q) + b * √(q : ℝ) := by ring
  show _ ≤ √(q : ℝ) * (dist z a' + √T + b + (√(F q) - √T))
  rw [e]
  linarith

end ZetaTheory.Probabilistic.JetComparison
