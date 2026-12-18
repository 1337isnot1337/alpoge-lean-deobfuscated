/- Reading edition
Proves clamped affine maps are admissible reparametrizations. Clamping a point into
an interval brings it no farther from any point already in the interval. Clamped floor
rounding of a shifted point stays within b of the clamped point. Bounds the distance
from translated jets to the clamped combined stage. The local name `hOrder` states
opposite inequalities in the two branches of one proof.
-/

module

public import P.Zeta.C.ClampedRoundingStageDefinitions
public import P.Zeta.S.ScaledFamilyDefectBoundTruncated
import P.Auxiliary.S.SaturatedFiltrationLocalPairing
import P.Auxiliary.J.JetPairingTranslationAndScaling
import P.Auxiliary.S.SaturatedFamilyJetsAndTransformations
import P.Auxiliary.S.SaturatedFamilyGrowthAndDegreePart2
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.J.JointMeasureMarginalsAndMoments
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart2
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.F.FiltrationJointMeasureGram
import P.Auxiliary.S.ShiftOverlapHingeIntegrals
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.ClampedStage

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone MeasureTheory
open scoped NNReal

namespace ClampedEstimates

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

theorem clampedAffine_isReparam (t : ℝ≥0) (s L : ℝ) (hL : 0 ≤ L) :
    Filtration2.MonotoneWithLinearGrowth fun a : ℝ => min (max ((t : ℝ) * a + s) 0) L := by
  refine ⟨fun x y hxy => ?_, ⟨L, fun a => ?_⟩⟩
  · have : (t : ℝ) * x + s ≤ t * y + s := by
      have h : (t : ℝ) * x ≤ t * y := mul_le_mul_of_nonneg_left hxy t.2
      linarith
    exact min_le_min_right _ (max_le_max_right _ this)
  · have h0 : 0 ≤ min (max ((t : ℝ) * a + s) 0) L := le_min (le_max_right _ _) hL
    have h1 : min (max ((t : ℝ) * a + s) 0) L ≤ L := min_le_right _ _
    rw [abs_of_nonneg h0]
    nlinarith [mul_nonneg hL (abs_nonneg a)]

theorem sq_sub_clamp_le {u v L : ℝ} (hNz2 : 0 ≤ v) (hVLeL : v ≤ L) :
    (u - min (max u 0) L) ^ 2 ≤ (u - v) ^ 2 := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu, min_eq_left (hNz2.trans hVLeL), sub_zero]
    nlinarith [mul_nonneg hNz2 (by linarith : (0 : ℝ) ≤ v - 2 * u)]
  · rw [max_eq_left hu]
    rcases le_total u L with hOrder | hOrder
    · rw [min_eq_left hOrder, sub_self]
      nlinarith [sq_nonneg (u - v)]
    · rw [min_eq_right hOrder]
      nlinarith [mul_nonneg (sub_nonneg.2 hVLeL) (by linarith : (0 : ℝ) ≤ 2 * u - v - L)]

theorem abs_clamp_sub_floor_le {y θ L : ℝ} {b : ℕ} (hb : 1 ≤ b) (hθ : 0 ≤ θ) (hNormEstimate : θ < b) :
    |min (max y 0) L - b * ⌊min (max (y + θ) 0) L / b⌋| ≤ b := by
  have hbLower : (0 : ℝ) < b := by exact_mod_cast hb
  have hvu : min (max (y + θ) 0) L ≤ min (max y 0) L + θ := by
    simp only [min_def, max_def]
    split_ifs <;> linarith
  have huv : min (max y 0) L ≤ min (max (y + θ) 0) L :=
    min_le_min_right _ (max_le_max_right _ (by linarith))
  set v := min (max (y + θ) 0) L with hWitness
  have h1 := Int.floor_le (v / b)
  have h2 := Int.lt_floor_add_one (v / b)
  have e : (b : ℝ) * (v / b) = v := by field_simp
  have hMulFloorLe : (b : ℝ) * ⌊v / b⌋ ≤ v := by
    have := mul_le_mul_of_nonneg_left h1 hbLower.le
    linarith
  have h2' : v - b < (b : ℝ) * ⌊v / b⌋ := by
    have := mul_lt_mul_of_pos_left h2 hbLower
    rw [mul_add, e, mul_one] at this
    linarith
  rw [abs_le]
  constructor <;> linarith

end ClampedEstimates

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}

theorem kernelVector_ne_zero {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) : kernelVector g ≠ 0 := by
  intro h
  simp only [kernelVector, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h
  apply hg
  rw [Matrix.det_fin_two, h.1, h.2]
  ring

theorem jets_extendedGroupLaw_eq_smul (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {p : K × K} (hp : p ≠ 0) (q : ℕ) :
    (c.jets g hg q).extendedGroupLaw = (q : ℝ≥0) • (c.eval2 p).extendedGroupLaw := by
  refine Filtration2.extendedGroupLaw_eq_of_tail _ fun a => ?_
  have e : ((q : ℝ≥0) • (c.eval2 p).extendedGroupLaw).real (Set.Ici a) = (q : ℝ) * (c.eval2 p).extendedGroupLaw.real (Set.Ici a) := by
    simp [Measure.real, ENNReal.toReal_mul]
  rw [e, Filtration2.distribution_Ici, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim]
  change (q : ℝ) * FiniteRankModel.size2 ((c.step a).eval2 p) = FiniteRankModel.size2 ((c.step a).jets g q)
  rw [SaturatedFamily.dim_eval_eq_growthRate _ hp, SaturatedFamily.val_jet (hg := hg)]

theorem dist_le2 (hM : M.mass2 = 1) (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b radius8 : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * radius8) {θ : ℝ} (hθ : 0 ≤ θ) (hNormEstimate : θ < b)
    {z : M.F} (hz : IsIntegerStep z radius8) (a' : M.F) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (shiftedJetFiltration (z.translate2 radius8) q) (clampedCombinedStage c g hg hκ b radius8 θ q) ≤
        √(q : ℝ) * (2 * (dist z a' + √(norm2 a' ^ 2 + c.genericInner c / κ ^ 2 - 2 * c.localPairing g a' / κ)) + b + ε q) := by
  set t : ℝ≥0 := ⟨κ⁻¹, (inv_pos.2 hκ).le⟩ with ht
  have hTCastEqInv : (t : ℝ) = κ⁻¹ := rfl
  have hbLower : (0 : ℝ) < b := by exact_mod_cast hb
  set T : ℝ := norm2 a' ^ 2 + c.genericInner c / κ ^ 2 - 2 * c.localPairing g a' / κ with hT
  set F : ℕ → ℝ := fun q => norm2 a' ^ 2 + (t : ℝ) ^ 2 * c.genericInner c -
    2 * (t : ℝ) * ((pairing2 (shiftedJetFiltration a' q) (c.jets g hg q) - pairing2 (shiftedJetFiltration (0 : M.F) q) (c.jets g hg q)) / q) with hF
  have hTendsto : Filter.Tendsto F Filter.atTop (nhds T) := by
    have e1 : T = (norm2 a' ^ 2 + (t : ℝ) ^ 2 * c.genericInner c) - 2 * (t : ℝ) * c.localPairing g a' := by
      rw [hT, hTCastEqInv]; ring
    rw [e1]
    refine (((SaturatedFiltration.tendsto_localPairing hg c a').const_mul (2 * (t : ℝ))).const_sub _).congr (fun q => ?_)
    simp only [hF]
  have hp := kernelVector_ne_zero hg
  set f : M.F := c.eval2 (kernelVector g) with hf
  have hDistLeSqrtT : dist (t • f) a' ≤ √T := by
    have hSelfEqNormSq : c.genericInner c = norm2 f ^ 2 := SaturatedFiltration.generic_self_eq_fiber_norm_sq c hp
    have hcon : c.localPairing g a' ≤ pairing2 a' f := SaturatedFiltration.local_pairing_le_fiber_gram hg c a'
    have e1 : pairing2 a' (t • f) = (norm2 a' ^ 2 + norm2 (t • f) ^ 2 - dist a' (t • f) ^ 2) / 2 := rfl
    rw [MetricCone.inner_smul_right2, MetricCone.normOf_smul, hTCastEqInv] at e1
    have hk : 0 ≤ κ⁻¹ := (inv_pos.2 hκ).le
    have h3 : κ⁻¹ * c.localPairing g a' ≤ κ⁻¹ * pairing2 a' f := mul_le_mul_of_nonneg_left hcon hk
    have e2 : c.genericInner c / κ ^ 2 = (κ⁻¹ * norm2 f) ^ 2 := by rw [hSelfEqNormSq]; field_simp
    have hDivKappaEq : 2 * c.localPairing g a' / κ = 2 * (κ⁻¹ * c.localPairing g a') := by field_simp
    have hsq : dist (t • f) a' ^ 2 ≤ T := by
      rw [dist_comm, hT, e2, hDivKappaEq]
      nlinarith
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (t • f) a')]
    exact Real.sqrt_le_sqrt hsq
  have hzf : dist (t • f) z ≤ dist z a' + √T := by
    have := dist_triangle (t • f) a' z
    rw [dist_comm a' z] at this
    linarith
  have hzr : ∀ᵐ p ∂(Filtration2.jointMeasure f z), p.2 ∈ Set.Icc (-(radius8 : ℝ)) radius8 := by
    have h1 : z.step (-(radius8 : ℝ)) = ⊤ := hz.2.1
    have h2 : ∀ a > (radius8 : ℝ), z.step a = ⊥ := by
      intro a ha
      rw [hz.1 a]
      have hc : (radius8 : ℤ) + 1 ≤ ⌈a⌉ := by
        rw [Int.add_one_le_iff, Int.lt_ceil]
        exact_mod_cast ha
      have hc' : (radius8 : ℝ) + 1 ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast hc
      have := z.anti hc'
      rw [hz.2.2] at this
      exact le_bot_iff.1 this
    have := Filtration2.ae_mem_Icc_of_step_bounds h1 h2
    rw [← Filtration2.map_snd_jointMeasure f z] at this
    exact ae_of_ae_map measurable_snd.aemeasurable this
  have hScaleAux := ClampedEstimates.affine_isReparam t (radius8 : ℝ)
  have hKeyIneq := ClampedEstimates.clampedAffine_isReparam t (radius8 : ℝ) (2 * (radius8 : ℝ)) (by positivity)
  have hDistSqIntegral : dist (t • f) z ^ 2 = ∫ p, ((t : ℝ) * p.1 - p.2) ^ 2 ∂(Filtration2.jointMeasure f z) := by
    have e := Filtration2.filtrationDist_sq_eq_integral (Filtration2.scale_transfer_props t f) (Filtration2.scale_transfer_props 1 z)
    rw [Filtration2.jointMeasure_scale, integral_map (by fun_prop) (by fun_prop)] at e
    rw [Filtration2.smul_eq_actOn]
    conv_lhs => rw [← Filtration2.scale_one z]
    simp only [NNReal.coe_one, one_mul] at e
    exact e
  have hint : Integrable (fun p : ℝ × ℝ => ((t : ℝ) * p.1 - p.2) ^ 2) (Filtration2.jointMeasure f z) := by
    have h := (((Filtration2.memLp_fst_jointMeasure f z).integrable_sq.const_mul ((t : ℝ) ^ 2)).sub
      ((Filtration2.integrable_fst_mul_snd f z).const_mul (2 * (t : ℝ)))).add (Filtration2.memLp_snd_jointMeasure f z).integrable_sq
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have key : ∀ q : ℕ, dist (Filtration2.comp _ hScaleAux (c.jets g hg q)) (Filtration2.comp _ hKeyIneq (c.jets g hg q)) ≤
      √(q : ℝ) * dist (t • f) z := by
    intro q
    have hd := Filtration2.FiltrationCalculus.dist_comp_sq _ _ hScaleAux hKeyIneq (c.jets g hg q)
    rw [jets_extendedGroupLaw_eq_smul c hg hp q, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, NNReal.coe_natCast] at hd
    have hI : ∫ a, ((t : ℝ) * a + radius8 - min (max ((t : ℝ) * a + radius8) 0) (2 * (radius8 : ℝ))) ^ 2 ∂f.extendedGroupLaw ≤
        dist (t • f) z ^ 2 := by
      rw [hDistSqIntegral, ← Filtration2.map_fst_jointMeasure f z, integral_map measurable_fst.aemeasurable (by fun_prop)]
      refine integral_mono_of_nonneg (ae_of_all _ fun p => sq_nonneg _) hint (hzr.mono fun p hp2 => ?_)
      have h := ClampedEstimates.sq_sub_clamp_le (u := (t : ℝ) * p.1 + radius8) (v := p.2 + radius8) (L := 2 * (radius8 : ℝ))
        (by linarith [hp2.1]) (by linarith [hp2.2])
      refine le_of_le_of_eq h ?_
      ring
    have hsq : dist (Filtration2.comp _ hScaleAux (c.jets g hg q)) (Filtration2.comp _ hKeyIneq (c.jets g hg q)) ^ 2 ≤
        (√(q : ℝ) * dist (t • f) z) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q), hd]
      exact mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg q)
    rw [← Real.sqrt_sq dist_nonneg, ← Real.sqrt_sq (by positivity : 0 ≤ √(q : ℝ) * dist (t • f) z)]
    exact Real.sqrt_le_sqrt hsq
  have hJetDistBound : ∀ q : ℕ, dist (Filtration2.comp _ hKeyIneq (c.jets g hg q)) (clampedJetFiltration c g hg hκ b radius8 θ q) ≤ b * √(q : ℝ) := by
    intro q
    unfold clampedJetFiltration
    have hd := Filtration2.FiltrationCalculus.dist_comp_sq _ _ hKeyIneq (clampedRound_isReparam hκ b radius8 θ) (c.jets g hg q)
    have hJetMeasureAux := Filtration2.FiltrationCalculus.le_of_sq_eq_integral_sq_of_ae_bound (μ := (c.jets g hg q).extendedGroupLaw)
      (f := fun a => min (max ((t : ℝ) * a + radius8) 0) (2 * (radius8 : ℝ)) - clampedRound κ b radius8 θ a) hbLower.le hd
      (ae_of_all _ fun a => ?_)
    · rw [Filtration2.distribution_univ, FiniteRankModel.lattice_unitDim_pi, Fintype.card_fin, hM, mul_one] at hJetMeasureAux
      exact hJetMeasureAux
    · have hScaleAddEq : (t : ℝ) * a + radius8 = a / κ + radius8 := by rw [hTCastEqInv]; ring
      simp only [clampedRound]
      rw [hScaleAddEq]
      exact ClampedEstimates.abs_clamp_sub_floor_le hb hθ hNormEstimate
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
    have hsq := ClampedEstimates.dist_box_add_sq_le_gram (shiftedJetFiltration a' q) (shiftedJetFiltration (0 : M.F) q) (t • c.jets g hg q)
    rw [dist_shiftedJetFiltration_sq a' 0 q, MetricCone.normOf_smul, MetricCone.inner_smul_right2, MetricCone.inner_smul_right2, mul_pow,
      SaturatedFiltration.norm_from_zero_sq_eq_mul hg c q] at hsq
    have hqMulF : (q : ℝ) * F q = q * dist a' 0 ^ 2 + (t : ℝ) ^ 2 * (q * c.genericInner c) -
        2 * ((t : ℝ) * pairing2 (shiftedJetFiltration a' q) (c.jets g hg q) - t * pairing2 (shiftedJetFiltration (0 : M.F) q) (c.jets g hg q)) := by
      simp only [hF, hn]
      field_simp
    rw [← Real.sqrt_mul hqPos.le, ← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (by rw [hqMulF]; exact hsq)
  have d3 : dist (shiftedJetFiltration (0 : M.F) q ⊞₂ (t • c.jets g hg q).translate2 (radius8 : ℝ))
      (shiftedJetFiltration (0 : M.F) q ⊞₂ Filtration2.comp _ hKeyIneq (c.jets g hg q)) ≤ √(q : ℝ) * dist (t • f) z := by
    calc _ ≤ dist (shiftedJetFiltration (0 : M.F) q) (shiftedJetFiltration (0 : M.F) q) +
          dist ((t • c.jets g hg q).translate2 (radius8 : ℝ)) (Filtration2.comp _ hKeyIneq (c.jets g hg q)) := MetricCone.dist_box_eq_of_compatible _ _ _ _
      _ ≤ √(q : ℝ) * dist (t • f) z := by
        rw [dist_self, zero_add, ← ClampedEstimates.comp_affine_eq_smul_translate]
        exact key q
  have hPairedJetDistBound : dist (shiftedJetFiltration (0 : M.F) q ⊞₂ Filtration2.comp _ hKeyIneq (c.jets g hg q)) (clampedCombinedStage c g hg hκ b radius8 θ q) ≤
      b * √(q : ℝ) := by
    unfold clampedCombinedStage
    calc _ ≤ dist (shiftedJetFiltration (0 : M.F) q) (shiftedJetFiltration (0 : M.F) q) +
          dist (Filtration2.comp _ hKeyIneq (c.jets g hg q)) (clampedJetFiltration c g hg hκ b radius8 θ q) := MetricCone.dist_box_eq_of_compatible _ _ _ _
      _ ≤ b * √(q : ℝ) := by
        rw [dist_self, zero_add]
        exact hJetDistBound q
  have t1 := dist_triangle4 (shiftedJetFiltration (z.translate2 radius8) q) (shiftedJetFiltration (a'.translate2 radius8) q)
    (shiftedJetFiltration (0 : M.F) q ⊞₂ (t • c.jets g hg q).translate2 (radius8 : ℝ))
    (shiftedJetFiltration (0 : M.F) q ⊞₂ Filtration2.comp _ hKeyIneq (c.jets g hg q))
  have t2 := dist_triangle (shiftedJetFiltration (z.translate2 radius8) q) (shiftedJetFiltration (0 : M.F) q ⊞₂ Filtration2.comp _ hKeyIneq (c.jets g hg q))
    (clampedCombinedStage c g hg hκ b radius8 θ q)
  have hs0 : 0 ≤ √(q : ℝ) := Real.sqrt_nonneg _
  have h5 : √(q : ℝ) * dist (t • f) z ≤ √(q : ℝ) * (dist z a' + √T) := mul_le_mul_of_nonneg_left hzf hs0
  have e : √(q : ℝ) * (2 * (dist z a' + √T) + b + (√(F q) - √T)) =
      √(q : ℝ) * dist z a' + √(q : ℝ) * √(F q) + √(q : ℝ) * (dist z a' + √T) + b * √(q : ℝ) := by ring
  show _ ≤ √(q : ℝ) * (2 * (dist z a' + √T) + b + (√(F q) - √T))
  rw [e]
  linarith

end ZetaTheory.Probabilistic.ClampedStage
