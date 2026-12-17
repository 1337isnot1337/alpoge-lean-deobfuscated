/- Reading edition
Shows that normalization, centering, and generic chart fibres preserve stabilizer
invariance and derives norm and Gram estimates for approximating graded data.
Warnings: `hExpEqPow2` and `hCentered` each carry two meanings here. Neither
`hExpEqPow2` binder involves an exponential or a square. `hGCast` says a chart map
equals a shear. No cast occurs. `normFromZero_boxAdd_le` is box norm
subadditivity. Zero appears only in its proof.
-/

module
public import P.Zeta.N.NormalizeTruncDistanceBound
public import P.ZeroEstimates.U.UnipotentShearMatrix
public import P.Zeta.C.ChartFiberAverageEstimates
public import P.Zeta.G.GradedDataGroupEquivariance
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.PrimeCoordinates.P.ProjectiveChartInterpolation
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
import P.ZeroEstimates.C.CenteredPartitionsAndIndependentGramPairs
import P.ZeroEstimates.G.GradedSupportFiltrationEstimates
import P.Auxiliary.I.IntegerStepFiltrationBounds
import P.Auxiliary.F.FiltrationConstructionsAndMaps
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.NormEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem fixedByStabilizer_normalizeTrunc {w : ZeroEstimates.Setup2} {Γ : Type} {Z : SampleDomain → Γ} {y : w.A.M.F} (h : Invariant2 Z y) (A : ℕ) :
    Invariant2 Z (LocalModels.normalizeTrunc A y) := by
  intro g hg
  have e : g • y = y := h g hg
  rw [EquivariantModel.smul_eq_actOn] at e ⊢
  calc w.A.toEquivariantModel.modularAction g (LocalModels.normalizeTrunc A y) = LocalModels.normalizeTrunc A (w.A.toEquivariantModel.modularAction g y) :=
        FibreLimits.normalizeTrunc_hom_map _ _ A _
    _ = LocalModels.normalizeTrunc A y := by rw [e]

theorem fixedByStabilizer_centered {w : ZeroEstimates.Setup2} {Γ : Type} {Z : SampleDomain → Γ} {y : w.A.M.F} (h : Invariant2 Z y) : Invariant2 Z y.center2 := by
  intro g hg
  have e : g • y = y := h g hg
  rw [EquivariantModel.smul_eq_actOn] at e ⊢
  show w.A.toEquivariantModel.modularAction g (y.translate2 (-y.mean2)) = y.translate2 (-y.mean2)
  rw [EquivariantModel.actOn_shift, e]

theorem chartData_g_eq_shiftSplitCoordinate {w : ZeroEstimates.Setup2} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν)
    (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, LocalModels.IsIntegerStep (y u) R) :
    (TransferCertificate.chartData hν y R hy).g = fun u => shear6 (ν u) := by
  funext u
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TransferCertificate.chartData, gradedDataOfIntegralMatrices, TransferCertificate.chartMatrix, shear6, intMatrixCast]

theorem fixedByStabilizer_chart_genericFiber {w : ZeroEstimates.Setup2} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {Γ : Type}
    {Z : SampleDomain → Γ} (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, LocalModels.IsIntegerStep (y u) R) (hDataZ : ∀ u, Invariant2 Z (y u))
    {p : ℚ × ℚ} (hp : p ≠ 0) : Invariant2 Z ((TransferCertificate.chartData hν y R hy).supportFiltration.eval2 p) := by
  intro g hg
  have e : (fun u => g • y u) = y := funext fun u => hDataZ u g hg
  have hgy : ∀ u, LocalModels.IsIntegerStep (g • y u) R := fun u => by rw [hDataZ u g hg]; exact hy u
  have h := ZetaTheory.GradedDataEquivariance.gradedData_genericFiber_smul (fun u => TransferCertificate.chartMatrix (ν u)) (fun u => TransferCertificate.det_chart_matrix (ν u))
    (TransferCertificate.pairwise_chart_det_ne_zero hν) g y R hy hgy hp
  have key : ∀ (y' : Fin K → w.A.M.F) (h' : ∀ u, LocalModels.IsIntegerStep (y' u) R), y' = y →
      (gradedDataOfIntegralMatrices (fun u => TransferCertificate.chartMatrix (ν u)) (fun u => TransferCertificate.det_chart_matrix (ν u)) (TransferCertificate.pairwise_chart_det_ne_zero hν) y' R h').supportFiltration.eval2 p =
        (gradedDataOfIntegralMatrices (fun u => TransferCertificate.chartMatrix (ν u)) (fun u => TransferCertificate.det_chart_matrix (ν u)) (TransferCertificate.pairwise_chart_det_ne_zero hν) y R hy).supportFiltration.eval2 p := by
    rintro y' h' rfl
    rfl
  rw [key _ hgy e] at h
  exact h.symm

theorem generic_fiber_gram_comparison {w : ZeroEstimates.Setup2} {K : ℕ} {ν : Fin K → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : SampleDomain → Γ} {Z : SampleDomain → Δ} (hNondegPair11 : Uniform2 (pair2 B Z))
    (D D₁ : LocalModels.Data2 w.A.M K) (hGEq15 : ∀ u, D.g u = shear6 (ν u)) (hGCast : ∀ u, D₁.g u = shear6 (ν u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, Invariant2 Z (P u)) (hQ : ∀ u, Invariant2 B (Q u)) {δ₀ δ₁ : ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁)
    (x c : w.A.M.F) (hFixedC3 : Invariant2 Z c) (hc0 : c.mean2 = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ partitionValue w.A.toEquivariantModel B) (c ⊞₂ partitionValue w.A.toEquivariantModel B) ≤ ε) :
    pairing2 (D₁.supportFiltration.eval2 ((s : ℚ), 1)) x ≤ pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) c +
      norm2 x * (K * (δ₁ + 4) + 10 * K) + norm2 c * (K * (δ₀ + 2)) +
      (norm2 (D₁.supportFiltration.eval2 ((s : ℚ), 1)) + (K * (δ₁ + 4) + 10 * K)) * ε := by
  classical
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hε0 : 0 ≤ ε := le_trans dist_nonneg hε
  have hB : Uniform2 B := Uniform2.comp hNondegPair11 (TransferCertificate.fst_isBalanced (Γ := Γ) (Φ := Δ))
  have hind : Indep B Z := Uniform2.linear_independent_of_cover hNondegPair11
  choose radiusFn hr0 using fun u => FiberNormUpperBound.eventually_dist_normalizeTrunc_le_two w (P u)
  choose r1 hr1 using fun u => FiberNormUpperBound.eventually_dist_normalizeTrunc_le_two w (Q u)
  set R₀ : ℕ := Finset.univ.sup radiusFn with hR₀
  set R₁ : ℕ := Finset.univ.sup r1 with hR₁
  have ha : ∀ u, dist (P u) (LocalModels.normalizeTrunc R₀ (P u)) ≤ 2 := fun u =>
    hr0 u R₀ (Finset.le_sup (Finset.mem_univ u))
  have hb : ∀ u, dist (Q u) (LocalModels.normalizeTrunc R₁ (Q u)) ≤ 2 := fun u =>
    hr1 u R₁ (Finset.le_sup (Finset.mem_univ u))
  set a : Fin K → w.A.M.F := fun u => LocalModels.normalizeTrunc R₀ (P u) with hAEq7
  set b : Fin K → w.A.M.F := fun u => LocalModels.normalizeTrunc R₁ (Q u) with hbDef
  have hia : ∀ u, LocalModels.IsIntegerStep (a u) R₀ := fun u => LocalModels.boundedBy_rounded_truncation R₀ _
  have hib : ∀ u, LocalModels.IsIntegerStep (b u) R₁ := fun u => LocalModels.boundedBy_rounded_truncation R₁ _
  have hBoxIntegerStep : ∀ u, LocalModels.IsIntegerStep (b u ⊞₂ a u) (R₁ + R₀) := fun u => LocalModels.IsIntegerStep.box (hib u) (hia u)
  have hAFixedByZ : ∀ u, Invariant2 Z (a u) := fun u => fixedByStabilizer_normalizeTrunc (hP u) R₀
  have hfb : ∀ u, Invariant2 B (b u) := fun u => fixedByStabilizer_normalizeTrunc (hQ u) R₁
  have hSOneChartCondition : TransferCertificate.admissiblePoint ν (s, 1) := ⟨by simp, fun v => by simpa using sub_ne_zero.2 (hs v)⟩
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hBoxGenericFiberDist : dist ((TransferCertificate.chartData hν (fun u => b u ⊞₂ a u) (R₁ + R₀) hBoxIntegerStep).supportFiltration.eval2 ((s : ℚ), 1))
      ((TransferCertificate.chartData hν b R₁ hib).supportFiltration.eval2 ((s : ℚ), 1) ⊞₂ (TransferCertificate.chartData hν a R₀ hia).supportFiltration.eval2 ((s : ℚ), 1)) ≤
        10 * K := by
    simpa using TransferCertificate.dist_fiber_add_le hν hSOneChartCondition hNondegPair11 hib hia hBoxIntegerStep hfb hAFixedByZ
  set F₁ := D₁.supportFiltration.eval2 ((s : ℚ), 1) with hF₁
  set F := D.supportFiltration.eval2 ((s : ℚ), 1) with hF
  set F₂ := (TransferCertificate.chartData hν (fun u => b u ⊞₂ a u) (R₁ + R₀) hBoxIntegerStep).supportFiltration.eval2 ((s : ℚ), 1) with hF₂
  set F' := (TransferCertificate.chartData hν b R₁ hib).supportFiltration.eval2 ((s : ℚ), 1) with hF'
  set F₀ := (TransferCertificate.chartData hν a R₀ hia).supportFiltration.eval2 ((s : ℚ), 1) with hF₀
  set y := partitionValue w.A.toEquivariantModel B with hy
  have h12 : dist F₁ F₂ ≤ K * (δ₁ + 4) := by
    have hd := LocalModels.dist_supportFiltration_eval_le D₁ (TransferCertificate.chartData hν (fun u => b u ⊞₂ a u) (R₁ + R₀) hBoxIntegerStep)
      (by rw [chartData_g_eq_shiftSplitCoordinate]; funext u; exact hGCast u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((TransferCertificate.chartData hν (fun u => b u ⊞₂ a u) (R₁ + R₀) hBoxIntegerStep).z u) ≤ δ₁ + 4 := by
      intro u
      show dist (D₁.z u) (b u ⊞₂ a u) ≤ δ₁ + 4
      have e1 := dist_triangle (D₁.z u) (P u ⊞₂ Q u) (b u ⊞₂ a u)
      have e2 := MetricCone.dist_box_eq_of_compatible (P u) (Q u) (a u) (b u)
      rw [MetricCone.box_comm (b u) (a u)] at e1 ⊢
      linarith [h1 u, ha u, hb u]
    calc dist F₁ F₂ ≤ _ := hd
      _ ≤ ∑ _u : Fin K, (δ₁ + 4) := Finset.sum_le_sum fun u _ => hl u
      _ = K * (δ₁ + 4) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hDistFZeroFUpper : dist F₀ F ≤ K * (δ₀ + 2) := by
    have hd := LocalModels.dist_supportFiltration_eval_le (TransferCertificate.chartData hν a R₀ hia) D
      (by rw [chartData_g_eq_shiftSplitCoordinate]; funext u; exact (hGEq15 u).symm) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist ((TransferCertificate.chartData hν a R₀ hia).z u) (D.z u) ≤ δ₀ + 2 := by
      intro u
      show dist (a u) (D.z u) ≤ δ₀ + 2
      have e1 := dist_triangle (a u) (P u) (D.z u)
      have e2 := dist_comm (a u) (P u)
      have hExpEqPow2 := dist_comm (P u) (D.z u)
      linarith [h0 u, ha u]
    calc dist F₀ F ≤ _ := hd
      _ ≤ ∑ _u : Fin K, (δ₀ + 2) := Finset.sum_le_sum fun u _ => hl u
      _ = K * (δ₀ + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set z₂ := F' ⊞₂ F₀ with hz₂
  have hz : dist F₁ z₂ ≤ K * (δ₁ + 4) + 10 * K := by
    linarith [dist_triangle F₁ F₂ z₂]
  have hFPrimeFixedByB : Invariant2 B F' := fixedByStabilizer_chart_genericFiber hν b R₁ hib hfb hp0
  have hFZeroFixedByZ : Invariant2 Z F₀ := fixedByStabilizer_chart_genericFiber hν a R₀ hia hAFixedByZ hp0
  have hy0 : y.mean2 = 0 := by simpa using ZetaTheory.StructuralData.scaledPartition_mean_zero (w := w) 1 B hB
  have hfy : Invariant2 B y := by simpa using ZetaTheory.StructuralData.scaledPartition_fixed (w := w) 1 B hB
  have hN := indep_product_formulas (W := w.A.toEquivariantModel) hind (x := F'.center2) (x' := y) (y := F₀.center2) (y' := c)
    (polar_of_firstMoment_eq_zero (Filtration2.degree_truncation hm F')) (polar_of_firstMoment_eq_zero hy0)
    (polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, Filtration2.degree_truncation hm, hy0]; ring)) (fixedByStabilizer_centered hFPrimeFixedByB) hfy (fixedByStabilizer_centered hFZeroFixedByZ) hFixedC3
  have hCentered : (F' ⊞₂ F₀).center2 = F'.center2 ⊞₂ F₀.center2 := by
    show (F' ⊞₂ F₀).translate2 (-(F' ⊞₂ F₀).mean2) = F'.translate2 (-F'.mean2) ⊞₂ F₀.translate2 (-F₀.mean2)
    rw [Filtration2.box_translate_left, MetricCone.box_comm F' (F₀.translate2 _), Filtration2.box_translate_left, MetricCone.box_comm F₀ F',
      Filtration2.translate2_translate2, Filtration2.degree_box]
    congr 1
    ring
  have hBoxYCFirstMomentZero : (y ⊞₂ c).mean2 = 0 := by rw [Filtration2.degree_box, hy0, hc0]; ring
  have h4 : pairing2 z₂ (c ⊞₂ y) = pairing2 F₀ c + pairing2 F' y := by
    have e1 : pairing2 z₂ (c ⊞₂ y) = pairing2 z₂.center2 (y ⊞₂ c) := by
      rw [MetricCone.box_comm c y]
      show pairing2 z₂ (y ⊞₂ c) = pairing2 (z₂.translate2 (-z₂.mean2)) (y ⊞₂ c)
      rw [Filtration2.inner_translate_left, hBoxYCFirstMomentZero]; ring
    have e2 : pairing2 F'.center2 y = pairing2 F' y := by
      show pairing2 (F'.translate2 (-F'.mean2)) y = pairing2 F' y
      rw [Filtration2.inner_translate_left, hy0]; ring
    have hExpEqPow2 : pairing2 F₀.center2 c = pairing2 F₀ c := by
      show pairing2 (F₀.translate2 (-F₀.mean2)) c = pairing2 F₀ c
      rw [Filtration2.inner_translate_left, hc0]; ring
    rw [e1, hz₂, hCentered, hN.2.1, e2, hExpEqPow2]; ring
  have h5 : pairing2 F' y + pairing2 F₀ y ≤ pairing2 z₂ y := by
    have e := MetricCone.inner_box_left_of_compatible y F' F₀
    rw [MetricCone.inner_comm y F', MetricCone.inner_comm y F₀, MetricCone.inner_comm y] at e
    exact e
  have hGramFZeroYZero : pairing2 F₀ y = 0 := (gram_pair_of_indep_fixed (W := w.A.toEquivariantModel) hind.symm hFZeroFixedByZ).2
  have h2 := MetricCone.inner_box_left_of_compatible z₂ x y
  have h3 : pairing2 z₂ (x ⊞₂ y) ≤ pairing2 z₂ (c ⊞₂ y) + norm2 z₂ * ε := by
    have e := MetricCone.abs_inner_sub_le_norm_mul_dist z₂ (x ⊞₂ y) (c ⊞₂ y)
    have e' := mul_le_mul_of_nonneg_left hε (normOf_nonneg z₂)
    linarith [le_abs_self (pairing2 z₂ (x ⊞₂ y) - pairing2 z₂ (c ⊞₂ y))]
  have hGramFUpper : pairing2 F₁ x ≤ pairing2 z₂ x + norm2 x * (K * (δ₁ + 4) + 10 * K) := by
    have e := MetricCone.abs_inner_sub_le_norm_mul_dist x F₁ z₂
    rw [MetricCone.inner_comm x F₁, MetricCone.inner_comm x z₂] at e
    have e' := mul_le_mul_of_nonneg_left hz (normOf_nonneg x)
    linarith [le_abs_self (pairing2 F₁ x - pairing2 z₂ x)]
  have h7 : pairing2 F₀ c ≤ pairing2 F c + norm2 c * (K * (δ₀ + 2)) := by
    have e := MetricCone.abs_inner_sub_le_norm_mul_dist c F₀ F
    rw [MetricCone.inner_comm c F₀, MetricCone.inner_comm c F] at e
    have e' := mul_le_mul_of_nonneg_left hDistFZeroFUpper (normOf_nonneg c)
    linarith [le_abs_self (pairing2 F₀ c - pairing2 F c)]
  have hNormZUpper : norm2 z₂ ≤ norm2 F₁ + (K * (δ₁ + 4) + 10 * K) := by
    have e := ImportedChain.norm_le_norm_add_dist z₂ F₁
    rw [dist_comm] at e
    linarith
  have hMulEpsilonBound := mul_le_mul_of_nonneg_right hNormZUpper hε0
  linarith

theorem genericFiber_norm_le_sum {A : ArithmeticModel} {k : ℕ} (D : LocalModels.Data2 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    norm2 (D.supportFiltration.eval2 p) ≤ ∑ v, norm2 (D.z v) := by
  let D' : LocalModels.Data2 A.M k :=
    { g := D.g, det := D.det, pairwise_first_rows_independent := D.pairwise_first_rows_independent, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => PrimeCoordinates.GenericFiberSampling.isIntegerStep_zero }
  have hDPrimeDegreeEqZero : D'.degree2 = 0 := by simp [LocalModels.Data2.degree2, D']
  have hm : mass2 (A.M.Sub Unit) = 1 := PrimeCoordinates.mass_sub_eq_one A
  have hCentered : norm2 (D'.supportFiltration.eval2 p).center2 ≤ 0 := by
    have h := IntegralEvaluation.norm_truncation_le (D'.supportFiltration_eval_boundedBy hp)
    rwa [hDPrimeDegreeEqZero, Nat.cast_zero] at h
  have hFiberMeanZero : (D'.supportFiltration.eval2 p).mean2 = 0 := by
    rw [D'.supportFiltration_degree_eq_sum hp]
    simp [D', Filtration2.first_moment_eq_zero2]
  have hsq := Filtration2.normOf_truncation_sq hm (D'.supportFiltration.eval2 p)
  have h0 : norm2 (D'.supportFiltration.eval2 p) = 0 := by
    have hc0 : norm2 (D'.supportFiltration.eval2 p).center2 = 0 := le_antisymm hCentered (normOf_nonneg _)
    rw [hc0, hFiberMeanZero] at hsq
    have h2 : norm2 (D'.supportFiltration.eval2 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := LocalModels.dist_supportFiltration_eval_le D D' rfl p hp
  calc norm2 (D.supportFiltration.eval2 p) ≤ dist (D.supportFiltration.eval2 p) (D'.supportFiltration.eval2 p) + norm2 (D'.supportFiltration.eval2 p) := PrimeCoordinates.EventMeasure.norm_le_dist_add_norm _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, norm2 (D.z v) := rfl

theorem normFromZero_boxAdd_le {w : ZeroEstimates.Setup2} (a b : w.A.M.F) : norm2 (a ⊞₂ b) ≤ norm2 a + norm2 b := by
  have h := MetricCone.dist_box_eq_of_compatible a b 0 0
  rw [MetricCone.box_zero] at h
  exact h

theorem norm_le_norm_add_box_dist {w : ZeroEstimates.Setup2} (x c y : w.A.M.F) : norm2 x ≤ norm2 c + dist (x ⊞₂ y) (c ⊞₂ y) := by
  have h1 : norm2 x = dist y (x ⊞₂ y) := by rw [MetricCone.box_comm x y, MetricCone.dist_self_box]
  have h2 : norm2 c = dist y (c ⊞₂ y) := by rw [MetricCone.box_comm c y, MetricCone.dist_self_box]
  have h3 := dist_triangle y (c ⊞₂ y) (x ⊞₂ y)
  rw [dist_comm (c ⊞₂ y)] at h3
  linarith

theorem dist_normalizeTrunc_self_le {w : ZeroEstimates.Setup2} {x p : w.A.M.F} {A : ℕ} (hp : IsBoundedBy p (A : ℝ)) {e : ℝ}
    (h : dist x p ≤ e) : dist (LocalModels.normalizeTrunc A x) x ≤ 2 * e + 1 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have h1 : dist (x.truncate2 (A : ℝ≥0)) (LocalModels.normalizeTrunc A x) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos (x.truncate2 (A : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hp' : IsBoundedBy p ((A : ℝ≥0) : ℝ) := by simpa using hp
  have hc : p.truncate2 (A : ℝ≥0) = p := IsBoundedBy.truncate_eq_self hp'
  have h2 : dist (x.truncate2 (A : ℝ≥0)) p ≤ dist x p := by
    calc dist (x.truncate2 (A : ℝ≥0)) p = dist (x.truncate2 (A : ℝ≥0)) (p.truncate2 (A : ℝ≥0)) := by rw [hc]
      _ ≤ dist x p := by simpa using (Filtration2.lipschitz_truncate (A : ℝ≥0)).dist_le_mul x p
  have h3 := dist_triangle (LocalModels.normalizeTrunc A x) (x.truncate2 (A : ℝ≥0)) p
  have h4 := dist_triangle (LocalModels.normalizeTrunc A x) p x
  rw [dist_comm (LocalModels.normalizeTrunc A x) (x.truncate2 _)] at h3
  rw [dist_comm p x] at h4
  linarith

end ZetaTheory.NormEstimates
