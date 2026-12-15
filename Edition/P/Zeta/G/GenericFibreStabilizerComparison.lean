/- Reading edition
Proves stabilizer invariance of generic fibres and compares their Gram pairings for
integral matrix charts, specializing to translations together with infinity.
-/

module

public import P.Zeta.G.GenericFiberPerturbationBound
import P.Zeta.N.NormalizeTruncDistanceBound
import P.ZeroEstimates.U.UnipotentShearMatrix
import P.Zeta.C.ChartFiberAverageEstimates
import P.Zeta.G.GradedDataGroupEquivariance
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
import P.Zeta.G.GenericFiberApproximateAdditivity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.GenericFibreComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

namespace IntegralChartComparison

open ZetaTheory.NormEstimates

theorem generic_fibre_fixed_by_stabilizer {w : ZeroEstimates.Setup2} {K : ℕ} (mappedLift : Fin K → Matrix (Fin 2) (Fin 2) ℤ) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0) {Γ : Type}
    {Z : SampleDomain → Γ} (y : Fin K → w.A.M.F) (R : ℕ) (hy : ∀ u, LocalModels.IsIntegerStep (y u) R) (hDataZ : ∀ u, Invariant2 Z (y u))
    {p : ℚ × ℚ} (hp : p ≠ 0) : Invariant2 Z ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R hy).supportFiltration.eval2 p) := by
  intro g hg
  have e : (fun u => g • y u) = y := funext fun u => hDataZ u g hg
  have hgy : ∀ u, LocalModels.IsIntegerStep (g • y u) R := fun u => by rw [hDataZ u g hg]; exact hy u
  have h := ZetaTheory.GradedDataEquivariance.gradedData_genericFiber_smul mappedLift hDetOne5 hap g y R hy hgy hp
  have key : ∀ (y' : Fin K → w.A.M.F) (h' : ∀ u, LocalModels.IsIntegerStep (y' u) R), y' = y →
      (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y' R h').supportFiltration.eval2 p = (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R hy).supportFiltration.eval2 p := by
    rintro y' h' rfl
    rfl
  rw [key _ hgy e] at h
  exact h.symm

theorem integral_chart_fibre_gram_le {w : ZeroEstimates.Setup2} {K : ℕ} (mappedLift : Fin K → Matrix (Fin 2) (Fin 2) ℤ)
    (hDetOne5 : ∀ v, (mappedLift v).det = 1) (hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0)
    {s : ℤ} (hoff : ∀ v, mappedLift v 0 0 * s + mappedLift v 0 1 * 1 ≠ 0) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : SampleDomain → Γ}
    {Z : SampleDomain → Δ} (hNondegPair11 : Uniform2 (pair2 B Z))
    (D D₁ : LocalModels.Data2 w.A.M K) (hGEq15 : ∀ u, D.g u = intMatrixCast ℚ (mappedLift u)) (hGCast : ∀ u, D₁.g u = intMatrixCast ℚ (mappedLift u))
    (P Q : Fin K → w.A.M.F) (hP : ∀ u, Invariant2 Z (P u)) (hQ : ∀ u, Invariant2 B (Q u)) {δ₀ : ℝ} {δ₁ : Fin K → ℝ}
    (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (hFixedC3 : Invariant2 Z c) (hc0 : c.mean2 = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ partitionValue w.A.toEquivariantModel B) (c ⊞₂ partitionValue w.A.toEquivariantModel B) ≤ ε) :
    pairing2 (D₁.supportFiltration.eval2 ((s : ℚ), 1)) x ≤ pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) c +
      norm2 x * ((∑ u, δ₁ u + 14 * (K : ℝ))) + norm2 c * ((K : ℝ) * (δ₀ + 2)) +
      (norm2 (D₁.supportFiltration.eval2 ((s : ℚ), 1)) + ((∑ u, δ₁ u + 14 * (K : ℝ)))) * ε := by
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
  have hp0 : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  have hGenericFiberDist : dist ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) hBoxIntegerStep).supportFiltration.eval2 ((s : ℚ), 1))
      ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap b R₁ hib).supportFiltration.eval2 ((s : ℚ), 1) ⊞₂ (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap a R₀ hia).supportFiltration.eval2 ((s : ℚ), 1)) ≤
        10 * K := by
    simpa using TransferCertificate.generic_fiber_add_bound_of_primitive mappedLift hDetOne5 hap (pt := (s, 1)) ⟨by simp, hoff⟩ hNondegPair11 hib hia hBoxIntegerStep hfb hAFixedByZ
  set F₁ := D₁.supportFiltration.eval2 ((s : ℚ), 1) with hF₁
  set F := D.supportFiltration.eval2 ((s : ℚ), 1) with hF
  set F₂ := (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) hBoxIntegerStep).supportFiltration.eval2 ((s : ℚ), 1) with hF₂
  set F' := (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap b R₁ hib).supportFiltration.eval2 ((s : ℚ), 1) with hF'
  set F₀ := (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap a R₀ hia).supportFiltration.eval2 ((s : ℚ), 1) with hF₀
  set y := partitionValue w.A.toEquivariantModel B with hy
  have h12 : dist F₁ F₂ ≤ ∑ u, δ₁ u + 4 * K := by
    have hd := LocalModels.dist_supportFiltration_eval_le D₁ (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) hBoxIntegerStep)
      (by funext u; exact hGCast u) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist (D₁.z u) ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun u => b u ⊞₂ a u) (R₁ + R₀) hBoxIntegerStep).z u) ≤ δ₁ u + 4 := by
      intro u
      show dist (D₁.z u) (b u ⊞₂ a u) ≤ δ₁ u + 4
      have e1 := dist_triangle (D₁.z u) (P u ⊞₂ Q u) (b u ⊞₂ a u)
      have e2 := MetricCone.dist_box_eq_of_compatible (P u) (Q u) (a u) (b u)
      rw [MetricCone.box_comm (b u) (a u)] at e1 ⊢
      linarith [h1 u, ha u, hb u]
    calc dist F₁ F₂ ≤ _ := hd
      _ ≤ ∑ u : Fin K, (δ₁ u + 4) := Finset.sum_le_sum fun u _ => hl u
      _ = ∑ u, δ₁ u + 4 * K := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hDistFZeroFLe : dist F₀ F ≤ K * (δ₀ + 2) := by
    have hd := LocalModels.dist_supportFiltration_eval_le (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap a R₀ hia) D
      (by funext u; exact (hGEq15 u).symm) ((s : ℚ), 1) hp0
    have hl : ∀ u, dist ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap a R₀ hia).z u) (D.z u) ≤ δ₀ + 2 := by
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
  have hz : dist F₁ z₂ ≤ (∑ u, δ₁ u + 14 * K) := by
    linarith [dist_triangle F₁ F₂ z₂]
  have hFPrimeFixedByB : Invariant2 B F' := generic_fibre_fixed_by_stabilizer mappedLift hDetOne5 hap b R₁ hib hfb hp0
  have hFZeroFixedByZ : Invariant2 Z F₀ := generic_fibre_fixed_by_stabilizer mappedLift hDetOne5 hap a R₀ hia hAFixedByZ hp0
  have hy0 : y.mean2 = 0 := by simpa using ZetaTheory.StructuralData.scaledPartition_mean_zero (w := w) 1 B hB
  have hfy : Invariant2 B y := by simpa using ZetaTheory.StructuralData.scaledPartition_fixed (w := w) 1 B hB
  have hN := indep_product_formulas (W := w.A.toEquivariantModel) hind (x := F'.center2) (x' := y) (y := F₀.center2) (y' := c)
    (polar_of_firstMoment_eq_zero (Filtration2.degree_truncation hm F')) (polar_of_firstMoment_eq_zero hy0)
    (polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, Filtration2.degree_truncation hm, hy0]; ring)) (fixedByStabilizer_centered hFPrimeFixedByB) hfy (fixedByStabilizer_centered hFZeroFixedByZ) hFixedC3
  have hCenteredBoxEq : (F' ⊞₂ F₀).center2 = F'.center2 ⊞₂ F₀.center2 := by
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
    rw [e1, hz₂, hCenteredBoxEq, hN.2.1, e2, hExpEqPow2]; ring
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
  have hGramFOneXUpper : pairing2 F₁ x ≤ pairing2 z₂ x + norm2 x * ((∑ u, δ₁ u + 14 * K)) := by
    have e := MetricCone.abs_inner_sub_le_norm_mul_dist x F₁ z₂
    rw [MetricCone.inner_comm x F₁, MetricCone.inner_comm x z₂] at e
    have e' := mul_le_mul_of_nonneg_left hz (normOf_nonneg x)
    linarith [le_abs_self (pairing2 F₁ x - pairing2 z₂ x)]
  have h7 : pairing2 F₀ c ≤ pairing2 F c + norm2 c * (K * (δ₀ + 2)) := by
    have e := MetricCone.abs_inner_sub_le_norm_mul_dist c F₀ F
    rw [MetricCone.inner_comm c F₀, MetricCone.inner_comm c F] at e
    have e' := mul_le_mul_of_nonneg_left hDistFZeroFLe (normOf_nonneg c)
    linarith [le_abs_self (pairing2 F₀ c - pairing2 F c)]
  have hNormZSecondUpper : norm2 z₂ ≤ norm2 F₁ + ((∑ u, δ₁ u + 14 * K)) := by
    have e := ImportedChain.norm_le_norm_add_dist z₂ F₁
    rw [dist_comm] at e
    linarith
  have hMulEpsilonBound := mul_le_mul_of_nonneg_right hNormZSecondUpper hε0
  linarith

end IntegralChartComparison

open IntegralChartComparison

theorem translation_infty_fibre_gram_le {w : ZeroEstimates.Setup2} {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {s : ℤ}
    (hs : ∀ u, s ≠ ν u) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {B : SampleDomain → Γ} {Z : SampleDomain → Δ} (hNondegPair11 : Uniform2 (pair2 B Z))
    (D D₁ : LocalModels.Data2 w.A.M (k + 1)) (hGEq15 : ∀ u : Fin k, D.g u.castSucc = shear6 (ν u))
    (hGCast : ∀ u : Fin k, D₁.g u.castSucc = shear6 (ν u)) (hDLe14 : D.g (Fin.last k) = LocalModels.chartMatrix OnePoint.infty)
    (hLastChart2 : D₁.g (Fin.last k) = LocalModels.chartMatrix OnePoint.infty)
    (P Q : Fin (k + 1) → w.A.M.F) (hP : ∀ u, Invariant2 Z (P u)) (hQ : ∀ u, Invariant2 B (Q u)) {δ₀ : ℝ}
    {δ₁ : Fin (k + 1) → ℝ} (h0 : ∀ u, dist (D.z u) (P u) ≤ δ₀) (h1 : ∀ u, dist (D₁.z u) (P u ⊞₂ Q u) ≤ δ₁ u)
    (x c : w.A.M.F) (hFixedC3 : Invariant2 Z c) (hc0 : c.mean2 = 0) {ε : ℝ}
    (hε : dist (x ⊞₂ partitionValue w.A.toEquivariantModel B) (c ⊞₂ partitionValue w.A.toEquivariantModel B) ≤ ε) :
    pairing2 (D₁.supportFiltration.eval2 ((s : ℚ), 1)) x ≤ pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) c +
      norm2 x * (∑ u, δ₁ u + 14 * ((k + 1 : ℕ) : ℝ)) + norm2 c * (((k + 1 : ℕ) : ℝ) * (δ₀ + 2)) +
      (norm2 (D₁.supportFiltration.eval2 ((s : ℚ), 1)) + (∑ u, δ₁ u + 14 * ((k + 1 : ℕ) : ℝ))) * ε := by
  classical
  set mappedLift : Fin (k + 1) → Matrix (Fin 2) (Fin 2) ℤ :=
    Fin.lastCases !![0, 1; -1, 0] (fun u => TransferCertificate.chartMatrix (ν u)) with hzSpec3
  have hDetOne5 : ∀ v, (mappedLift v).det = 1 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [hzSpec3, Matrix.det_fin_two_of]
    | cast u => simpa [hzSpec3] using TransferCertificate.det_chart_matrix (ν u)
  have hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0 := by
    intro v v' hvv'
    induction v using Fin.lastCases with
    | last =>
      induction v' using Fin.lastCases with
      | last => exact absurd rfl hvv'
      | cast u' => simp [hzSpec3, TransferCertificate.chartMatrix]
    | cast u =>
      induction v' using Fin.lastCases with
      | last => simp [hzSpec3, TransferCertificate.chartMatrix]
      | cast u' =>
        have h := TransferCertificate.pairwise_chart_det_ne_zero hν (fun h : u = u' => hvv' (by rw [h]))
        simpa [hzSpec3] using h
  have hoff : ∀ v, mappedLift v 0 0 * s + mappedLift v 0 1 * 1 ≠ 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [hzSpec3]
    | cast u =>
      have := hs u
      simp [hzSpec3, TransferCertificate.chartMatrix]
      omega
  have hg : ∀ (E : LocalModels.Data2 w.A.M (k + 1)), (∀ u : Fin k, E.g u.castSucc = shear6 (ν u)) →
      E.g (Fin.last k) = LocalModels.chartMatrix OnePoint.infty → ∀ u, E.g u = intMatrixCast ℚ (mappedLift u) := by
    intro E hE hEAux u
    induction u using Fin.lastCases with
    | last =>
      rw [hEAux]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hzSpec3, LocalModels.chartMatrix, intMatrixCast]
    | cast u =>
      rw [hE u]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hzSpec3, TransferCertificate.chartMatrix, shear6, intMatrixCast]
  exact integral_chart_fibre_gram_le mappedLift hDetOne5 hap hoff hNondegPair11 D D₁ (hg D hGEq15 hDLe14) (hg D₁ hGCast hLastChart2) P Q hP hQ h0 h1 x c hFixedC3 hc0 hε

end ZetaTheory.IsAdmissibleZeta.GenericFibreComparison
