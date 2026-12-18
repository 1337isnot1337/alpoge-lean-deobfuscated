/- Reading edition
Defines isBoundedMeasurable and weightedSlope. It proves that bound at 0 for
prefixProfile 1 profiles equals the integral over admissibleWindow p of the sum over i
of weightedSlope squared, and proves measurability and, under
StandardWindowConventions, integrability of that integrand sum for bounded measurable
profiles. Under the same hypotheses it also proves a one-sided stability estimate: if every ω and c
profile has logDistanceSq at most δ from its primed counterpart, then the primed bound is at most
(1 + ε) times the unprimed bound plus (1 + ε⁻¹) * 4 * (r + 1) ^ 3 * N.card ^ 2 * δ,
for ε > 0.
Warning: abs_rho_le_half proves |rho2 r i| ≤ r / 2, not ≤ 1 / 2. Warning:
hPowNonneg10 is the hypothesis that ω v μ ≤ omegaBound v for all v and μ, not a power
or nonnegativity statement. Warning: integral_sq_diff_eq_subspaceDist proves equality
with logDistanceSq of the prefixProfile 1 profiles; no subspace distance appears in
its statement.
-/

module
public import P.Zeta.A.AffineRampTablesAndIntegralBound
public import P.Zeta.L.LevelOneLineFamily
public import P.ZeroEstimates.F.FibreNormSquaredIntegrandProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ConeBoundStability
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.ProjectiveLineShells ZetaTheory.ProjectiveLineShells.LevelOneEnergyBound

variable {p : ℕ} [Fact p.Prime] {r : ℕ}

def isBoundedMeasurable (f : ℝ → ℝ≥0) : Prop := Measurable f ∧ ∃ B : ℝ≥0, ∀ μ, f μ ≤ B

theorem add_sq_le_weighted (x d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (x + d) ^ 2 ≤ (1 + ε) * x ^ 2 + (1 + ε⁻¹) * d ^ 2 := by
  have h1 : ε⁻¹ * (ε * x - d) ^ 2 = ε * x ^ 2 - 2 * x * d + ε⁻¹ * d ^ 2 := by
    field_simp
    ring
  have h2 := mul_nonneg (inv_nonneg.2 hε.le) (sq_nonneg (ε * x - d))
  nlinarith

def weightedSlope (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (i : Fin (r + 1))
    (μ : ℝ) : ℝ :=
  ((μ.toNNReal * limitDensity N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) * ProjectiveLineShells.rho2 r i +
    ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2)

omit [Fact p.Prime] in
theorem bound_eq_integral_sum [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    bound p r N (fun v => ZeroEstimates.Cone.prefixProfile 1 (ω v)) (fun v => ZeroEstimates.Cone.prefixProfile 1 (c v)) 0 =
      ∫ μ in admissibleWindow p, ∑ i, weightedSlope (r := r) N ω c i μ ^ 2 ∂logMeasure p := by
  simp only [bound, weightedSlope, ZeroEstimates.Cone.scaledNormalizedWeight, ZeroEstimates.Cone.prefixProfile, Nat.zero_lt_one, ite_true]

theorem abs_limitDensity_diff_le (N : Finset (OnePoint (ZMod p))) (ω ω' : OnePoint (ZMod p) → ℝ → ℝ≥0) {μ : ℝ}
    (hμ : 0 < μ) :
    |((μ.toNNReal * limitDensity N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) -
        ((μ.toNNReal * limitDensity N (fun v => ω' v μ / μ.toNNReal) : ℝ≥0) : ℝ)| ≤
      ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ| := by
  have h1 := limitDensity_lipschitz N (fun v => ω v μ / μ.toNNReal) (fun v => ω' v μ / μ.toNNReal)
  simp only [NNReal.coe_mul, NNReal.coe_div, Real.coe_toNNReal _ hμ.le] at h1 ⊢
  rw [← mul_sub, abs_mul, abs_of_pos hμ]
  calc _ ≤ μ * ∑ v ∈ N, |(ω v μ : ℝ) / μ - ω' v μ / μ| := mul_le_mul_of_nonneg_left h1 hμ.le
    _ = ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← sub_div, abs_div, abs_of_pos hμ]
      field_simp

theorem abs_rho_le_half (i : Fin (r + 1)) : |ProjectiveLineShells.rho2 r i| ≤ (r : ℝ) / 2 := by
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.is_lt
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [ProjectiveLineShells.rho2]
  rw [abs_le]
  constructor <;> linarith

theorem abs_integrand_le (hW : ZeroEstimates.StandardWindowConventions) (N : Finset (OnePoint (ZMod p)))
    {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0} {omegaBound cBound : OnePoint (ZMod p) → ℝ≥0} (hω : ∀ v μ, ω v μ ≤ omegaBound v)
    (hc : ∀ v μ, c v μ ≤ cBound v) (i : Fin (r + 1)) {μ : ℝ} (hμ : μ ∈ admissibleWindow p) :
    |weightedSlope (r := r) N ω c i μ| ≤
      ((p : ℝ) * limitDensity N (fun _ => 0) + ∑ v ∈ N, (omegaBound v : ℝ)) * r + ∑ v ∈ N, ((cBound v : ℝ) + r * omegaBound v) := by
  rw [hW.1 p] at hμ
  have hμ0 : (0 : ℝ) < μ := by linarith [hμ.1]
  have hg := abs_limitDensity_diff_le N ω (fun _ _ => 0) hμ0
  simp only [zero_div, NNReal.coe_zero, sub_zero, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le,
    NNReal.abs_eq] at hg
  have hg' : ((μ.toNNReal * limitDensity N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) ≤
      (p : ℝ) * limitDensity N (fun _ => 0) + ∑ v ∈ N, (omegaBound v : ℝ) := by
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
    have h1 := (abs_le.1 hg).2
    have h2 : μ * (limitDensity N (fun _ => 0) : ℝ) ≤ p * limitDensity N (fun _ => 0) :=
      mul_le_mul_of_nonneg_right hμ.2.le (NNReal.coe_nonneg _)
    have h3 : ∑ v ∈ N, (ω v μ : ℝ) ≤ ∑ v ∈ N, (omegaBound v : ℝ) :=
      Finset.sum_le_sum fun v _ => by exact_mod_cast hω v μ
    linarith
  have hS0 : 0 ≤ ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) := by positivity
  have hS : ∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) ≤ ∑ v ∈ N, ((cBound v : ℝ) + r * omegaBound v) :=
    Finset.sum_le_sum fun v _ => by
      have h1 : (c v μ : ℝ) ≤ cBound v := by exact_mod_cast hc v μ
      have h2 : (ω v μ : ℝ) ≤ omegaBound v := by exact_mod_cast hω v μ
      have h3 : (0 : ℝ) ≤ ω v μ := NNReal.coe_nonneg _
      have h4 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
  have hItem := abs_rho_le_half i
  have hr : (r : ℝ) / 2 ≤ r := by have : (0 : ℝ) ≤ r := Nat.cast_nonneg _; linarith
  unfold weightedSlope
  calc _ ≤ |((μ.toNNReal * limitDensity N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ) * ProjectiveLineShells.rho2 r i| +
        |∑ v ∈ N, ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2)| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, NNReal.abs_eq, abs_of_nonneg hS0]
      exact add_le_add (mul_le_mul hg' (hItem.trans hr) (abs_nonneg _) (by positivity)) hS

omit [Fact p.Prime] in
theorem measurable_integrand [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0}
    (hω : ∀ v, Measurable (ω v)) (hc : ∀ v, Measurable (c v)) (i : Fin (r + 1)) :
    Measurable (weightedSlope (r := r) N ω c i) := by
  have hd : Measurable fun μ : ℝ => (limitDensity N (fun v => ω v μ / μ.toNNReal) : ℝ) :=
    (ZeroEstimates.Cone.PerturbedInterpolationNorm.continuous_limit_density2 N).measurable.comp
      (measurable_pi_iff.mpr fun v => (hω v).div measurable_real_toNNReal)
  unfold weightedSlope
  simp only [NNReal.coe_mul]
  exact ((measurable_real_toNNReal.coe_nnreal_real.mul hd).mul_const _).add
    (Finset.measurable_sum _ fun v _ =>
      (hc v).coe_nnreal_real.add ((measurable_const.mul (hω v).coe_nnreal_real).div_const _))

omit [Fact p.Prime] in
theorem integrableOn_of_bounded2 (hW : ZeroEstimates.StandardWindowConventions) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ μ ∈ admissibleWindow p, |f μ| ≤ C) : IntegrableOn f (admissibleWindow p) (logMeasure p) := by
  have : IsFiniteMeasure (logMeasure p) := AuxiliaryTheory.CoordinateModels.ProjectionDecomposition.is_finite_measure_log_measure2
  refine Measure.integrableOn_of_bounded (measure_ne_top _ _) hf.aestronglyMeasurable (M := C) ?_
  exact ae_restrict_of_forall_mem (by rw [hW.1 p]; exact measurableSet_Ioo) fun μ hμ => by
    rw [Real.norm_eq_abs]
    exact hC μ hμ

omit [Fact p.Prime] in
theorem integrableOn_sq_diff (hW : ZeroEstimates.StandardWindowConventions) {X Y : ℝ → ℝ≥0} (hX : isBoundedMeasurable X) (hY : isBoundedMeasurable Y) :
    IntegrableOn (fun μ => ((X μ : ℝ) - Y μ) ^ 2) (admissibleWindow p) (logMeasure p) := by
  obtain ⟨hXm, boundX, hBX⟩ := hX
  obtain ⟨hYMeasurable, hYBound, hYAux⟩ := hY
  refine integrableOn_of_bounded2 hW ((hXm.coe_nnreal_real.sub hYMeasurable.coe_nnreal_real).pow_const 2)
    (C := ((boundX : ℝ) + hYBound) ^ 2) fun μ _ => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  have h1 : (X μ : ℝ) ≤ boundX := by exact_mod_cast hBX μ
  have h2 : (Y μ : ℝ) ≤ hYBound := by exact_mod_cast hYAux μ
  have h3 : (0 : ℝ) ≤ X μ := NNReal.coe_nonneg _
  have h4 : (0 : ℝ) ≤ Y μ := NNReal.coe_nonneg _
  exact sq_le_sq' (by linarith) (by linarith)

theorem integrableOn_integrand_sum (hW : ZeroEstimates.StandardWindowConventions) (N : Finset (OnePoint (ZMod p)))
    {ω c : OnePoint (ZMod p) → ℝ → ℝ≥0} (hω : ∀ v, isBoundedMeasurable (ω v)) (hc : ∀ v, isBoundedMeasurable (c v)) :
    IntegrableOn (fun μ => ∑ i, weightedSlope (r := r) N ω c i μ ^ 2) (admissibleWindow p) (logMeasure p) := by
  choose omegaBound hPowNonneg10 using fun v => (hω v).2
  choose cBound hBc using fun v => (hc v).2
  have h : ∀ i, IntegrableOn (fun μ => weightedSlope (r := r) N ω c i μ ^ 2) (admissibleWindow p) (logMeasure p) := fun i =>
    integrableOn_of_bounded2 hW ((measurable_integrand N (fun v => (hω v).1) (fun v => (hc v).1) i).pow_const 2)
      fun μ hμ => by
        have h1 := abs_integrand_le hW N hPowNonneg10 hBc i hμ
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  exact (integrable_finsetSum _ fun i _ => h i : Integrable _ ((logMeasure p).restrict (admissibleWindow p)))

omit [Fact p.Prime] in
theorem integral_sq_diff_eq_subspaceDist [Fact p.Prime] (hW : ZeroEstimates.StandardWindowConventions) (X Y : ℝ → ℝ≥0) :
    ∫ μ in admissibleWindow p, ((X μ : ℝ) - Y μ) ^ 2 ∂logMeasure p =
      ZeroEstimates.Cone.logDistanceSq p 1 (ZeroEstimates.Cone.prefixProfile 1 X) (ZeroEstimates.Cone.prefixProfile 1 Y) := by
  have hs : MeasurableSet (admissibleWindow p) := by rw [hW.1 p]; exact measurableSet_Ioo
  simp only [ZeroEstimates.Cone.logDistanceSq, Finset.sum_range_one, ZeroEstimates.Cone.prefixProfile, Nat.zero_lt_one, ite_true, logDistSq]
  rw [← integral_indicator hs]
  congr 1
  funext μ
  simp only [ZeroEstimates.cut2, Set.indicator]
  split_ifs <;> simp

theorem integrand_sub_le (N : Finset (OnePoint (ZMod p))) (ω c ω' c' : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (i : Fin (r + 1)) {μ : ℝ} (hμ : 0 < μ) :
    (weightedSlope (r := r) N ω' c' i μ - weightedSlope (r := r) N ω c i μ) ^ 2 ≤
      ((r : ℝ) + 1) ^ 2 * (2 * N.card) *
        ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) := by
  have hg := abs_limitDensity_diff_le N ω' ω hμ
  have hItem := abs_rho_le_half i
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  set A := ∑ v ∈ N, |(ω v μ : ℝ) - ω' v μ|
  set C := ∑ v ∈ N, |(c v μ : ℝ) - c' v μ|
  have hANonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hCNonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hgA : |((μ.toNNReal * limitDensity N (fun v => ω' v μ / μ.toNNReal) : ℝ≥0) : ℝ) -
      ((μ.toNNReal * limitDensity N (fun v => ω v μ / μ.toNNReal) : ℝ≥0) : ℝ)| ≤ A := by
    refine hg.trans (le_of_eq (Finset.sum_congr rfl fun v _ => abs_sub_comm _ _))
  have hS : |∑ v ∈ N, (((c' v μ : ℝ) + r * (ω' v μ : ℝ) / 2) - ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2))| ≤
      C + r / 2 * A := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have e : ((c' v μ : ℝ) + r * (ω' v μ : ℝ) / 2) - ((c v μ : ℝ) + r * (ω v μ : ℝ) / 2) =
        -((c v μ : ℝ) - c' v μ) + -(r / 2 * ((ω v μ : ℝ) - ω' v μ)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r / 2)]
  have hD : |weightedSlope (r := r) N ω' c' i μ - weightedSlope (r := r) N ω c i μ| ≤ ((r : ℝ) + 1) * (A + C) := by
    unfold weightedSlope
    rw [show ∀ a b x y : ℝ, (a * ProjectiveLineShells.rho2 r i + x) - (b * ProjectiveLineShells.rho2 r i + y) = (a - b) * ProjectiveLineShells.rho2 r i + (x - y) by
      intros; ring, ← Finset.sum_sub_distrib]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 := mul_le_mul hgA hItem (abs_nonneg _) hANonneg
    nlinarith
  have hsq : (A + C) ^ 2 ≤ N.card * ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) ^ 2 := by
    rw [show A + C = ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) from
      (Finset.sum_add_distrib).symm]
    exact sq_sum_le_card_mul_sum_sq
  have h2 : ∑ v ∈ N, (|(ω v μ : ℝ) - ω' v μ| + |(c v μ : ℝ) - c' v μ|) ^ 2 ≤
      2 * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := sq_nonneg (|(ω v μ : ℝ) - ω' v μ| - |(c v μ : ℝ) - c' v μ|)
    rw [← sq_abs ((ω v μ : ℝ) - ω' v μ), ← sq_abs ((c v μ : ℝ) - c' v μ)]
    nlinarith
  have hDiffSqLe : (weightedSlope (r := r) N ω' c' i μ - weightedSlope (r := r) N ω c i μ) ^ 2 ≤ ((r : ℝ) + 1) ^ 2 * (A + C) ^ 2 := by
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hD 2
  have hN : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  calc _ ≤ ((r : ℝ) + 1) ^ 2 * (A + C) ^ 2 := hDiffSqLe
    _ ≤ ((r : ℝ) + 1) ^ 2 * (N.card * (2 * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2))) :=
      mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left h2 hN)) (by positivity)
    _ = _ := by ring

theorem bound_le_of_close_profiles (hW : ZeroEstimates.StandardWindowConventions) (N : Finset (OnePoint (ZMod p)))
    {ω c ω' c' : OnePoint (ZMod p) → ℝ → ℝ≥0} (hω : ∀ v, isBoundedMeasurable (ω v)) (hc : ∀ v, isBoundedMeasurable (c v))
    (hOmegaPrime : ∀ v, isBoundedMeasurable (ω' v)) (hc' : ∀ v, isBoundedMeasurable (c' v)) {δ : ℝ}
    (hdω : ∀ v, ZeroEstimates.Cone.logDistanceSq p 1 (ZeroEstimates.Cone.prefixProfile 1 (ω v)) (ZeroEstimates.Cone.prefixProfile 1 (ω' v)) ≤ δ)
    (hdc : ∀ v, ZeroEstimates.Cone.logDistanceSq p 1 (ZeroEstimates.Cone.prefixProfile 1 (c v)) (ZeroEstimates.Cone.prefixProfile 1 (c' v)) ≤ δ)
    {ε : ℝ} (hε : 0 < ε) :
    bound p r N (fun v => ZeroEstimates.Cone.prefixProfile 1 (ω' v)) (fun v => ZeroEstimates.Cone.prefixProfile 1 (c' v)) 0 ≤
      (1 + ε) * bound p r N (fun v => ZeroEstimates.Cone.prefixProfile 1 (ω v)) (fun v => ZeroEstimates.Cone.prefixProfile 1 (c v)) 0 +
        (1 + ε⁻¹) * (4 * ((r : ℝ) + 1) ^ 3 * (N.card : ℝ) ^ 2 * δ) := by
  have hs : MeasurableSet (admissibleWindow p) := by rw [hW.1 p]; exact measurableSet_Ioo
  rw [bound_eq_integral_sum, bound_eq_integral_sum]
  set M : ℝ := ((r : ℝ) + 1) ^ 3 * (2 * N.card) with hM
  have hMNonneg : 0 ≤ M := by positivity
  have hQi : ∀ v ∈ N, IntegrableOn (fun μ => ((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2)
      (admissibleWindow p) (logMeasure p) := fun v _ => (integrableOn_sq_diff hW (hω v) (hOmegaPrime v)).add (integrableOn_sq_diff hW (hc v) (hc' v))
  have hQ : IntegrableOn (fun μ => ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2))
      (admissibleWindow p) (logMeasure p) := (integrable_finsetSum _ hQi : Integrable _ ((logMeasure p).restrict (admissibleWindow p)))
  have hH := integrableOn_integrand_sum (r := r) hW N hω hc
  have hSumSqLe : ∀ μ ∈ admissibleWindow p, ∑ i, weightedSlope (r := r) N ω' c' i μ ^ 2 ≤
      (1 + ε) * ∑ i, weightedSlope (r := r) N ω c i μ ^ 2 +
        (1 + ε⁻¹) * (M * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2)) := by
    intro μ hμ
    have hμ0 : (0 : ℝ) < μ := by rw [hW.1 p] at hμ; linarith [hμ.1]
    have hInvEpsilonLower : 0 ≤ 1 + ε⁻¹ := by positivity
    calc ∑ i, weightedSlope (r := r) N ω' c' i μ ^ 2
        = ∑ i, (weightedSlope (r := r) N ω c i μ + (weightedSlope (r := r) N ω' c' i μ - weightedSlope (r := r) N ω c i μ)) ^ 2 := by
          simp only [add_sub_cancel]
      _ ≤ ∑ i, ((1 + ε) * weightedSlope (r := r) N ω c i μ ^ 2 +
            (1 + ε⁻¹) * (weightedSlope (r := r) N ω' c' i μ - weightedSlope (r := r) N ω c i μ) ^ 2) :=
          Finset.sum_le_sum fun i _ => add_sq_le_weighted _ _ hε
      _ = (1 + ε) * ∑ i, weightedSlope (r := r) N ω c i μ ^ 2 +
            (1 + ε⁻¹) * ∑ i, (weightedSlope (r := r) N ω' c' i μ - weightedSlope (r := r) N ω c i μ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hInvEpsilonLower)
          calc _ ≤ ∑ _i : Fin (r + 1), ((r : ℝ) + 1) ^ 2 * (2 * N.card) *
                ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) :=
                Finset.sum_le_sum fun i _ => integrand_sub_le N ω c ω' c' i hμ0
            _ = _ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hM]
                push_cast
                ring
  have hSumSqIntegrable := integrableOn_integrand_sum (r := r) hW N hOmegaPrime hc'
  have hA : IntegrableOn (fun μ => (1 + ε) * ∑ i, weightedSlope (r := r) N ω c i μ ^ 2) (admissibleWindow p) (logMeasure p) :=
    Integrable.const_mul hH (1 + ε)
  have hB : IntegrableOn (fun μ => (1 + ε⁻¹) * (M * ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 +
      ((c v μ : ℝ) - c' v μ) ^ 2))) (admissibleWindow p) (logMeasure p) :=
    Integrable.const_mul (Integrable.const_mul hQ M) (1 + ε⁻¹)
  have hint := setIntegral_mono_on hSumSqIntegrable (Integrable.add hA hB) hs hSumSqLe
  simp only [Pi.add_apply] at hint
  rw [integral_add hA hB, integral_const_mul, integral_const_mul, integral_const_mul] at hint
  have hIQ : ∫ μ in admissibleWindow p, ∑ v ∈ N, (((ω v μ : ℝ) - ω' v μ) ^ 2 + ((c v μ : ℝ) - c' v μ) ^ 2) ∂logMeasure p ≤
      N.card * (2 * δ) := by
    rw [integral_finsetSum _ hQi]
    calc _ ≤ ∑ _v ∈ N, 2 * δ := Finset.sum_le_sum fun v _ => by
          rw [integral_add (integrableOn_sq_diff hW (hω v) (hOmegaPrime v)) (integrableOn_sq_diff hW (hc v) (hc' v)),
            integral_sq_diff_eq_subspaceDist hW, integral_sq_diff_eq_subspaceDist hW]
          linarith [hdω v, hdc v]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hInvEpsilonLower : 0 ≤ 1 + ε⁻¹ := by positivity
  refine hint.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hIQ hMNonneg) hInvEpsilonLower)).trans (le_of_eq ?_))
  rw [hM]
  ring

end ZetaTheory.ConeBoundStability
