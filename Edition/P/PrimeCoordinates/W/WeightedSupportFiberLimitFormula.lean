/- Reading edition
In characteristic p over algebraically closed K, assume a bounded grading and stability of every
step of y at the nodes. Use p^e rescaling and even rounding to split the weighted support limit.
-/

module

public import P.PrimeCoordinates.S.SupportFiltrationEvalShift
public import P.PrimeCoordinates.P.PrimeProjectiveTripleConditions
import P.PrimeCoordinates.I.IntegralProjectiveSupportFiberFormula

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveSupportFibers
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem dist_box_le_right (x y y' : UnitFiltration M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using dist_box_le_add_dist x y x y'

theorem step_property_normalizeTrunc_smul {S : GradedSL2Data M} {y : UnitFiltration M} (hy : ∀ a, S.IsStableUnderGradedShifts (y.step a)) {c : ℝ≥0} (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.IsStableUnderGradedShifts ((normalizeTrunc R (c • y)).step a) := by
  rw [normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate, Filtration2.smul_step_of_ne_zero hc]
  split_ifs
  · exact ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  · exact hy _
  · exact ⟨fun _ => (SubmoduleModel.Sub.endoMap_bot _).le, fun _ => ⟨(SubmoduleModel.Sub.endoMap_bot _).le, (SubmoduleModel.Sub.endoMap_bot _).le⟩⟩

theorem eventually_dist_normalizeTrunc_le (z : UnitFiltration M) : ∀ᶠ R : ℕ in atTop, dist z (normalizeTrunc R z) ≤ 1 + √M.mass2 := by
  have lim := (z.tendsto_truncate.comp tendsto_natCast_atTop_atTop).eventually (Metric.closedBall_mem_nhds z one_pos)
  filter_upwards [lim] with R hR
  refine (dist_triangle _ (z.truncate2 R) _).trans (add_le_add (dist_comm z _ ▸ hR) ?_)
  exact (Filtration2.dist_discretize_le one_pos _).trans_eq (one_mul _)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem abs_scaled_weight_sub_wt_le_two (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = (p : ℝ≥0) ^ e * ω v := ⟨_, rfl⟩
  have h₁ : ((⌊t / 2⌋₊ : ℝ≥0) : ℝ) ≤ (t / 2 : ℝ≥0) := NNReal.coe_le_coe.2 (Nat.floor_le zero_le)
  have h₂ : ((t / 2 : ℝ≥0) : ℝ) < (⌊t / 2⌋₊ + 1 : ℝ≥0) := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  rw [wt, ← ht, abs_le]
  push_cast at h₁ h₂ ⊢
  constructor <;> linarith

theorem tendsto_rescaled_score_smul {X : Type*} [MetricSpace X] [MetricCone X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, norm2 (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (hMaxPair : ∀ e, IsMaximizingPair (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((diagonalPairScore (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (projectivePairEval (f e) (g e) s)) atTop (𝓝 (limitDensity C ω • x (limitSlopeMap C ω s))) := by
  obtain ⟨limVal, val⟩ := limitDensity_spec C ω f g hMaxPair
  have coef : Tendsto (fun e => ((p : ℝ≥0) ^ e)⁻¹ * ((diagonalPairScore (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (limitDensity C ω)) := by
    refine NNReal.tendsto_coe.1 (limVal.congr fun e => ?_)
    obtain ⟨f₀, g₀, hMaxPair0, nonneg⟩ := exists_maximizing_nonneg (wt p ω e) (fun v => even_two_mul _) C
    have cast : ((diagonalPairScore (wt p ω e) C (f e) (g e)).toNat : ℝ) = diagonalPairScore (wt p ω e) C (f e) (g e) := by
      exact_mod_cast Int.toNat_of_nonneg (nonneg.trans ((hMaxPair e).2 f₀ g₀ hMaxPair0.1))
    push_cast
    rw [cast, div_eq_inv_mul]
  rcases (zero_le (a := limitDensity C ω)).eq_or_lt with zero | pos
  · rw [← zero, MetricCone.zero_smul2, tendsto_iff_dist_tendsto_zero]
    have := (NNReal.tendsto_coe.2 coef).mul_const r
    rw [← zero, NNReal.coe_zero, zero_mul] at this
    exact this.congr fun e => by rw [← hx (projectivePairEval (f e) (g e) s), ← normOf_smul, norm2]
  · have := (MetricCone.continuous_smul2.tendsto (limitDensity C ω, x (limitSlopeMap C ω s))).comp (coef.prodMk_nhds tendsto_const_nhds)
    exact this.congr' ((val pos).mono fun e he => by simp only [he, Function.comp_apply])

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : SL2GradedModel M} {m : ℕ} (hS : S.toIntegerGrading.boundedStepSet m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → UnitFiltration M} (hy : ∀ v ∈ C, ∀ a, S.IsStableUnderGradedShifts ((y (embed2 p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (embed2 p v) = ω v) (s : OnePoint (ZMod p))
include hS hy hw

theorem dist_scaled_supportFiberLimit_le (e : ℕ) {f g : (ZMod p)[X]} (hMaxPair : IsMaximizingPair (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • supportFiberLimit p (C.map (embed2 p)) (fun v => w v • S.pointFiltration v ⊞₂ y v) (embed2 p s))
      (((diagonalPairScore (wt p ω e) C f g).toNat : ℝ≥0) • S.pointFiltration (embed2 p (projectivePairEval f g s)) ⊞₂
        (p : ℝ≥0) ^ e • supportFiberLimit p (C.map (embed2 p)) y (embed2 p s)) ≤
      C.card * (2 * norm2 S.toIntegerGrading.filtration + 2 * (1 + √M.mass2)) := by
  have hPowNeZero : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨R, hR⟩ := (((C.map (embed2 p)).eventually_all).2 fun v _ =>
    eventually_dist_normalizeTrunc_le ((p : ℝ≥0) ^ e • y v)).exists
  obtain ⟨z, hz⟩ : ∃ z : OnePoint K → UnitFiltration M, z = fun v => normalizeTrunc R ((p : ℝ≥0) ^ e • y v) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : OnePoint K → ℕ, ∀ v, a (embed2 p v) = wt p ω e v :=
    ⟨Function.extend (embed2 p) (wt p ω e) 0, (embed2 p).injective.extend_apply _ _⟩
  have exact := supportFiberLimit_even_weights p hS C hMaxPair (z := z) (z' := fun v => (a v : ℝ≥0) • S.pointFiltration v ⊞₂ z v)
    (fun v _ => ⟨R, hz ▸ boundedBy_rounded_truncation R _⟩) (fun v hWitness => hz ▸ step_property_normalizeTrunc_smul (hy v hWitness) hPowNeZero R)
    (fun v _ => by rw [ha, wt]) s
  have scale : ∀ x : OnePoint K → UnitFiltration M, (p : ℝ≥0) ^ e • supportFiberLimit p (C.map (embed2 p)) x (embed2 p s) =
      supportFiberLimit p (C.map (embed2 p)) (fun v => (p : ℝ≥0) ^ e • x v) (embed2 p s) := fun x => by
    rw [← supportFiberLimit_prime_smul, (frobenius_fixes_prime_points p e s).1]
  have hDistLe : ∀ v ∈ C, dist ((p : ℝ≥0) ^ e • y (embed2 p v)) (z (embed2 p v)) ≤ 1 + √M.mass2 := fun v hWitness =>
    hz ▸ hR _ (Finset.mem_map_of_mem _ hWitness)
  have h₁ := dist_supportFiberLimit_le p (C.map (embed2 p)) (fun v => (p : ℝ≥0) ^ e • (w v • S.pointFiltration v ⊞₂ y v))
    (fun v => (a v : ℝ≥0) • S.pointFiltration v ⊞₂ z v) (embed2 p s)
  have h₂ := dist_supportFiberLimit_le p (C.map (embed2 p)) (fun v => (p : ℝ≥0) ^ e • y v) z (embed2 p s)
  rw [Finset.sum_map] at h₁ h₂
  replace h₂ := h₂.trans (Finset.sum_le_card_nsmul C _ _ hDistLe)
  replace h₁ := h₁.trans (Finset.sum_le_card_nsmul C _ (2 * norm2 S.toIntegerGrading.filtration + (1 + √M.mass2)) fun v hWitness => by
    rw [smul_box, ← mul_smul, hw v hWitness, ha]
    refine (dist_box_le_add_dist _ _ _ _).trans (add_le_add ?_ (hDistLe v hWitness))
    rw [dist_scale, ← norm2, norm_orbit_eq_norm_filtration]
    exact mul_le_mul_of_nonneg_right (abs_scaled_weight_sub_wt_le_two p ω e v) (normOf_nonneg _))
  rw [exact, nsmul_eq_mul] at h₁
  rw [scale, scale]
  refine (dist_triangle _ _ _).trans ((add_le_add h₁ (dist_box_le_right _ _ _)).trans ?_)
  rw [nsmul_eq_mul, dist_comm] at h₂
  linarith

theorem supportFiberLimit_add_weighted_of_bounded : supportFiberLimit p (C.map (embed2 p)) (fun v => w v • S.pointFiltration v ⊞₂ y v) (embed2 p s) =
    limitDensity C ω • S.pointFiltration (embed2 p (limitSlopeMap C ω s)) ⊞₂ supportFiberLimit p (C.map (embed2 p)) y (embed2 p s) := by
  choose f g hMaxPair _ using fun e => exists_maximizing_nonneg (wt p ω e) (fun v => even_two_mul _) C
  have star := tendsto_rescaled_score_smul p (fun l => S.pointFiltration (embed2 p l)) (fun l => norm_orbit_eq_norm_filtration S _) C ω hMaxPair s
  have sum := (continuous_box.tendsto (_, supportFiberLimit p (C.map (embed2 p)) y (embed2 p s))).comp
    (star.prodMk_nhds tendsto_const_nhds)
  have small : Tendsto (fun e : ℕ => ((p : ℝ) ^ e)⁻¹ * (C.card * (2 * norm2 S.toIntegerGrading.filtration + 2 * (1 + √M.mass2)))) atTop
      (𝓝 0) := by
    have one : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small))
    sum
  have hPowNeZero : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := mul_le_mul_of_nonneg_left (dist_scaled_supportFiberLimit_le p hS C hy hw s e (hMaxPair e)) (((p : ℝ≥0) ^ e)⁻¹).coe_nonneg
  rw [← MetricCone.dist_smul_smul, smul_box, inv_smul_smul₀ hPowNeZero, inv_smul_smul₀ hPowNeZero, ← mul_smul, dist_comm] at this
  simpa using this

end AuxiliaryTheory.PrimeCoordinates.ProjectiveSupportFibers
