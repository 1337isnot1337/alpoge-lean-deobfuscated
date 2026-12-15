/- Reading edition
Combines weight rounding estimates and convergence of maximizing polynomial pairs to
express weighted projective support fiber limits using the limiting density and slope map.
-/

module
public import P.PrimeCoordinates.P.PencilPairScoreFiberShift
public import P.PrimeCoordinates.P.ProjectiveTripleCompatibilityDefs
import P.PrimeCoordinates.I.IntegralProjectiveFiberDecomposition

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiniteFieldDist
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem dist_box_le_right (x y y' : TriBits M) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by
  simpa using MetricCone.dist_box_eq_of_compatible x y x y'

theorem step_property_normalizeTrunc_smul {S : GradedSL2Data M} {y : TriBits M} (hy : ∀ a, S.BoundedTensorSublattice (y.step a)) {c : ℝ≥0}
    (hc : c ≠ 0) (R : ℕ)
    (a : ℝ) : S.BoundedTensorSublattice ((normalizeTrunc R (c • y)).step a) := by
  have top : S.BoundedTensorSublattice ⊤ := ⟨fun _ => le_top, fun _ => ⟨le_top, le_top⟩⟩
  have bot : S.BoundedTensorSublattice ⊥ :=
    ⟨fun _ => (SubmoduleModel.Sub.endoMap_bot _).le, fun _ =>
        ⟨(SubmoduleModel.Sub.endoMap_bot _).le, (SubmoduleModel.Sub.endoMap_bot _).le⟩⟩
  simp only [LocalModels.normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate]
  split_ifs
  · exact top
  · rw [Filtration2.smul_step_of_ne_zero hc]
    exact hy _
  · exact bot

theorem eventually_dist_normalizeTrunc_le (z : TriBits M) : ∀ᶠ R : ℕ in atTop, dist z (normalizeTrunc R z) ≤
    1 + √M.mass2 := by
  have controlled_approx_of_same_point := ((Filtration2.tendsto_truncate z).comp tendsto_natCast_atTop_atTop).eventually
      (Metric.ball_mem_nhds z one_pos)
  filter_upwards [controlled_approx_of_same_point] with R hR
  have clip : dist z (Filtration2.truncate2 (R : ℝ≥0) z) ≤ 1 := by
    rw [dist_comm]
    exact (Metric.mem_ball.1 hR).le
  have round := Filtration2.dist_discretize_le (θ := 0) one_pos (Filtration2.truncate2 (R : ℝ≥0) z)
  rw [one_mul, FiniteRankModel.lattice_unitDim_eq] at round
  exact (dist_triangle _ _ _).trans (add_le_add clip round)

variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem abs_scaled_weight_sub_wt_le_two (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) :
    |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ) - (wt p ω e v : ℝ≥0)| ≤ 2 := by
  have lo := NNReal.coe_le_coe.2 (Nat.floor_le (zero_le : (0 : ℝ≥0) ≤ (p : ℝ≥0) ^ e * ω v / 2))
  have hi := NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one ((p : ℝ≥0) ^ e * ω v / 2))
  have hw : ((wt p ω e v : ℝ≥0) : ℝ) = 2 * ((⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℝ≥0) : ℝ) := by simp [wt]
  rw [hw, abs_le]
  push_cast at lo hi ⊢
  constructor <;> linarith

theorem tendsto_rescaled_score_smul {X : Type*} [MetricSpace X] [MetricCone X] (x : OnePoint (ZMod p) → X) {r : ℝ}
    (hx : ∀ l, norm2 (x l) = r) (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0)
    {f g : ℕ → (ZMod p)[X]} (hWeightRelation2 : ∀ e, IsMaximizingPair (wt p ω e) C (f e) (g e)) (s : OnePoint (ZMod p)) :
    Tendsto (fun e => (((p : ℝ≥0) ^ e)⁻¹ * ((diagonalPairScore (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) •
      x (projectivePairEval (f e) (g e) s)) atTop (𝓝 (limitDensity C ω • x (limitSlopeMap C ω s))) := by
  obtain ⟨limitValue, val⟩ := limitDensity_spec C ω f g hWeightRelation2
  have cut : ∀ e, ((((p : ℝ≥0) ^ e)⁻¹ *
      ((diagonalPairScore (wt p ω e) C (f e) (g e)).toNat : ℝ≥0) : ℝ≥0) : ℝ) =
      max ((diagonalPairScore (wt p ω e) C (f e) (g e) : ℝ) / p ^ e) 0 := by
    intro e
    have hp : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) e
    rcases le_total (diagonalPairScore (wt p ω e) C (f e) (g e)) 0 with h | h
    · rw [Int.toNat_of_nonpos h, max_eq_right
        (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hp.le)]
      simp
    · have hn : (((diagonalPairScore (wt p ω e) C (f e) (g e)).toNat : ℕ) : ℝ) =
        (diagonalPairScore (wt p ω e) C (f e) (g e) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h
      rw [max_eq_left (div_nonneg (by exact_mod_cast h) hp.le)]
      push_cast
      rw [hn, div_eq_inv_mul]
  have hScaledValTendsto : Tendsto (fun e =>
      ((p : ℝ≥0) ^ e)⁻¹ * ((diagonalPairScore (wt p ω e) C (f e) (g e)).toNat : ℝ≥0)) atTop
      (𝓝 (limitDensity C ω)) := by
    have := limitValue.max (tendsto_const_nhds (x := (0 : ℝ)))
    rw [max_eq_left (limitDensity C ω).coe_nonneg] at this
    exact NNReal.tendsto_coe.1 (this.congr fun e => (cut e).symm)
  rcases (zero_le : (0 : ℝ≥0) ≤ limitDensity C ω).eq_or_lt with h0 | h0
  ·
    rw [← h0, MetricCone.zero_smul2, tendsto_iff_dist_tendsto_zero]
    rw [← h0] at hScaledValTendsto
    have := (NNReal.tendsto_coe.2 hScaledValTendsto).mul_const r
    rw [NNReal.coe_zero, zero_mul] at this
    refine this.congr fun e => ?_
    show _ = norm2 _
    rw [MetricCone.normOf_smul, hx]
  ·
    refine ((MetricCone.continuous_smul2.tendsto _).comp
        (hScaledValTendsto.prodMk_nhds tendsto_const_nhds)).congr' ?_
    filter_upwards [val h0] with e he
    simp only [Function.comp_apply, he]

variable [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K] {S : SL2GradedModel M} {m : ℕ} (hS : S.toIntegerGrading.boundedStepSet m)
  (C : Finset (OnePoint (ZMod p))) {y : OnePoint K → TriBits M}
      (hy : ∀ v ∈ C, ∀ a, S.BoundedTensorSublattice ((y (embed2 p v)).step a))
  {ω : OnePoint (ZMod p) → ℝ≥0} {w : OnePoint K → ℝ≥0} (hw : ∀ v ∈ C, w (embed2 p v) = ω v)
      (s : OnePoint (ZMod p))
include hS hy hw

theorem dist_scaled_supportFiberLimit_le (e : ℕ) {f g : (ZMod p)[X]} (hWeightRelation2 : IsMaximizingPair (wt p ω e) C f g) :
    dist ((p : ℝ≥0) ^ e • supportFiberLimit p (C.map (embed2 p)) (fun v => w v • S.pointFiltration v ⊞₂ y v) (embed2 p s))
      (((diagonalPairScore (wt p ω e) C f g).toNat : ℝ≥0) • S.pointFiltration (embed2 p (projectivePairEval f g s)) ⊞₂
        (p : ℝ≥0) ^ e • supportFiberLimit p (C.map (embed2 p)) y (embed2 p s)) ≤
      C.card * (2 * norm2 S.toIntegerGrading.filtration + 2 * (1 + √M.mass2)) := by
  have hq : ((p : ℝ≥0) ^ e) ≠ 0 := pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hFiberLimitSmul : ∀ x : OnePoint K → TriBits M, (p : ℝ≥0) ^ e • supportFiberLimit p (C.map (embed2 p)) x (embed2 p s) =
      supportFiberLimit p (C.map (embed2 p)) (fun u => (p : ℝ≥0) ^ e • x u) (embed2 p s) := fun x => by
    rw [← supportFiberLimit_prime_smul p x (embed2 p s) C e, (frobenius_fixes_prime_points (K := K) p e s).1]
  have controlled_approx_of_same_point : ∀ v ∈ C, ∀ᶠ R : ℕ in atTop, dist ((p : ℝ≥0) ^ e • y (embed2 p v))
      (normalizeTrunc R ((p : ℝ≥0) ^ e • y (embed2 p v))) ≤ 1 + √M.mass2 := fun v _ =>
          eventually_dist_normalizeTrunc_le _
  obtain ⟨R, hR⟩ := ((Filter.eventually_all_finset C).2 controlled_approx_of_same_point).exists
  obtain ⟨z', hz'⟩ : ∃ z' : OnePoint K → TriBits M, ∀ v, z' (embed2 p v) =
      ((2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℕ) : ℝ≥0) • S.pointFiltration (embed2 p v) ⊞₂ normalizeTrunc R
          ((p : ℝ≥0) ^ e • y (embed2 p v)) :=
    ⟨Function.extend (embed2 p) _ 0, fun v => (embed2 p).injective.extend_apply _ _ v⟩
  have hHalfWeightEstimate := support_fiber_limit_add p hS C (n := fun v => ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊) hWeightRelation2
    (z := fun u => normalizeTrunc R ((p : ℝ≥0) ^ e • y u)) (z' := z')
        (fun v _ => ⟨R, LocalModels.boundedBy_rounded_truncation R _⟩)
    (fun v hWitness a => step_property_normalizeTrunc_smul (hy v hWitness) hq R a) (fun v _ => hz' v) s
  have hFiberLimitDistBound : dist (supportFiberLimit p (C.map (embed2 p))
      (fun u => (p : ℝ≥0) ^ e • (w u • S.pointFiltration u ⊞₂ y u)) (embed2 p s))
      (supportFiberLimit p (C.map (embed2 p)) z' (embed2 p s)) ≤ C.card * (2 * norm2 S.toIntegerGrading.filtration + (1 + √M.mass2)) := by
    refine (dist_supportFiberLimit_le p _ _ _ _).trans ?_
    rw [Finset.sum_map]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v hWitness => ?_).trans_eq (nsmul_eq_mul _ _)
    show dist ((p : ℝ≥0) ^ e • (w (embed2 p v) • S.pointFiltration (embed2 p v) ⊞₂ y (embed2 p v))) (z' (embed2 p v)) ≤ _
    rw [hz', MetricCone.smul_box, ← mul_smul, hw v hWitness]
    refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ?_ (hR v hWitness))
    have hDoubleFloorError : |(((p : ℝ≥0) ^ e * ω v : ℝ≥0) : ℝ)
        - (((2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊ : ℕ) : ℝ≥0) : ℝ)| ≤ 2 :=
      abs_scaled_weight_sub_wt_le_two p ω e v
    rw [MetricCone.dist_scale, ← norm_orbit_eq_norm_filtration S (embed2 p v)]
    exact mul_le_mul_of_nonneg_right hDoubleFloorError dist_nonneg
  have round : dist (supportFiberLimit p (C.map (embed2 p)) (fun u => normalizeTrunc R ((p : ℝ≥0) ^ e • y u)) (embed2 p s))
      (supportFiberLimit p (C.map (embed2 p)) (fun u => (p : ℝ≥0) ^ e • y u) (embed2 p s)) ≤
          C.card * (1 + √M.mass2) := by
    refine (dist_supportFiberLimit_le p _ _ _ _).trans ?_
    rw [Finset.sum_map]
    refine (Finset.sum_le_card_nsmul _ _ _ fun v hWitness => ?_).trans_eq (nsmul_eq_mul _ _)
    rw [dist_comm]
    exact hR v hWitness
  have mid : dist (supportFiberLimit p (C.map (embed2 p)) z' (embed2 p s))
      (((diagonalPairScore (wt p ω e) C f g).toNat : ℝ≥0) • S.pointFiltration (embed2 p (projectivePairEval f g s)) ⊞₂
        supportFiberLimit p (C.map (embed2 p)) (fun u => (p : ℝ≥0) ^ e • y u) (embed2 p s)) ≤
            C.card * (1 + √M.mass2) := by
    rw [hHalfWeightEstimate]
    exact (dist_box_le_right _ _ _).trans round
  rw [hFiberLimitSmul, hFiberLimitSmul]
  exact (dist_triangle _ _ _).trans ((add_le_add hFiberLimitDistBound mid).trans_eq (by ring))

theorem supportFiberLimit_add_weighted_of_bounded : supportFiberLimit p (C.map (embed2 p)) (fun v => w v • S.pointFiltration v ⊞₂ y v) (embed2 p s) =
    limitDensity C ω • S.pointFiltration (embed2 p (limitSlopeMap C ω s)) ⊞₂ supportFiberLimit p (C.map (embed2 p)) y (embed2 p s) := by
  choose f g hWeightRelation2 _ using fun e => exists_maximizing_nonneg (wt p ω e) (fun v => even_two_mul _) C
  have hq : ∀ e : ℕ, ((p : ℝ≥0) ^ e) ≠ 0 := fun e =>
      pow_ne_zero e (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have star := tendsto_rescaled_score_smul p (fun l => S.pointFiltration (embed2 p l)) (fun l => norm_orbit_eq_norm_filtration S (embed2 p l)) C ω hWeightRelation2 s
  have lim := (MetricCone.continuous_box.tendsto _).comp
    (star.prodMk_nhds (tendsto_const_nhds (x := supportFiberLimit p (C.map (embed2 p)) y (embed2 p s))))
  have small : Tendsto (fun e : ℕ => ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) *
      (C.card * (2 * norm2 S.toIntegerGrading.filtration + 2 * (1 + √M.mass2)))) atTop (𝓝 0) := by
    have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have := (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hp)).mul_const
      ((C.card : ℝ) * (2 * norm2 S.toIntegerGrading.filtration + 2 * (1 + √M.mass2)))
    rw [zero_mul] at this
    exact this.congr fun e => by simp
  refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun e => ?_) small)) lim
  dsimp only [Function.comp_apply]
  rw [dist_comm, ← one_smul ℝ≥0 (supportFiberLimit p (C.map (embed2 p)) (fun v => w v • S.pointFiltration v ⊞₂ y v) (embed2 p s)),
    ← one_smul ℝ≥0 (supportFiberLimit p (C.map (embed2 p)) y (embed2 p s)), ← inv_mul_cancel₀ (hq e), mul_smul,
        mul_smul, mul_smul,
    ← MetricCone.smul_box, MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left (dist_scaled_supportFiberLimit_le p hS C hy hw s e (hWeightRelation2 e)) (NNReal.coe_nonneg _)

end AuxiliaryTheory.PrimeCoordinates.FiniteFieldDist
