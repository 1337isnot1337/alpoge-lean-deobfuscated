/- Reading edition
Proves continuity and step shift estimates for three-point interpolants, identifies
generic fibres with interpolants, and shows rounded truncations converge to the
interpolant of opposite affine gradings.
-/

module

public import P.CoordinateModels.B.BinomialWindowsForGradedOperators
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLatticesPart3
public import P.PrimeCoordinates.P.ProjectiveTripleFiberDistance
import P.PrimeCoordinates.P.ProjectiveChartInterpolation
import P.Auxiliary.C.ClosedBoundedSublattices
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AffineLine
open LocalModels FiniteRankModel MetricCone AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.FiltrationSteps

section Limits
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem le_step_of_tendsto_rel_le {A : M.Sub Unit} {x : ℕ → M.F} {x₀ : M.F} (hx : Tendsto x atTop (𝓝 x₀))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) {a : ℝ}
    (h : ∀ᶠ n in atTop, ValuedLattice.rel A ((x n).step a) ≤ ε n) : A ≤ x₀.step a := by
  rw [x₀.left a]
  refine le_iInf₂ fun c hc => ValuedLattice.le_of_rel_nonpos ?_
  have lim : Tendsto (fun n => ε n + dist (x n) x₀ ^ 2 / (a - c) ^ 2) atTop (𝓝 0) := by
    simpa using hε.add (((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).div_const _)
  refine ge_of_tendsto lim (h.mono fun n hn => ?_)
  have hs := Filtration2.sq_mul_rel_le_dist_sq (x n) x₀ a (sub_pos.2 hc)
  rw [sub_sub_cancel, ← le_div_iff₀' (pow_pos (sub_pos.2 hc) 2)] at hs
  linarith [ValuedLattice.rel_triangle A ((x n).step a) (x₀.step c)]

theorem tendsto_rescaled_normalize_trunc {z : M.F} (hz : ∀ a, z.step a = z.step (⌈a⌉ : ℤ)) :
    Tendsto (fun R : ℕ => dist (normalizeTrunc R z) z) atTop (𝓝 0) := by
  have e (R : ℕ) : normalizeTrunc R z = z.truncate2 R := Filtration2.ext (funext fun a => by
    have k (m : ℤ) : ((⌈a⌉ : ℤ) : ℝ) ≤ m ↔ a ≤ m := by rw [Int.cast_le, Int.ceil_le]
    simp only [normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate, sub_zero, div_one, one_mul, zero_add,
      NNReal.coe_natCast, ← hz a, ← Int.cast_natCast (R := ℝ), ← Int.cast_neg, k])
  simpa only [e, dist_comm] using Filtration2.tendsto_dist_truncate z

theorem tendsto_window_complement_growth_zero (G : IntegerGrading M) :
    Tendsto (fun R : ℕ => FiniteRankModel.growthRate (1 - G.prob (Set.Icc (-R : ℤ) R))) atTop (𝓝 0) := by
  have e (R : ℕ) : G.prob (Set.Icc (-R : ℤ) R) = ∑ i ∈ Finset.Icc (-R : ℤ) R, G.π i :=
    G.ext_mul_proj fun l => by simp only [G.setProj_mul_proj, sum_projection_mul_projection, Finset.mem_Icc, Set.mem_Icc]
  simp only [e]
  exact G.rank_one_sub_sum_proj_tendsto_zero.comp (tendsto_atTop_finset_of_monotone
    (fun R S h => Finset.Icc_subset_Icc (by omega) (by omega)) fun i =>
      ⟨i.natAbs, by simp only [Finset.mem_Icc]; omega⟩)

theorem rel_map_le_growth_of_fixed {u e : M.toSubmoduleModel.endomorphismAlgebra} {P B : M.Sub Unit}
    (h : ∀ v ∈ toSubmodule2 P, e.1 v = v → u.1 v ∈ toSubmodule2 B) :
    ValuedLattice.rel (P.mapEnd u : M.Sub Unit) B ≤ FiniteRankModel.growthRate (1 - e) := by
  have h₁ := rel_map_le_dim_sub_add u (inf_le_left (b := SubmoduleModel.Sub.comapEnd (1 - e) ⊥)) (P' := B) (B := ⊥) <| by
    rintro _ ⟨x, ⟨hxP, hx⟩, rfl⟩
    have h0 := congrFun ((Submodule.mem_bot K).1 hx) ()
    simp [sub_eq_zero] at h0
    exact le_sup_left (a := B) (mem_iff_apply_mem_to_submodule.2 (h _ (mem_iff_apply_mem_to_submodule.1 hxP) h0.symm))
  have h₃ : size2 (P.mapEnd (1 - e) : M.Sub Unit) ≤ FiniteRankModel.growthRate (1 - e) :=
    dim_mono (SubmoduleModel.Sub.map_end_mono _ le_top)
  linarith [dim_eq_endo_add_ker (1 - e) P, dim_bot (M := M) (ι := Unit)]
end Limits

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)}

@[simp] theorem projectiveTriple_zero (a b c : M.F) : threePointFun a b c ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = a := by
  simp [threePointFun]
@[simp] theorem projectiveTriple_one (a b c : M.F) : threePointFun a b c ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = b := by
  simp [threePointFun]
@[simp] theorem projectiveTriple_infty (a b c : M.F) : threePointFun a b c OnePoint.infty = c := by
  simp [threePointFun]

theorem mem_threePoints_iff {v : OnePoint (PrimeFieldClosure p)} :
    v ∈ threePoints p ↔ v = (0 : PrimeFieldClosure p) ∨ v = (1 : PrimeFieldClosure p) ∨ v = OnePoint.infty := by
  simp [threePoints]

theorem sum_threePoints (f : OnePoint (PrimeFieldClosure p) → ℝ) :
    ∑ v ∈ threePoints p, f v = f (0 : PrimeFieldClosure p) + f (1 : PrimeFieldClosure p) + f OnePoint.infty := by
  simp [threePoints, add_assoc]

theorem threePointLimit_eq_genericFiber (T : ThreePointData M) (t : PrimeFieldClosure p) :
    supportFiberLimit p (threePoints p) (threePointFun T.x₀ T.x₁ T.x') t = T.exists_geometric_base_change.supportFiltration.eval2 (t, 1) := by
  refine supportFiberLimit_eq_filtration p _ _ _ T.exists_geometric_base_change ![(0 : PrimeFieldClosure p), OnePoint.infty, (1 : PrimeFieldClosure p)] (fun v => ?_)
    (fun v => ?_) fun v => ?_
  · simp [mem_threePoints_iff, Fin.exists_fin_succ, eq_comm, or_assoc, or_comm, or_left_comm]
  · fin_cases v <;> simp [Data2.ratio_scalar_descends, ThreePointData.exists_geometric_base_change, ThreePointData.threeBranchMatrices, point2]
  · fin_cases v <;> simp [ThreePointData.exists_geometric_base_change]

theorem dist_threePointLimit_le (a b c a' b' c' : M.F) (s : OnePoint (PrimeFieldClosure p)) :
    dist (supportFiberLimit p (threePoints p) (threePointFun a b c) s) (supportFiberLimit p (threePoints p) (threePointFun a' b' c') s) ≤
      dist a a' + dist b b' + dist c c' := by
  exact (dist_supportFiberLimit_le p _ _ _ s).trans_eq (by simp [sum_threePoints])

theorem threePointLimit_step_le_shift {a b c a' b' c' : M.F} {α β γ : ℝ} (ha : ∀ r, a.step r ≤ a'.step (r - α))
    (hb : ∀ r, b.step r ≤ b'.step (r - β)) (hc : ∀ r, c.step r ≤ c'.step (r - γ))
    (s : OnePoint (PrimeFieldClosure p)) (r : ℝ) :
    (supportFiberLimit p (threePoints p) (threePointFun a b c) s).step r ≤
      (supportFiberLimit p (threePoints p) (threePointFun a' b' c') s).step (r - (α + β + γ)) := by
  classical
  let w : OnePoint (PrimeFieldClosure p) → ℝ := fun v =>
    if v = (0 : PrimeFieldClosure p) then α else if v = (1 : PrimeFieldClosure p) then β else γ
  rw [show α + β + γ = ∑ v ∈ threePoints p, w v by simp [sum_threePoints, w], ← Filtration2.step_translate,
    ← supportFiberLimit_translate]
  refine supportFiberLimit_step_mono _ _ _ _ _ (fun v hWitness a => ?_) r
  rcases mem_threePoints_iff.1 hWitness with rfl | rfl | rfl <;> simp [w, ha, hb, hc]

theorem threePointLimit_prime_pow_smul (a b c : M.F) (e : ℕ) (t : PrimeFieldClosure p) :
    supportFiberLimit p (threePoints p) (threePointFun ((p : ℝ≥0) ^ e • a) ((p : ℝ≥0) ^ e • b) ((p : ℝ≥0) ^ e • c)) t =
      (p : ℝ≥0) ^ e • supportFiberLimit p (threePoints p) (threePointFun a b c) (t ^ p ^ e : PrimeFieldClosure p) := by
  classical
  refine (supportFiberLimit_congr _ _ _ (fun v => (p : ℝ≥0) ^ e • threePointFun a b c v) _ fun v _ => ?_).trans ?_
  · unfold threePointFun; split_ifs <;> rfl
  rw [show threePoints p = Finset.map (embed2 p) {↑(0 : ZMod p), ↑(1 : ZMod p), OnePoint.infty} by
    ext v; simp [mem_threePoints_iff, embed2], ← FibreLimits.iterate_up_coe_eq_pow p e t, ← supportFiberLimit_prime_smul]
  exact congrArg (supportFiberLimit p _ _) (FrobeniusData.down_up2 _ e _).symm

variable (G : IntegerGrading M) {b : M.F} (int : ∀ a, b.step a = b.step (⌈a⌉ : ℤ))
include int

theorem tendsto_shiftedStep_genericFiber (t : PrimeFieldClosure p) :
    Tendsto (fun R => (component2 G b R).exists_geometric_base_change.supportFiltration.eval2 (t, 1)) atTop
      (𝓝 (supportFiberLimit p (threePoints p) (threePointFun (affineLineGrading G) b (oppositeAffineGrading G)) t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun R => ?_) (by
    simpa using ((tendsto_rescaled_normalize_trunc (z := affineLineGrading G) fun a => by simp [affineLineGrading_step]).add
      (tendsto_rescaled_normalize_trunc int)).add
      (tendsto_rescaled_normalize_trunc (z := oppositeAffineGrading G) fun a => by simp [oppositeAffineGrading_step]))
  rw [← threePointLimit_eq_genericFiber]
  exact dist_threePointLimit_le ..

theorem threePointLimit_eq_unitAction
    (low : ∀ n, HasShiftBound (fun l : ℤ => b.step l) n (G.subst_computed_inputs (binomialSequence (PrimeFieldClosure p) (-1) (-1) n))) {t : PrimeFieldClosure p}
    (h₀ : t ≠ 0) (h₁ : t ≠ 1) {u : M.toSubmoduleModel.endomorphismAlgebraˣ} (hu : u.1 = G.subst_computed_inputs fun H => t⁻¹ ^ H) :
    supportFiberLimit p (threePoints p) (threePointFun (affineLineGrading G) b (oppositeAffineGrading G)) t = unitAction u b := by
  refine (Filtration2.eq_of_step_le_of_firstMoment_ge (fun a => ?_) ?_).symm
  · rw [unitAction_step, int a]
    refine (le_step_of_tendsto_rel_le (tendsto_shiftedStep_genericFiber G int t) (tendsto_window_complement_growth_zero G) ?_).trans
      ((supportFiberLimit ..).anti (Int.le_ceil a))
    filter_upwards [eventually_ge_atTop ⌈a⌉.toNat] with R hR
    refine rel_map_le_growth_of_fixed fun v hWitness hpr => ?_
    rw [hu]
    exact diagonal_mem_genericFiber_step G low hpr ((Int.self_le_toNat _).trans (by exact_mod_cast hR)) hWitness h₀ h₁
  · simp only [firstMoment_supportFiberLimit, sum_threePoints, projectiveTriple_zero, projectiveTriple_one, projectiveTriple_infty]
    unfold unitAction FiniteRankModel.mapFiltration
    rw [Filtration2.degree_map2]
    linarith [affine_firstMoments_add_eq_zero G]

end AuxiliaryTheory.CoordinateModels.AffineLine
