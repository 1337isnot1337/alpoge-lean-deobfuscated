/- Reading edition
Defines IsGaussianRealizable, LowerCut, and UpperCut. Under IsGaussianRealizable with
shared basepoints, computes cut dimensions and pair ranks via Gaussian laws, and under
r.IsTagHomogeneous with G j j > 0 identifies ray cuts via LowerCut and UpperCut.
-/

module

public import P.Auxiliary.G.GaussianCoordinateSubmoduleFormulas
import P.Auxiliary.G.GaussianRankAgreementAlongRays
import P.Auxiliary.R.RelativeRankAndGaussianTailEstimates

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open ProbabilityTheory MeasureTheory
variable {C R J : Type}

def IsGaussianRealizable (r : TaggedMatrixRank C R) (pc : J → ℝ → C) (pr : J → ℝ → R) (G : J → J → ℝ) : Prop :=
  ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : TaggedMatrixRank (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q))),
    IsGaussianRank r' ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → J × ℝ≥0 × ℝ) (a : ι → J × ℝ≥0 × ℝ) (m : Matrix κ ι ℚ),
      r.N (fun k => ⟨pr (b k).1 (b k).2.1, (b k).2.2⟩) (fun i => ⟨pc (a i).1 (a i).2.1, (a i).2.2⟩) m =
      r'.N (fun k => ⟨((b k).2.1 : ℝ) • ξ (b k).1, (b k).2.2⟩) (fun i => ⟨((a i).2.1 : ℝ) • ξ (a i).1, (a i).2.2⟩) m

structure LowerCut (r : TaggedMatrixRank C R) (c₀ : C) (pr : ℝ → R) (σ b : ℝ) (u : C) : Prop where
  below : r.ColumnDominatedBy u c₀
  kill : ∀ y ≥ (0 : ℝ), r.one2 ⟨pr y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))
  mass : gaussianTail σ b ≤ r.one2 ⟨pr 0, 0⟩ ⟨u, 0⟩

structure UpperCut (r : TaggedMatrixRank C R) (r₀ : R) (pc : ℝ → C) (σ b : ℝ) (τ : R) : Prop where
  below : r.RowDominatedBy τ r₀
  kill : ∀ y ≥ (0 : ℝ), r.one2 ⟨τ, 0⟩ ⟨pc y, 0⟩ ≤ Real.exp (y * b)
  mass : 1 - gaussianTail σ b ≤ r.one2 ⟨τ, 0⟩ ⟨pc 0, 0⟩

namespace IsGaussianRealizable
variable {r : TaggedMatrixRank C R} {pc : J → ℝ → C} {pr : J → ℝ → R} {G : J → J → ℝ} (h : IsGaussianRealizable r pc pr G)
  {c₀ : C} {r₀ : R} (hc : ∀ j, pc j 0 = c₀) (hr : ∀ j, pr j 0 = r₀) (ρ : RankRealization r)
include h hc hr

private theorem exists_euclidean_gram_realization : ∃ (q : ℕ) (ξ : J → EuclideanSpace ℝ (Fin q)) (r' : TaggedMatrixRank _ _),
    GaussianRankPaths.GaussianRayAgreement r pc pr c₀ r₀ r' ξ ∧ (∀ j j', inner ℝ (ξ j) (ξ j') = G j j') ∧ (∀ j, ‖ξ j‖ ^ 2 = G j j) ∧
      ∀ j, ‖ξ j‖ = √(G j j) := by
  obtain ⟨q, ξ, r', datum, gram, agree⟩ := h
  have sq : ∀ j, ‖ξ j‖ ^ 2 = G j j := fun j => by rw [← gram, real_inner_self_eq_norm_sq]
  exact ⟨q, ξ, r', ⟨datum, hc, hr, fun b a m =>
      agree (fun k => ((b k).c.1, (b k).c.2, (b k).h)) (fun i => ((a i).c.1, (a i).c.2, (a i).h)) m⟩,
    gram, sq, fun j => by rw [← sq, Real.sqrt_sq (norm_nonneg _)]⟩

theorem singletonRank_eq_exp (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.one2 ⟨r₀, d⟩ ⟨pc j y, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', chart2, -, sq, -⟩ := exists_euclidean_gram_realization h hc hr
  rw [← hr j, chart2.singletonRank_eq_exp j j hy le_rfl, zero_smul, sub_zero, norm_smul, mul_pow, sq, Real.norm_eq_abs, sq_abs]

theorem rel_cut_eq (j : J) (c b : ℝ) : ρ.M.rel (ρ.cut2 ⟨r₀, 0⟩ (pc j) c b) (ρ.K ⟨r₀, 0⟩) =
    ENNReal.ofReal (Real.exp c * gaussianTail √(G j j) b) := by
  obtain ⟨q, ξ, r', chart2, -, -, norm⟩ := exists_euclidean_gram_realization h hc hr
  rw [chart2.rel_cut_eq, norm]

theorem rel_cut_inf_eq (j j' : J) {p q s : ℝ} (hp : p ^ 2 = G j j) (hq : p * q = G j j') (hs : q ^ 2 + s ^ 2 = G j' j')
    (a b : ℝ) : ρ.M.rel (ρ.cut2 ⟨r₀, 0⟩ (pc j) 0 a ⊓ ρ.cut2 ⟨r₀, 0⟩ (pc j') 0 b) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (gaussianQuadrant p q s a b) := by
  obtain ⟨_, ξ, r', chart2, gram, sq, -⟩ := exists_euclidean_gram_realization h hc hr
  exact chart2.rel_cut_inf_eq ρ j j' (hp.trans (sq j).symm) (hq.trans (gram j j').symm) (hs.trans (sq j').symm) a b

theorem pairEval_col (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.onesRank (fun _ : Unit => ⟨r₀, 0⟩) (fun o : Bool => if o then ⟨pc j y, β⟩ else ⟨c₀, β'⟩) =
      gaussianExpMax (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', chart2, -, -, norm⟩ := exists_euclidean_gram_realization h hc hr
  rw [chart2.pairEval_col j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem pairEval_row (j : J) {y : ℝ} (hy : 0 ≤ y) (β β' : ℝ) :
    r.onesRank (fun o : Bool => if o then ⟨pr j y, -β⟩ else ⟨r₀, -β'⟩) (fun _ : Unit => ⟨c₀, 0⟩) =
      gaussianExpMax (y * √(G j j)) β β' := by
  obtain ⟨q, ξ, r', chart2, -, -, norm⟩ := exists_euclidean_gram_realization h hc hr
  rw [chart2.pairEval_row j hy, norm_smul, Real.norm_of_nonneg hy, norm]

theorem eval_row_base (j : J) {y : ℝ} (hy : 0 ≤ y) (c d : ℝ) :
    r.one2 ⟨pr j y, d⟩ ⟨c₀, c⟩ = Real.exp (c - d + y ^ 2 * G j j / 2) := by
  obtain ⟨q, ξ, r', chart2, -, sq, -⟩ := exists_euclidean_gram_realization h hc hr
  rw [← hc j, chart2.singletonRank_eq_exp j j le_rfl hy, zero_smul, zero_sub, norm_neg, norm_smul, mul_pow, sq, Real.norm_eq_abs,
    sq_abs]

theorem exists_finite_cut_cover (j : J) {y : ℝ} (hy : 0 < y) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ B : Finset ℝ,
    ρ.M.rel (ρ.U ⟨pc j y, c⟩) ((B.sup fun b => ρ.cut2 ⟨r₀, 0⟩ (pc j) (c + y * b) b) ⊔ ρ.K ⟨r₀, 0⟩) ≤ ε := by
  obtain ⟨q, ξ, r', chart2, -⟩ := exists_euclidean_gram_realization h hc hr
  exact chart2.exists_finite_cut_cover ρ j hy c hε

omit h hc hr in
private theorem base_le_cut (j : J) (c b : ℝ) : ρ.K ⟨r₀, 0⟩ ≤ ρ.cut2 ⟨r₀, 0⟩ (pc j) c b :=
  (ρ.isGLB_ray_cut _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

private theorem U_le_cut (hs : r.IsTagHomogeneous) (j : J) {b : ℝ} {u : C} (below : r.ColumnDominatedBy u c₀)
    (kill : ∀ y ≥ (0 : ℝ), r.one2 ⟨pr j y, 0⟩ ⟨u, 0⟩ ≤ Real.exp (-(y * b))) (c : ℝ) :
    ρ.U ⟨u, c⟩ ≤ ρ.cut2 ⟨r₀, 0⟩ (pc j) c b := by
  obtain ⟨q, ξ, r', chart2, -⟩ := exists_euclidean_gram_realization h hc hr
  refine (ρ.isGLB_ray_cut_of_smaller_slopes hs _ _ _ _).2 ?_
  rintro _ ⟨b'', hSlopeLt, rfl⟩
  obtain ⟨b', hb, hb'⟩ := exists_between hSlopeLt
  have hApproxK : ρ.M.AsymptoticallyLe atTop (fun _ => ρ.U ⟨u, c⟩) fun y : ℝ => ρ.K ⟨pr j y, -(y * b')⟩ := by
    refine GaussianRankPaths.controlled_approx_of_exp_decay ρ (c := c) (sub_pos.2 hb') fun y hy => ?_
    rw [GaussianRankPaths.one_eq_exp_mul_of_eigen hs, (by ring : c - y * (b - b') = c - -(y * b') + -(y * b)), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have plain : ∀ y : ℝ, ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ ⊓ ρ.K ⟨pr j y, -(y * b')⟩ := fun y => by
    simpa [RankRealization.low, univ_fin2] using ρ.U_le_sup_low_of_col_relation below c ![⟨r₀, 0⟩, ⟨pr j y, -(y * b')⟩]
  exact ρ.M.le_of_asymptotic_const (((MeasuredSystem.AsymptoticallyLe.of_le2 (.of_forall plain)).inf_right hApproxK).trans
    ((MeasuredSystem.AsymptoticallyLe.of_le2 (.of_forall fun _ => GaussianRankPaths.sup_inf_inter_le_inf_sup)).trans (chart2.controlled_approx_cut_of_lt ρ j c hb)))

theorem U_sup_eq_cut (hs : r.IsTagHomogeneous) (j : J) (hj : 0 < G j j) {b : ℝ} {u : C}
    (hu : LowerCut r c₀ (pr j) √(G j j) b u) (c : ℝ) :
    ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.cut2 ⟨r₀, 0⟩ (pc j) c b := by
  have le := sup_le (U_le_cut h hc hr ρ hs j hu.below hu.kill c) (base_le_cut ρ j c b)
  have len : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) =
      ENNReal.ofReal (Real.exp c * r.one2 ⟨pr j 0, 0⟩ ⟨u, 0⟩) := by
    rw [ρ.M.rel_sup_left, ρ.rel_U_K_eq_ofReal_singletonRank, GaussianRankPaths.one_eq_exp_mul_of_eigen hs, sub_zero, hr]
  have hRelCutLe := GaussianRankPaths.rel_le_sub_of_chain ρ.M.toMeasuredSystem le_sup_right le (rel_cut_eq h hc hr ρ j c b).le
    (mul_nonneg (Real.exp_pos c).le (GaussianRankPaths.one_nonneg r _ _)) len
  rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 (mul_le_mul_of_nonneg_left hu.mass (Real.exp_pos c).le))] at hRelCutLe
  exact le_antisymm le (ρ.M.strict (le_zero_iff.1 hRelCutLe))

omit h hr in
private theorem cut_le_inf_sup (hs : r.IsTagHomogeneous) (j : J) {b b' : ℝ} (hb : b < b') {τ : R} (below : r.RowDominatedBy τ r₀)
    (kill : ∀ y ≥ (0 : ℝ), r.one2 ⟨τ, 0⟩ ⟨pc j y, 0⟩ ≤ Real.exp (y * b)) (c : ℝ) :
    ρ.cut2 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
  have hCutLeSup : ∀ y ≥ (0 : ℝ), ρ.cut2 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨pc j y, c - y * b'⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    fun y hy => (ρ.isGLB_ray_cut _ _ _ _).1 ⟨y, hy, rfl⟩
  have plain : ρ.cut2 ⟨r₀, 0⟩ (pc j) c b' ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K ⟨r₀, 0⟩ := by
    simpa only [hc, zero_mul, sub_zero] using hCutLeSup 0 le_rfl
  have hApproxTau : ρ.M.AsymptoticallyLe atTop (fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩) fun _ => ρ.K ⟨τ, 0⟩ := by
    refine GaussianRankPaths.controlled_approx_of_exp_decay ρ (c := c) (sub_pos.2 hb) fun y hy => ?_
    rw [GaussianRankPaths.one_eq_exp_mul_of_eigen hs, (by ring : c - y * (b' - b) = c - y * b' - 0 + y * b), Real.exp_add]
    exact mul_le_mul_of_nonneg_left (kill y hy) (Real.exp_pos _).le
  have trace : ∀ y : ℝ, ρ.K ⟨r₀, 0⟩ ⊓ (ρ.U ⟨c₀, c⟩ ⊔ ρ.U ⟨pc j y, c - y * b'⟩) ≤ ρ.K ⟨τ, 0⟩ := fun y => by
    simpa [RankRealization.high, univ_fin2] using ρ.K_inf_high_le_of_row_relation below 0 ![⟨c₀, c⟩, ⟨pc j y, c - y * b'⟩]
  have hCutAtTop : ρ.M.AsymptoticallyLe atTop (fun _ => ρ.cut2 ⟨r₀, 0⟩ (pc j) c b')
      fun y : ℝ => ρ.U ⟨pc j y, c - y * b'⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ :=
    (MeasuredSystem.AsymptoticallyLe.of_le2 ((eventually_ge_atTop 0).mono hCutLeSup)).trans
      (((MeasuredSystem.AsymptoticallyLe.of_le2 (.of_forall fun _ => le_rfl)).inf_right hApproxTau).sup2 (.of_le2 (.of_forall fun _ => le_rfl)))
  exact ρ.M.le_of_asymptotic_const (((MeasuredSystem.AsymptoticallyLe.of_le2 (.of_forall fun _ => plain)).inf_right hCutAtTop).trans
    (.of_le2 (.of_forall fun y => GaussianRankPaths.inf_sup_le_inf_sup_of_inf_le (trace y))))

private theorem approx_cut_right (j : J) (hj : 0 < G j j) {c b : ℝ} {Y : ρ.Sub Unit}
    (above : ∀ b' > b, ρ.cut2 ⟨r₀, 0⟩ (pc j) c b' ≤ Y)
    (len : ρ.M.rel Y (ρ.K ⟨r₀, 0⟩) ≤ ENNReal.ofReal (Real.exp c * gaussianTail √(G j j) b)) :
    ρ.M.AsymptoticallyLe (𝓝[>] b) (fun _ => Y) fun b' => ρ.cut2 ⟨r₀, 0⟩ (pc j) c b' := by
  have lim := ((GaussianRankPaths.tendsto_gaussian_tail_right (Real.sqrt_pos.2 hj) b).const_mul (Real.exp c)).const_sub
    (Real.exp c * gaussianTail √(G j j) b)
  refine .of_eventually_le_tendsto_zero (by simpa using ENNReal.tendsto_ofReal lim) (eventually_mem_nhdsWithin.mono fun b' hb' => ?_)
  exact GaussianRankPaths.rel_le_sub_of_chain ρ.M.toMeasuredSystem (base_le_cut ρ j c b') (above b' hb') len
    (mul_nonneg (Real.exp_pos c).le (GaussianRankPaths.gaussian_tail_nonneg _ _)) (rel_cut_eq h hc hr ρ j c b')

theorem inf_sup_eq_cut (hs : r.IsTagHomogeneous) (j : J) (hj : 0 < G j j) {b : ℝ} {τ : R}
    (hτ : UpperCut r r₀ (pc j) √(G j j) b τ) (c : ℝ) :
    ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ = ρ.cut2 ⟨r₀, 0⟩ (pc j) c b := by
  have above := fun b' (hb : b < b') => cut_le_inf_sup hc ρ hs j hb hτ.below hτ.kill c
  have mono := fun b' (hb : b < b') => ρ.ray_cut_mono_height_antitone_slope ⟨r₀, 0⟩ (pc j) (le_refl c) hb.le
  have len : ρ.M.rel (ρ.U ⟨c₀, c⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩) ≤
      ENNReal.ofReal (Real.exp c * gaussianTail √(G j j) b) := by
    have trace : ρ.K ⟨r₀, 0⟩ ⊓ ρ.U ⟨c₀, c⟩ ≤ ρ.K ⟨τ, 0⟩ := by
      simpa [RankRealization.high] using ρ.K_inf_high_le_of_row_relation hτ.below 0 fun _ : Unit => ⟨c₀, c⟩
    have plain : r.one2 ⟨r₀, 0⟩ ⟨c₀, c⟩ = Real.exp c := by simpa [hc] using singletonRank_eq_exp h hc hr j le_rfl c 0
    have split := GaussianRankPaths.rel_eq_add_rel_inf ρ.M.toMeasuredSystem trace
    rw [ρ.rel_U_K_eq_ofReal_singletonRank, ρ.rel_U_K_eq_ofReal_singletonRank, plain, GaussianRankPaths.one_eq_exp_mul_of_eigen hs, sub_zero, ← hc j] at split
    rw [ρ.M.rel_sup_left, ← hc j, ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top ((add_comm _ _).trans split.symm),
      ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (GaussianRankPaths.one_nonneg r _ _))]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left hτ.mass (Real.exp_pos c).le
    linarith
  exact le_antisymm
    (ρ.M.le_of_asymptotic_const ((approx_cut_right h hc hr ρ j hj above len).trans (.of_le2 (eventually_mem_nhdsWithin.mono mono))))
    (ρ.M.le_of_asymptotic_const ((approx_cut_right h hc hr ρ j hj mono (rel_cut_eq h hc hr ρ j c b).le).trans
      (.of_le2 (eventually_mem_nhdsWithin.mono above))))

end IsGaussianRealizable
end AuxiliaryTheory.PlanarValuation
