/- Reading edition
Defines growth rate and degree for saturated graded families, shows dimension increments
converge to the growth rate, generic fibers attain it, and finite degree survives meets,
joins and pushforwards.
-/

module
public import P.Auxiliary.S.SaturatedGradedFamilies
import P.Auxiliary.D.DimensionBoundsViaLinearProducts

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

namespace SaturatedFamily
variable (𝔟 otherFamily4 : SaturatedFamily M)
private theorem dim_mono6 {ι : Type} [Fintype ι] {A B : M.Sub ι} (h : A ≤ B) : FiniteRankModel.size2 A ≤ FiniteRankModel.size2 B :=
  FiniteRankModel.dim_strictMono.monotone h
private theorem eval_image_le_eval (p : K × K) (e : ℕ) : (𝔟.b e).map (evalRow p e) ≤ 𝔟.eval2 p :=
  le_iSup (fun e => (𝔟.b e).map (evalRow p e)) e
theorem dim_eval_image_succ_eq_sub {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteRankModel.size2 (M := M) ((𝔟.b (e + 1)).map (evalRow p (e + 1))) = FiniteRankModel.size2 (𝔟.b (e + 1)) - FiniteRankModel.size2 (𝔟.b e) := by
  have h := LinearProducts.dim_eq_eval_add_comap_shift (M := M) hp (𝔟.b (e + 1))
  rw [𝔟.sat _ _ e (LinearProducts.perp_pair_ne_zero hp)] at h
  linarith
theorem monotone_eval_image {p : K × K} (hp : p ≠ 0) : Monotone fun e => (𝔟.b e).map (evalRow p e) :=
  LinearProducts.monotone_eval_image 𝔟.sat.mul hp
private theorem pair_one_zero_ne_zero : ((1 : K), (0 : K)) ≠ 0 := by simp

private theorem monotone_dim_diff : Monotone fun e => FiniteRankModel.size2 (𝔟.b (e + 1)) - FiniteRankModel.size2 (𝔟.b e) := fun i j hij => by
  simp only [← 𝔟.dim_eval_image_succ_eq_sub pair_one_zero_ne_zero]
  exact dim_mono6 (𝔟.monotone_eval_image pair_one_zero_ne_zero (by omega : i + 1 ≤ j + 1))
private theorem bddAbove_dim_increments : BddAbove (Set.range fun e => FiniteRankModel.size2 (𝔟.b (e + 1)) - FiniteRankModel.size2 (𝔟.b e)) :=
  ⟨FiniteRankModel.size2 (⊤ : M.Sub Unit),
      by rintro _ ⟨e, rfl⟩; exact (𝔟.dim_eval_image_succ_eq_sub pair_one_zero_ne_zero e).ge.trans (dim_mono6 le_top)⟩
theorem tendsto_dim_diff_growthRate : Tendsto (fun e => FiniteRankModel.size2 (𝔟.b (e + 1)) - FiniteRankModel.size2 (𝔟.b e)) atTop (𝓝 𝔟.growthRate) :=
  tendsto_atTop_ciSup 𝔟.monotone_dim_diff 𝔟.bddAbove_dim_increments
private theorem dim_increment_le_growthRate (e : ℕ) : FiniteRankModel.size2 (𝔟.b (e + 1)) - FiniteRankModel.size2 (𝔟.b e) ≤ 𝔟.growthRate := le_ciSup 𝔟.bddAbove_dim_increments e
theorem dim_eval_eq_growthRate {p : K × K} (hp : p ≠ 0) : FiniteRankModel.size2 (𝔟.eval2 p) = 𝔟.growthRate :=
  tendsto_nhds_unique (((CompleteValuedLattice.tendsto_val_iSup (𝔟.monotone_eval_image hp)).comp
      (tendsto_add_atTop_nat 1)).congr
    fun e => 𝔟.dim_eval_image_succ_eq_sub hp e) 𝔟.tendsto_dim_diff_growthRate
private theorem genericFiber_smul_le (p : K × K) (c : K) : 𝔟.eval2 (c • p) ≤ 𝔟.eval2 p := iSup_mono fun e => by
  rw [LinearProducts.evalRow_smul]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  rw [arithmeticAction_smul_apply]
  exact Submodule.smul_mem _ _ (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, rfl⟩)
theorem eval_smul_of_ne_zero (p : K × K) {c : K} (hc : c ≠ 0) : 𝔟.eval2 (c • p) = 𝔟.eval2 p :=
  le_antisymm (𝔟.genericFiber_smul_le p c)
      (by simpa [smul_smul, inv_mul_cancel₀ hc] using 𝔟.genericFiber_smul_le (c • p) c⁻¹)
theorem eval_mono {𝔟 otherFamily4 : SaturatedFamily M} (h : 𝔟 ≤ otherFamily4) (p : K × K) : 𝔟.eval2 p ≤ otherFamily4.eval2 p :=
  iSup_mono fun e => SubmoduleModel.Sub.map_mono2 _ (le_iff_pointwise.1 h e)
theorem monotone_growth_deficit : Monotone fun e : ℕ => e * 𝔟.growthRate - FiniteRankModel.size2 (𝔟.b e) :=
  monotone_nat_of_le_succ fun e => by have := 𝔟.dim_increment_le_growthRate e; push_cast; linarith
private theorem dim_le_mul_growthRate (e : ℕ) : FiniteRankModel.size2 (𝔟.b e) ≤ e * 𝔟.growthRate := by
  have h := 𝔟.monotone_growth_deficit (Nat.zero_le e)
  have h0 := LinearProducts.dim_fin_zero (𝔟.b 0)
  simp only [Nat.cast_zero, zero_mul, zero_sub] at h
  linarith
theorem degree_nonneg : 0 ≤ 𝔟.degree4 := Real.iSup_nonneg fun e => by linarith [𝔟.dim_le_mul_growthRate e]
theorem HasFiniteDegree.tendsto_pairing {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) :
    Tendsto (fun e : ℕ => e * 𝔟.growthRate - FiniteRankModel.size2 (𝔟.b e)) atTop (𝓝 𝔟.degree4) := tendsto_atTop_ciSup 𝔟.monotone_growth_deficit h
private theorem HasFiniteDegree.growth_deficit_le_degree {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (e : ℕ) : e * 𝔟.growthRate - FiniteRankModel.size2 (𝔟.b e) ≤ 𝔟.degree4 :=
  le_ciSup h e
private theorem finiteDegree_and_le_of_deficit_le {𝔟 : SaturatedFamily M} {C : ℝ} (h : ∀ e : ℕ, e * 𝔟.growthRate - FiniteRankModel.size2 (𝔟.b e) ≤ C) :
    𝔟.HasFiniteDegree ∧ 𝔟.degree4 ≤ C := ⟨⟨C, by rintro _ ⟨e, rfl⟩; exact h e⟩, ciSup_le h⟩
theorem eval_const2 (S : M.Sub Unit) (p : K × K) : (const S).eval2 p = S := by
  refine le_antisymm (iSup_le fun e y hy => ?_) (le_iSup_of_le 1 fun y hy => ?_)
  · obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
    rw [show act2 M.W (evalRow p e) x = ∑ i, evalRow p e () i • fun _ : Unit => x i from
      funext fun k => by simp [arithmeticAction_apply, Finset.sum_apply, evalRow]]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((mem_sigmaTensor_iff _ x).1 hx i)
  · refine SubmoduleModel.Sub.mem_map2.2 ⟨fun _ => y (), (mem_sigmaTensor_iff _ _).2 fun _ => hy, funext fun k => ?_⟩
    simp [arithmeticAction_apply, evalRow]
private theorem dim_const_family_eq_mul (S : M.Sub Unit) (e : ℕ) : FiniteRankModel.size2 ((const S).b e) = e * FiniteRankModel.size2 S := by
  simp [const, rank_sigmaTensor]
theorem growthRate_const (S : M.Sub Unit) : (const S).growthRate = FiniteRankModel.size2 S := by
  simp only [growthRate, dim_const_family_eq_mul]
  push_cast
  ring_nf
  exact ciSup_const
theorem const_finiteDegree_and_degree_zero (S : M.Sub Unit) : (const S).HasFiniteDegree ∧ (const S).degree4 = 0 := by
  have h : ∀ e : ℕ, e * (const S).growthRate - FiniteRankModel.size2 ((const S).b e) = 0 := fun e =>
      by rw [growthRate_const, dim_const_family_eq_mul]; ring
  refine ⟨⟨0, by rintro _ ⟨e, rfl⟩; exact (h e).le⟩, ?_⟩
  simp only [degree4, h, ciSup_const]
theorem const_top_apply (e : ℕ) : (const (⊤ : M.Sub Unit)).b e = ⊤ := sigmaTensor_top
theorem const_bot_apply (e : ℕ) : (const (⊥ : M.Sub Unit)).b e = ⊥ := sigmaTensor_bot
private theorem nonpos_of_nat_mul_le_bound {x C : ℝ} (h : ∀ k : ℕ, k * x ≤ C) : x ≤ 0 := by
  by_contra hx
  obtain ⟨k, hk⟩ := exists_nat_gt (C / x)
  have := h k
  rw [div_lt_iff₀ (not_le.1 hx)] at hk
  linarith

private theorem growthRate_eq_of_linear_bounds {𝔟 : SaturatedFamily M} {ρ C : ℝ} (low : ∀ e : ℕ, e * ρ - C ≤ FiniteRankModel.size2 (𝔟.b e))
    (high : ∀ e : ℕ, FiniteRankModel.size2 (𝔟.b e) ≤ e * ρ) : 𝔟.growthRate = ρ := by
  refine le_antisymm (ciSup_le fun n => ?_) ?_
  · have sum : ∀ k : ℕ, k * (FiniteRankModel.size2 (𝔟.b (n + 1)) - FiniteRankModel.size2 (𝔟.b n)) ≤ FiniteRankModel.size2 (𝔟.b (n + k)) -
        FiniteRankModel.size2 (𝔟.b n) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have := 𝔟.monotone_dim_diff (Nat.le_add_right n k)
        rw [← add_assoc]
        push_cast
        simp only at this
        linarith
    refine sub_nonpos.1 (nonpos_of_nat_mul_le_bound (C := C) fun k => ?_)
    have := sum k
    have := low n
    have := high (n + k)
    push_cast at *
    linarith
  · refine sub_nonpos.1 (nonpos_of_nat_mul_le_bound (C := C) fun k => ?_)
    have := low k
    have := 𝔟.dim_le_mul_growthRate k
    linarith

section
variable [Infinite K] {𝔟 otherFamily4}
set_option linter.unusedSectionVars false
theorem scaled_inter_rank_le_val_inf (𝔟 otherFamily4 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) :
    (𝔟.inf2 otherFamily4).growthRate ≤ FiniteRankModel.size2 (M := M) (𝔟.eval2 p ⊓ otherFamily4.eval2 p) := by
  rw [← dim_eval_eq_growthRate _ hp]
  exact dim_mono6 (le_inf (eval_mono (le_iff_pointwise.2 fun _ => inf_le_left) p)
      (eval_mono (le_iff_pointwise.2 fun _ => inf_le_right) p))
private theorem dim_sup_eq_add_sub_dim_inf (𝔟 otherFamily4 : SaturatedFamily M) (e : ℕ) : FiniteRankModel.size2 (M := M) (𝔟.b e ⊔ otherFamily4.b e) =
    FiniteRankModel.size2 (𝔟.b e) + FiniteRankModel.size2 (otherFamily4.b e) - FiniteRankModel.size2 ((𝔟.inf2 otherFamily4).b e) := by
  have := FiniteRankModel.dim_sup_add_dim_inf (𝔟.b e) (otherFamily4.b e)
  change _ = _ - FiniteRankModel.size2 (𝔟.b e ⊓ otherFamily4.b e)
  linarith

private theorem dim_eval_sup_le_sub_dim_inter (𝔟 otherFamily4 : SaturatedFamily M) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    FiniteRankModel.size2 (M := M) ((𝔟.b e ⊔ otherFamily4.b e).map (evalRow p e)) ≤ 𝔟.growthRate + otherFamily4.growthRate - FiniteRankModel.size2 (M := M) (𝔟.eval2 p ⊓ otherFamily4.eval2 p) := by
  have := FiniteRankModel.dim_sup_add_dim_inf (𝔟.eval2 p) (otherFamily4.eval2 p)
  have := dim_mono6 (M := M) (sup_le_sup (𝔟.eval_image_le_eval p e) (otherFamily4.eval_image_le_eval p e))
  rw [SubmoduleModel.Sub.map_sup2]
  rw [dim_eval_eq_growthRate _ hp, dim_eval_eq_growthRate _ hp] at *
  linarith
private theorem dim_eval_sup_le_sub_growthRate_inf (𝔟 otherFamily4 : SaturatedFamily M) (s : OnePoint K) (e : ℕ) :
    FiniteRankModel.size2 (M := M) ((𝔟.b e ⊔ otherFamily4.b e).map (evalRow (point2 s) e)) ≤ 𝔟.growthRate + otherFamily4.growthRate - (𝔟.inf2 otherFamily4).growthRate :=
  (dim_eval_sup_le_sub_dim_inter 𝔟 otherFamily4 (pointToModel_ne_zero s) e).trans (by linarith [scaled_inter_rank_le_val_inf 𝔟 otherFamily4 (pointToModel_ne_zero s)])
theorem HasFiniteDegree.inf2 (h : 𝔟.HasFiniteDegree) (h' : otherFamily4.HasFiniteDegree) : (𝔟.inf2 otherFamily4).HasFiniteDegree := by
  refine ⟨𝔟.degree4 + otherFamily4.degree4, ?_⟩
  rintro _ ⟨e, rfl⟩
  have := LinearProducts.dim_le_of_eventually_eval_le (Eventually.of_forall fun s => dim_eval_sup_le_sub_growthRate_inf 𝔟
      otherFamily4 s e)
  have := dim_sup_eq_add_sub_dim_inf 𝔟 otherFamily4 e
  have := h.growth_deficit_le_degree e
  have := h'.growth_deficit_le_degree e
  dsimp only
  linarith

theorem gen_finiteDegree_of_linear_bounds {a : StructuralData M} (h : a.IsShiftStable) (ρ C : ℝ) (homogeneousEvaluation : ∀ s e, FiniteRankModel.size2 (M := M) ((a e).map (evalRow (point2 s) e)) ≤ ρ)
    (hlg : ∀ e : ℕ, e * ρ - C ≤ FiniteRankModel.size2 (a e)) :
    (gen a h).HasFiniteDegree ∧ (gen a h).growthRate = ρ ∧ (gen a h).degree4 ≤ C ∧ (∀ e, a e ≤ (gen a h).b e) ∧
      Tendsto (fun s => FiniteRankModel.size2 (M := M) (⨆ e, (a e).map (evalRow (point2 s) e))) cofinite (𝓝 ρ) := by
  have hle : ∀ e, a e ≤ (gen a h).b e := LinearProducts.le_saturation a
  have low : ∀ e : ℕ, e * ρ - C ≤ FiniteRankModel.size2 ((gen a h).b e) := fun e => (hlg e).trans (dim_mono6 (hle e))
  have hrk := growthRate_eq_of_linear_bounds low (LinearProducts.dim_saturation_le_mul h homogeneousEvaluation)
  obtain ⟨hf, hd⟩ := finiteDegree_and_le_of_deficit_le (𝔟 := gen a h) (C := C) fun e => by rw [hrk]; linarith [low e]
  exact ⟨hf, hrk, hd, hle, LinearProducts.tendsto_dim_genericFiber_of_growth h homogeneousEvaluation hlg⟩

private theorem join_finiteDegree_and_growthRate (h : 𝔟.HasFiniteDegree) (h' : otherFamily4.HasFiniteDegree) :
    (𝔟.join2 otherFamily4).HasFiniteDegree ∧ (𝔟.join2 otherFamily4).growthRate = 𝔟.growthRate + otherFamily4.growthRate - (𝔟.inf2 otherFamily4).growthRate := by
  obtain ⟨hf, hr, -⟩ := gen_finiteDegree_of_linear_bounds (𝔟.sat.mul.sup2 otherFamily4.sat.mul) _ (𝔟.degree4 + otherFamily4.degree4)
      (dim_eval_sup_le_sub_growthRate_inf 𝔟 otherFamily4) fun e => by
    have := dim_sup_eq_add_sub_dim_inf 𝔟 otherFamily4 e
    have := h.growth_deficit_le_degree e
    have := h'.growth_deficit_le_degree e
    have := (𝔟.inf2 otherFamily4).dim_le_mul_growthRate e
    linarith
  exact ⟨hf, hr⟩
theorem HasFiniteDegree.join2 (h : 𝔟.HasFiniteDegree) (h' : otherFamily4.HasFiniteDegree) : (𝔟.join2 otherFamily4).HasFiniteDegree := (join_finiteDegree_and_growthRate h h').1
theorem growthRate_join_add_inf (h : 𝔟.HasFiniteDegree) (h' : otherFamily4.HasFiniteDegree) : (𝔟.join2 otherFamily4).growthRate + (𝔟.inf2 otherFamily4).growthRate = 𝔟.growthRate + otherFamily4.growthRate := by
  linarith [(join_finiteDegree_and_growthRate h h').2]
theorem le_join_left2 : 𝔟 ≤ 𝔟.join2 otherFamily4 :=
  le_iff_pointwise.2 fun e => le_sup_left.trans (LinearProducts.le_saturation (fun e => 𝔟.b e ⊔ otherFamily4.b e) e)
theorem le_join_right : otherFamily4 ≤ 𝔟.join2 otherFamily4 :=
  le_iff_pointwise.2 fun e => le_sup_right.trans (LinearProducts.le_saturation (fun e => 𝔟.b e ⊔ otherFamily4.b e) e)

theorem drop (h : 𝔟.HasFiniteDegree) (h' : otherFamily4.HasFiniteDegree) (T : Finset (OnePoint K)) :
    (𝔟.join2 otherFamily4).degree4 + (𝔟.inf2 otherFamily4).degree4 + ∑ s ∈ T, (FiniteRankModel.size2 (M := M) (𝔟.eval2 (point2 s) ⊓ otherFamily4.eval2 (point2 s)) - (𝔟.inf2 otherFamily4).growthRate)
      ≤ 𝔟.degree4 + otherFamily4.degree4 := by
  obtain ⟨q, hq, hL⟩ := LinearProducts.exists_poly_dim_le_sum_eval_add (M := M) T
  have hLimitPair := join_finiteDegree_and_growthRate h h'
  refine le_of_tendsto' ((hLimitPair.1.tendsto_pairing.add ((h.inf2 h').tendsto_pairing.comp
      (tendsto_add_atTop_nat T.card))).add_const _)
    fun e => ?_
  have h1 := hL e _ rfl (𝔟.b (e + T.card) ⊔ otherFamily4.b (e + T.card))
  have h2 : FiniteRankModel.size2 ((𝔟.b (e + T.card) ⊔ otherFamily4.b (e + T.card)).comap2 (multMatrix q e (e + T.card))) ≤
      FiniteRankModel.size2 ((𝔟.join2 otherFamily4).b e) :=
    dim_mono6 (LinearProducts.comap_linear_product_le_saturation (a := fun e => 𝔟.b e ⊔ otherFamily4.b e) (e := e)
            (e' := e + T.card) hq rfl)
  have h3 := Finset.sum_le_sum fun s (_ : s ∈ T) => dim_eval_sup_le_sub_dim_inter 𝔟 otherFamily4 (pointToModel_ne_zero s) (e + T.card)
  have := dim_sup_eq_add_sub_dim_inf 𝔟 otherFamily4 (e + T.card)
  have := h.growth_deficit_le_degree (e + T.card)
  have := h'.growth_deficit_le_degree (e + T.card)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Function.comp_apply] at h3 ⊢
  rw [hLimitPair.2]
  push_cast at *
  linarith
theorem tendsto_val_inf_apply (h : 𝔟.HasFiniteDegree) (h' : otherFamily4.HasFiniteDegree) :
    Tendsto (fun s : OnePoint K => FiniteRankModel.size2 (M := M) (𝔟.eval2 (point2 s) ⊓ otherFamily4.eval2 (point2 s))) cofinite (𝓝 (𝔟.inf2 otherFamily4).growthRate) := by
  have := LinearProducts.tendsto_zero_of_finset_sum_le (c := 𝔟.degree4 + otherFamily4.degree4)
      (fun s => sub_nonneg.2 (scaled_inter_rank_le_val_inf 𝔟 otherFamily4 (pointToModel_ne_zero s)))
    fun T => by linarith [drop h h' T, (𝔟.join2 otherFamily4).degree_nonneg, (𝔟.inf2 otherFamily4).degree_nonneg]
  simpa using this.add_const (𝔟.inf2 otherFamily4).growthRate
end

theorem pushforward_degree_and_eval_limit [Infinite K] {N : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M N) (h : 𝔟.HasFiniteDegree) :
    (𝔟.pushforward2 d).HasFiniteDegree ∧ (𝔟.pushforward2 d).growthRate = 𝔟.growthRate ∧ (𝔟.pushforward2 d).degree4 ≤ 𝔟.degree4 ∧
      Tendsto (fun s => ValuedLattice.dist2 ((𝔟.pushforward2 d).eval2 (point2 s)) (d.inducedMap Unit (𝔟.eval2 (point2 s)))) cofinite (𝓝 0) := by
  have split_le_of_proj_mem : ∀ s e, ((d.inducedMap (Fin e) (𝔟.b e)).map (evalRow (point2 s) e)) ≤ d.inducedMap Unit (𝔟.eval2 (point2 s)) :=
    fun s e => (d.map_le _ _).trans ((d.inducedMap Unit).mono (𝔟.eval_image_le_eval _ e))
  obtain ⟨hf, hr, hd, hle, ht⟩ := gen_finiteDegree_of_linear_bounds (𝔟.sat.mul.pushforward2 d) 𝔟.growthRate 𝔟.degree4
    (fun s e => (dim_mono6 (split_le_of_proj_mem s e)).trans_eq (by rw [d.rank_split_eq, dim_eval_eq_growthRate _ (pointToModel_ne_zero s)]))
    fun e => by have := h.growth_deficit_le_degree e; have := d.rank_split_eq (Fin e) (𝔟.b e); linarith
  refine ⟨hf, hr, hd, squeeze_zero (fun s => ValuedLattice.valDist_nonneg _ _) (fun s => ?_)
    (by simpa using (ht.const_sub 𝔟.growthRate).const_mul 2)⟩
  have := FiniteRankModel.dim_sup_add_dim_inf ((𝔟.pushforward2 d).eval2 (point2 s)) (d.inducedMap Unit (𝔟.eval2 (point2 s)))
  have : FiniteRankModel.size2 (⨆ e, (d.inducedMap (Fin e) (𝔟.b e)).map (evalRow (point2 s) e)) ≤
      FiniteRankModel.size2 ((𝔟.pushforward2 d).eval2 (point2 s) ⊓ d.inducedMap Unit (𝔟.eval2 (point2 s))) :=
    dim_mono6 (le_inf (iSup_mono fun e => SubmoduleModel.Sub.map_mono2 _ (hle e)) (iSup_le (split_le_of_proj_mem s)))
  have hr' : (𝔟.pushforward2 d).growthRate = 𝔟.growthRate := hr
  have := (𝔟.pushforward2 d).dim_eval_eq_growthRate (pointToModel_ne_zero s)
  have := d.rank_split_eq Unit (𝔟.eval2 (point2 s))
  simp only [ValuedLattice.dist2, FiniteRankModel.val_eq_dim]
  rw [𝔟.dim_eval_eq_growthRate (pointToModel_ne_zero s)] at *
  linarith
end SaturatedFamily
end LocalModels
end AuxiliaryTheory
