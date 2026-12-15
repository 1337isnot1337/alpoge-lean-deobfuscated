/- Reading edition
Uses convergence of rounded opposite pairs and Gram estimates to construct equivariant
dimension-preserving maps satisfying asymptotic compatibility for invariant filtrations.
-/

module

public import P.PrimeCoordinates.R.RoundedOppositePairApproximationPart2
public import P.PrimeCoordinates.D.DimensionUltraproductLimits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Truncation2
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {G : Type} [Group G]

private theorem gram_sub_tendsto_zero_of_bounded {M : FiniteRankModel.{0} K} {y u : ℕ → M.F} {v : M.F} {B : ℝ}
    (hy : ∀ n, norm2 (y n) ≤ B) (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => pairing2 (y n) (u n) - pairing2 (y n) v) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_)
    (by simpa using (tendsto_iff_dist_tendsto_zero.1 hu).const_mul B)
  have h₁ := inner_four_point_le (y n) 0 (u n) v
  have h₂ := inner_four_point_le (y n) 0 v (u n)
  have hm := mul_le_mul_of_nonneg_right (show dist (y n) 0 ≤ B from hy n)
    (dist_nonneg (x := u n) (y := v))
  simp only [gram_zero_left4, dist_comm v] at h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

section GridBounded
variable {M : FiniteRankModel.{0} K} {b b' : M.F} {c : ℕ → LocalModels.CellDecomposition M}
  (hc : ∀ n, RoundedOppositePair b b' (n + 1) (c n))
include hc
theorem tendsto_rescaled_dist_zero :
    Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have hSuccCastTendsto := tendsto_natCast_atTop_atTop (R := ℝ≥0).comp (tendsto_add_atTop_nat 1)
  have lim := (tendsto_const_nhds (x := √M.mass2)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_add_atTop_nat 1)) |>.add
    ((tendsto_const_nhds (x := b)).dist ((Filtration2.tendsto_truncate b).comp hSuccCastTendsto))
  rw [dist_self, add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).dist_le2 n.succ_ne_zero) lim
theorem tendsto_gram_opposite_pair (h : Filtration2.IsOpposite b b') (x : M.F) :
    Tendsto (fun n => pairing2 ((c n).pushforward2.toFiltration3 x) b) atTop (𝓝 (pairing2 x b)) ∧
      Tendsto (fun n => pairing2 ((c n).pushforward2.toFiltration3 x) b') atTop (𝓝 (-pairing2 x b)) := by
  have hw := tendsto_iff_dist_tendsto_zero.2 (tendsto_rescaled_dist_zero hc)
  have hw' : Tendsto (fun n => ((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z') atTop (𝓝 b') :=
    tendsto_iff_dist_tendsto_zero.2 ((tendsto_rescaled_dist_zero hc).congr fun n => ((hc n).dist_le' h).symm)
  have hPushNormLe n : norm2 ((c n).pushforward2.toFiltration3 x) ≤ norm2 x := ((c n).pushforward2.normOf_transfer x).le
  have sum n := ((c n).of_equiv2.compatible_iff_inner_add_eq_zero _).1 (cancelsOnSteps_pushforward (c n) x)
  have hAddConstLimit := (gram_sub_tendsto_zero_of_bounded (y := fun _ => x) (fun _ => le_rfl) hw).add_const (pairing2 x b)
  simp only [sub_add_cancel, zero_add] at hAddConstLimit
  have l₁ := hAddConstLimit.sub (gram_sub_tendsto_zero_of_bounded hPushNormLe hw)
  have l₂ := hAddConstLimit.neg.sub (gram_sub_tendsto_zero_of_bounded hPushNormLe hw')
  rw [sub_zero] at l₁ l₂
  refine ⟨l₁.congr fun n => ?_, l₂.congr fun n => ?_⟩ <;>
    simp only [inner_smul_right2, eq_neg_of_add_eq_zero_right (sum n), (c n).inner_toFiltration_cell] <;> ring
theorem dist_map_le_dist_pushforward (h : Filtration2.IsOpposite b b') {N : FiniteRankModel.{0} K} {g : FiniteRankModel.DimensionPreservingMap M N} {V' : N.F}
    (hg : FiniteRankModel.AsymptoticCompatibility g b V') (n : ℕ) (x y : M.F) :
    dist (g.toFiltration3 x) (g.toFiltration3 y) ≤ dist ((c n).pushforward2.toFiltration3 x) ((c n).pushforward2.toFiltration3 y) := by
  have of_equiv2 := isOpposite_of_eventually_isOpposite g h (by rw [inner_comm, hg.inner_eq_integral_mul, inner_comm])
  have hPushInvariant z : g.toFiltration3 ((c n).pushforward2.toFiltration3 z) = g.toFiltration3 z := (hc n).map_pushforward_eq_of_cancels n.succ_ne_zero g of_equiv2
    (hg.inner_eq_integral_mul z).le (opposite_unique_of_cancelsOnSteps hg.of_equiv2 of_equiv2 (hg.eval_pairing_cancels b') ▸ hg.eval_pairing_cancels z)
  simpa [hPushInvariant] using g.lipschitz_one_transfer.dist_le_mul ((c n).pushforward2.toFiltration3 x) ((c n).pushforward2.toFiltration3 y)

end GridBounded

theorem asymptoticCompatibility_of_dist_le {M N P : FiniteRankModel.{0} K} {g : FiniteRankModel.DimensionPreservingMap M N} {D : FiniteRankModel.DimensionPreservingMap M P}
    {V : M.F} {V' : N.F} {W : P.F} (hg : FiniteRankModel.AsymptoticCompatibility g V V') (of_equiv2 : Filtration2.IsOpposite (D.toFiltration3 V) W)
    (eval_pairing_cancels : ∀ x, Filtration2.CancelsOnSteps (D.toFiltration3 V) W (D.toFiltration3 x)) (inner_eq_integral_mul : ∀ x, pairing2 (D.toFiltration3 x) (D.toFiltration3 V) = pairing2 x V)
    (le : ∀ x y, dist (g.toFiltration3 x) (g.toFiltration3 y) ≤ dist (D.toFiltration3 x) (D.toFiltration3 y)) :
    FiniteRankModel.AsymptoticCompatibility D V W := by
  have shift (t : ℝ≥0) z : D.toFiltration3 (z ⊞₂ t • V) = D.toFiltration3 z ⊞₂ t • D.toFiltration3 V := by
    rw [D.transfer_add_of_inner_eq, D.transfer_smul]
    rw [D.transfer_smul, inner_smul_right2, inner_smul_right2, inner_eq_integral_mul]
  have ge x y : dist (D.toFiltration3 x) (D.toFiltration3 y) ≤ dist (g.toFiltration3 x) (g.toFiltration3 y) := by
    refine hg.dist_transfer_eq_iInf x y ▸ le_ciInf fun t => ?_
    rw [← (of_equiv2.smul t).dist_box_eq_of_compatible (of_equiv2.compatible_smul_pair (eval_pairing_cancels x) t) (of_equiv2.compatible_smul_pair (eval_pairing_cancels y) t),
      ← shift, ← shift]
    simpa using D.lipschitz_one_transfer.dist_le_mul (x ⊞₂ t • V) (y ⊞₂ t • V)
  exact ⟨of_equiv2, eval_pairing_cancels, inner_eq_integral_mul, fun x y => le_antisymm (ge x y) (le x y) ▸ hg.dist_eq x y⟩
theorem exists_ext_compat_pair (S : admissibleDefect K G) (b b' : S.src.M.F) (h : Filtration2.IsOpposite (S.d.toFiltration3 b) (S.d.toFiltration3 b'))
    (hb : ∀ g, S.src.a.toFiltration3 g b = b) (hb' : ∀ g, S.src.a.toFiltration3 g b' = b') :
    ∃ (T : admissibleDefect K G) (E : Ext S T) (c : EquivariantDimensionMap S.src.a T.src.a),
      FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap b (E.i.toFiltration3 b') ∧ (∀ x, Filtration2.CancelsOnSteps b b' x → c.toFiltration3 x = E.i.toFiltration3 x) ∧
      ∀ x, pairing2 (S.d.toFiltration3 x) (S.d.toFiltration3 b) ≤ pairing2 x b → Filtration2.CancelsOnSteps (S.d.toFiltration3 b) (S.d.toFiltration3 b') (S.d.toFiltration3 x) →
        T.d.toFiltration3 (c.toFiltration3 x) = E.i'.toFiltration3 (S.d.toFiltration3 x) := by
  have hChoicePrereq := opposite_of_toFiltration_opposite S.d.toDimensionPreservingMap h
  choose c hc using fun n : ℕ => exists_roundedOppositePair hChoicePrereq n.succ_ne_zero
  have hHyperfilterLeAtTop := (hyperfilter_le_cofinite (α := ℕ)).trans Nat.cofinite_eq_atTop.le
  obtain ⟨T, ⟨E⟩⟩ := exists_ultrapower_extension (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.mass2 = 1 := fun _ => S.src.one
  obtain ⟨D, hgr, hDLimit⟩ := E.U.exists_pushforward one Set.univ univ_mem fun n _ => (c n).pushforward2
  have lim x := hDLimit x _ fun _ _ => rfl
  have hDEqOn x (hx : Filtration2.CancelsOnSteps b b' x) : D.toFiltration3 x = E.i.toFiltration3 x := by
    rw [(lim x).2, E.source_embedding_eq_lim_const]
    exact congrArg _ (funext fun n => pushforward_eq_self_of_cancels (c n) ((hc n).eval_pairing_cancels x hx))
  have hAdmissible5 := hDEqOn b hChoicePrereq.compatible_left
  have gram_smul_smul x : pairing2 (D.toFiltration3 x) (E.i.toFiltration3 b) = pairing2 x b ∧ pairing2 (D.toFiltration3 x) (E.i.toFiltration3 b') = -pairing2 x b := by
    have l := tendsto_gram_opposite_pair hc hChoicePrereq x
    refine ⟨tendsto_nhds_unique ?_ (l.1.mono_left hHyperfilterLeAtTop),
      tendsto_nhds_unique ?_ (l.2.mono_left hHyperfilterLeAtTop)⟩ <;>
      rw [(lim x).2, E.source_embedding_eq_lim_const] <;> exact E.U.tendsto_scaled_inner one (lim x).1 (IsFlatAt.const _)
  obtain ⟨N, g, V', hg⟩ := FiniteRankModel.exists_asymptotic_compatibility S.src.M b
  have of_equiv2 : Filtration2.IsOpposite (D.toFiltration3 b) (E.i.toFiltration3 b') := hAdmissible5 ▸ (isoTransfer_equiv _ _).2 hChoicePrereq
  refine ⟨T, E.toExt, ⟨D, fun g ι _ A => ?_⟩,
    asymptoticCompatibility_of_dist_le hg of_equiv2 (fun x => (of_equiv2.compatible_iff_inner_add_eq_zero _).2 ?_) (fun x => hAdmissible5 ▸ (gram_smul_smul x).1)
      (fun x y => ?_), hDEqOn, fun x hip hk => ?_⟩
  · rw [hgr ι _ _ fun _ _ => rfl, hgr ι A _ fun _ _ => rfl, E.act]
    refine congrArg _ (funext fun n => ?_)
    have fix := (hc n).fixed_of_fixed_endpoints hChoicePrereq _ g (hb g) (hb' g)
    exact pushforward_commutes_with_action _ _ g fix.1 fix.2 ι A
  · rw [hAdmissible5, (gram_smul_smul x).1, (gram_smul_smul x).2, add_neg_cancel]
  · rw [(lim x).2, (lim y).2]
    exact ge_of_tendsto (E.U.tendsto_dist_ultraproduct one (lim x).1 (lim y).1)
      (.of_forall fun n => dist_map_le_dist_pushforward hc hChoicePrereq hg n x y)
  · show T.d.toFiltration3 (D.toFiltration3 x) = _
    rw [(lim x).2, E.dimension_map_lim (lim x).1, E.target_embedding_eq_lim_const]
    exact congrArg _ (funext fun n => (hc n).map_pushforward_eq_of_cancels n.succ_ne_zero S.d.toDimensionPreservingMap h hip hk)
theorem exists_fixed_asymptotic_ext (O : AdmissibleData K G) (V : O.M.F) (hV : ∀ g, O.a.toFiltration3 g V = V) :
    ∃ (O' : AdmissibleData K G) (c : EquivariantDimensionMap O.a O'.a) (V' : O'.M.F),
      FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap V V' ∧ ∀ g, O'.a.toFiltration3 g V' = V' := by
  obtain ⟨N, d, V', a', equivariantMap, hMapCompat, fix, -⟩ := FiniteRankModel.exists_equivariant_compatible_map O.M V ⟨O.a.toGroupAction2, O.a.size2⟩ hV
  exact ⟨⟨N, ⟨a'.toGroupAction2, a'.size2⟩, (mass_eq_of_dimensionMap d).trans O.one⟩, ⟨d, hMapCompat⟩, V', equivariantMap, fix⟩

end AuxiliaryTheory.PrimeCoordinates.Truncation2
