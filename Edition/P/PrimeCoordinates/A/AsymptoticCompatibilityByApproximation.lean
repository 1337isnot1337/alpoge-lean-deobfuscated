/- Reading edition
Uses RoundedOppositePair limits and ultrapowers to build equivariant AsymptoticCompatibility
extensions for G-fixed opposite pairs on AdmissibleDimensionMap and fixed V.
-/

module

public import P.PrimeCoordinates.R.RoundedOppositePairApproximation
public import P.PrimeCoordinates.D.DimensionUltraproductsAndExtensions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.OppositeApproximation
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {G : Type} [Group G]

section RoundedOppositePairApprox
variable {M : FiniteRankModel.{0} K} {b b' : M.F} {c : ℕ → LocalModels.CellDecomposition M} (hc : ∀ n, RoundedOppositePair b b' (n + 1) (c n))
include hc

theorem tendsto_rescaled_dist_zero : Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (√M.mass2)).add (Filtration2.tendsto_dist_truncate b)).comp
    (tendsto_add_atTop_nat 1)
  rw [add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).dist_le2 n.succ_ne_zero) lim

theorem tendsto_gram_opposite_pair (h : Filtration2.IsOpposite b b') (x : M.F) :
    Tendsto (fun n => pairing2 ((c n).pushforward2.toFiltration3 x) b) atTop (𝓝 (pairing2 x b)) ∧
      Tendsto (fun n => pairing2 ((c n).pushforward2.toFiltration3 x) b') atTop (𝓝 (-pairing2 x b)) := by
  have lim := (tendsto_rescaled_dist_zero hc).const_mul (2 * norm2 x)
  rw [mul_zero] at lim
  have hGramErrorBounds : ∀ n, |pairing2 ((c n).pushforward2.toFiltration3 x) b - pairing2 x b| ≤ 2 * norm2 x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b ∧
      |pairing2 ((c n).pushforward2.toFiltration3 x) b' - -pairing2 x b| ≤ 2 * norm2 x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b := fun n => by
    set δ : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹
    have h₁ := abs_le.1 (abs_inner_sub_le_norm_mul_dist ((c n).pushforward2.toFiltration3 x) (δ • (c n).z) b)
    have h₂ := abs_le.1 (abs_inner_sub_le_norm_mul_dist ((c n).pushforward2.toFiltration3 x) (δ • (c n).z') b')
    have h₃ := abs_le.1 (abs_inner_sub_le_norm_mul_dist x (δ • (c n).z) b)
    have h₄ := (((c n).isOpposite.smul δ).compatible_iff_inner_add_eq_zero _).1 ((c n).isOpposite.compatible_smul_pair (cancelsOnSteps_pushforward (c n) x) δ)
    have h₅ : pairing2 ((c n).pushforward2.toFiltration3 x) (δ • (c n).z) = pairing2 x (δ • (c n).z) := by
      rw [inner_smul_right2, inner_smul_right2, (c n).inner_toFiltration_cell]
    rw [(hc n).dist_le' h] at h₂
    rw [(c n).pushforward2.normOf_transfer] at h₁ h₂
    exact ⟨abs_le.2 ⟨by linarith [h₁.2, h₃.1], by linarith [h₁.1, h₃.2]⟩,
      abs_le.2 ⟨by linarith [h₂.2, h₃.2], by linarith [h₂.1, h₃.1]⟩⟩
  exact ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hGramErrorBounds n).1) lim),
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (hGramErrorBounds n).2) lim)⟩

theorem dist_map_le_dist_pushforward (h : Filtration2.IsOpposite b b') {N : FiniteRankModel.{0} K} {g : FiniteRankModel.DimensionPreservingMap M N} {V' : N.F} (hg : FiniteRankModel.AsymptoticCompatibility g b V')
    (n : ℕ) (x y : M.F) : dist (g.toFiltration3 x) (g.toFiltration3 y) ≤ dist ((c n).pushforward2.toFiltration3 x) ((c n).pushforward2.toFiltration3 y) := by
  obtain rfl := map_opposite_eq_target hg h
  have factor := fun w => (hc n).map_pushforward_eq_of_cancels n.succ_ne_zero g hg.isOpposite (hg.pairing_preserved w).le (hg.eval_pairing_cancels w)
  rw [← factor x, ← factor y]
  simpa using g.lipschitz_one_transfer.dist_le_mul _ _
end RoundedOppositePairApprox

theorem asymptoticCompatibility_of_dist_le {M N P : FiniteRankModel.{0} K} {g : FiniteRankModel.DimensionPreservingMap M N} {D : FiniteRankModel.DimensionPreservingMap M P} {V : M.F} {V' : N.F} {W : P.F}
    (hg : FiniteRankModel.AsymptoticCompatibility g V V') (hOppositePair : Filtration2.IsOpposite (D.toFiltration3 V) W) (eval_pairing_cancels : ∀ x, Filtration2.CancelsOnSteps (D.toFiltration3 V) W (D.toFiltration3 x))
    (hPairingPreserved : ∀ x, pairing2 (D.toFiltration3 x) (D.toFiltration3 V) = pairing2 x V)
    (le : ∀ x y, dist (g.toFiltration3 x) (g.toFiltration3 y) ≤ dist (D.toFiltration3 x) (D.toFiltration3 y)) : FiniteRankModel.AsymptoticCompatibility D V W := by
  refine ⟨hOppositePair, eval_pairing_cancels, hPairingPreserved, fun x y => ?_⟩
  have box : ∀ (r : ℝ≥0) w, D.toFiltration3 (r • V ⊞₂ w) = D.toFiltration3 w ⊞₂ r • D.toFiltration3 V := fun r w => by
    rw [box_comm, D.transfer_add_of_inner_eq, D.transfer_smul]
    rw [D.transfer_smul, inner_smul_right2, inner_smul_right2, hPairingPreserved]
  have ge : dist (D.toFiltration3 x) (D.toFiltration3 y) ≤ dist (g.toFiltration3 x) (g.toFiltration3 y) := ge_of_tendsto' (hg.dist_eq x y) fun r => by
    rw [← (hOppositePair.smul r).dist_box_right_eq_of_cancellation (hOppositePair.compatible_smul_pair (eval_pairing_cancels x) r) (hOppositePair.compatible_smul_pair (eval_pairing_cancels y) r), ← box, ← box]
    simpa using D.lipschitz_one_transfer.dist_le_mul _ _
  rw [le_antisymm ge (le x y)]
  exact hg.dist_eq x y

theorem exists_ext_compat_pair (S : AdmissibleDimensionMap K G) (b b' : S.src.M.F) (h : Filtration2.IsOpposite (S.d.toFiltration3 b) (S.d.toFiltration3 b'))
    (hb : ∀ g, S.src.a.toFiltration3 g b = b) (hb' : ∀ g, S.src.a.toFiltration3 g b' = b') :
    ∃ (T : AdmissibleDimensionMap K G) (E : Ext S T) (c : EquivariantDimensionMap S.src.a T.src.a), FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap b (E.i.toFiltration3 b') ∧
      (∀ x, Filtration2.CancelsOnSteps b b' x → c.toFiltration3 x = E.i.toFiltration3 x) ∧
      ∀ x, pairing2 (S.d.toFiltration3 x) (S.d.toFiltration3 b) ≤ pairing2 x b → Filtration2.CancelsOnSteps (S.d.toFiltration3 b) (S.d.toFiltration3 b') (S.d.toFiltration3 x) →
        T.d.toFiltration3 (c.toFiltration3 x) = E.i'.toFiltration3 (S.d.toFiltration3 x) := by
  have ho : Filtration2.IsOpposite b b' := opposite_of_toFiltration_opposite S.d.toDimensionPreservingMap h
  choose c hc using fun n : ℕ => exists_roundedOppositePair ho n.succ_ne_zero
  obtain ⟨T, ⟨E⟩⟩ := exists_ultrapower_extension (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.mass2 = 1 := fun _ => S.src.one
  obtain ⟨D, hLimitSubspace, toFiltration3⟩ := E.U.exists_pushforward one Set.univ univ_mem fun n _ => (c n).pushforward2
  have hFiltrationAux := fun x => (toFiltration3 x (fun n => (c n).pushforward2.toFiltration3 x) fun _ _ => rfl).1
  have lim := fun x => (toFiltration3 x (fun n => (c n).pushforward2.toFiltration3 x) fun _ _ => rfl).2
  have hEquivariant : ∀ g ι [Fintype ι] (A : S.src.M.Sub ι),
      D.inducedMap ι ((S.src.a.hom g).app ι A) = (T.src.a.hom g).app ι (D.inducedMap ι A) := fun g ι _ A => by
    rw [hLimitSubspace ι A _ fun _ _ => rfl, E.act]
    symm
    refine (hLimitSubspace ι _ _ fun n _ => ?_).symm
    obtain ⟨hz, hz'⟩ := (hc n).fixes_cell_pair ho S.src.a g (hb g) (hb' g)
    exact (pushforward_commutes_with_action (c n) S.src.a g hz hz' ι A).symm
  have fix : ∀ x, Filtration2.CancelsOnSteps b b' x → D.toFiltration3 x = E.i.toFiltration3 x := fun x hx => by
    rw [lim, E.source_embedding_eq_lim_const]
    exact congrArg _ (funext fun n => pushforward_eq_self_of_cancels (c n) ((hc n).cancelsOnSteps_mono x hx))
  have prod : ∀ x, pairing2 (D.toFiltration3 x) (E.i.toFiltration3 b) = pairing2 x b ∧ pairing2 (D.toFiltration3 x) (E.i.toFiltration3 b') = -pairing2 x b := fun x => by
    rw [lim, E.source_embedding_eq_lim_const, E.source_embedding_eq_lim_const]
    exact ⟨tendsto_nhds_unique (E.U.tendsto_scaled_inner one (hFiltrationAux x) (UniformlyTruncatableAlong.const b))
        ((tendsto_gram_opposite_pair hc ho x).1.mono_left Nat.hyperfilter_le_atTop),
      tendsto_nhds_unique (E.U.tendsto_scaled_inner one (hFiltrationAux x) (UniformlyTruncatableAlong.const b'))
        ((tendsto_gram_opposite_pair hc ho x).2.mono_left Nat.hyperfilter_le_atTop)⟩
  have hOppositePair : Filtration2.IsOpposite (E.i.toFiltration3 b) (E.i.toFiltration3 b') := (mapFiltration_isOpposite_iff _ _).2 ho
  rw [← fix b ho.compatible_left] at prod hOppositePair
  obtain ⟨N, g, V', hg⟩ := S.src.M.exists_asymptotic_compatibility b
  refine ⟨T, E.toExt, ⟨D, hEquivariant⟩, ?_, fix, fun x hip hx => ?_⟩
  · refine asymptoticCompatibility_of_dist_le hg hOppositePair (fun x => (hOppositePair.compatible_iff_inner_add_eq_zero _).2 ?_) (fun x => (prod x).1) fun x y => ?_
    · rw [(prod x).1, (prod x).2, add_neg_cancel]
    · rw [lim, lim]
      exact ge_of_tendsto' (E.U.tendsto_dist_ultraproduct one (hFiltrationAux x) (hFiltrationAux y)) fun n => dist_map_le_dist_pushforward hc ho hg n x y
  · refine (congrArg T.d.toFiltration3 (lim x)).trans ?_
    rw [E.dimension_map_lim (hFiltrationAux x), E.target_embedding_eq_lim_const]
    exact congrArg _ (funext fun n => (hc n).map_pushforward_eq_of_cancels n.succ_ne_zero S.d.toDimensionPreservingMap h hip hx)

theorem exists_fixed_asymptotic_ext (O : AdmissibleData K G) (V : O.M.F) (hV : ∀ g, O.a.toFiltration3 g V = V) :
    ∃ (O' : AdmissibleData K G) (c : EquivariantDimensionMap O.a O'.a) (V' : O'.M.F),
      FiniteRankModel.AsymptoticCompatibility c.toDimensionPreservingMap V V' ∧ ∀ g, O'.a.toFiltration3 g V' = V' := by
  obtain ⟨N, d, V', a', hAsymptoticCompat, hEquivariant, fix, -⟩ := O.M.exists_equivariant_compatible_map V ⟨O.a.toGroupAction2, O.a.size2⟩ hV
  exact ⟨⟨N, ⟨a'.toGroupAction2, a'.preservesDimension⟩, d.mass2.trans O.one⟩, ⟨d, hEquivariant⟩, V', hAsymptoticCompat, fix⟩

end AuxiliaryTheory.PrimeCoordinates.OppositeApproximation
