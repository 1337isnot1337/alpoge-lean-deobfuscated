/- Reading edition
Constructs rounded opposite pairs, bounds their approximation errors after rescaling, and
proves compatibility with pushforwards, dimension-preserving maps and group actions.
-/

module

public import P.PrimeCoordinates.F.FiltrationStepReuseAndOpposites
public import P.Auxiliary.C.CellDecompositionClosure

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Truncation2
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K} (c : LocalModels.CellDecomposition M)

theorem cancelsOnSteps_pushforward (x : M.F) : Filtration2.CancelsOnSteps c.z c.z' (c.pushforward2.toFiltration3 x) := fun a => c.isCellSplit_cellClosure (x.step a)

theorem pushforward_eq_self_of_cancels {x : M.F} (h : Filtration2.CancelsOnSteps c.z c.z' x) : c.pushforward2.toFiltration3 x = x :=
  Filtration2.ext (funext fun a => c.cellClosure_of_isCellSplit (h a))

theorem cancelsOnSteps_box_large_smul {x : M.F} {B : ℝ} (hx : Filtration2.SupportedIn x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : Filtration2.CancelsOnSteps c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨lo, hi⟩ := box_step_bounds_of_bounded hx (Λ • c.z) s
  rw [Filtration2.smul_step_of_ne_zero h₀] at lo hi
  have hDivGapLeOne : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
    rw [div_add_one pos.ne', div_le_div_iff_of_pos_right pos]; linarith
  refine isCellSplit_of_comparable_steps c.of_equiv2 fun a => ?_
  rcases le_or_gt a ⌈(s - B) / Λ⌉ with le | gt
  · exact .inl (hi.trans ((c.int.1 _).le.trans (c.z.anti le)))
  · have : ((⌈(s - B) / Λ⌉ : ℤ) : ℝ) + 1 ≤ ⌈a⌉ := by exact_mod_cast Int.lt_ceil.2 gt
    refine .inr ((c.int.1 a).le.trans ((c.z.anti ?_).trans lo))
    linarith [Int.le_ceil ((s - B) / Λ)]

theorem pushforward_box_large_smul_eq {x : M.F} {B : ℝ} (hx : Filtration2.SupportedIn x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0)
    (hΛ : 2 * B ≤ Λ) : c.pushforward2.toFiltration3 x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have hz := pushforward_eq_self_of_cancels c c.of_equiv2.compatible_left
  rw [← pushforward_eq_self_of_cancels c (cancelsOnSteps_box_large_smul c hx h₀ hΛ), toFiltration_box_of_gram_le, toFiltration_smul, hz]
  rw [toFiltration_smul, hz, inner_smul_right2, inner_smul_right2, c.inner_toFiltration_cell]

theorem map_pushforward_eq_of_bounded (d : FiniteRankModel.DimensionPreservingMap M N) (hd : Filtration2.IsOpposite (d.toFiltration3 c.z) (d.toFiltration3 c.z'))
    {x : M.F} {B : ℝ≥0} (hx : Filtration2.SupportedIn x B) (hip : pairing2 (d.toFiltration3 x) (d.toFiltration3 c.z) = pairing2 x c.z)
    (hk : Filtration2.CancelsOnSteps (d.toFiltration3 c.z) (d.toFiltration3 c.z') (d.toFiltration3 x)) : d.toFiltration3 (c.pushforward2.toFiltration3 x) = d.toFiltration3 x := by
  set Λ : ℝ≥0 := 2 * B + 1
  have kin := map_cancellation_and_gram d hd (cancelsOnSteps_pushforward c x)
  have e := congrArg d.toFiltration3 (pushforward_box_large_smul_eq c hx (Λ := Λ) (by positivity) (by simp [Λ]))
  rw [toFiltration_box_of_gram_le d (by rw [toFiltration_smul, inner_smul_right2, inner_smul_right2, kin.2.1]),
    toFiltration_box_of_gram_le d (by rw [toFiltration_smul, inner_smul_right2, inner_smul_right2, hip]), toFiltration_smul] at e
  exact (hd.smul Λ).field_point_ext_of_base_change (hd.compatible_smul_pair kin.1 Λ) (hd.compatible_smul_pair hk Λ) e

theorem map_pushforward_eq_of_cancels (d : FiniteRankModel.DimensionPreservingMap M N) (hd : Filtration2.IsOpposite (d.toFiltration3 c.z) (d.toFiltration3 c.z')) {x : M.F}
    (hip : pairing2 (d.toFiltration3 x) (d.toFiltration3 c.z) ≤ pairing2 x c.z)
    (hk : Filtration2.CancelsOnSteps (d.toFiltration3 c.z) (d.toFiltration3 c.z') (d.toFiltration3 x)) : d.toFiltration3 (c.pushforward2.toFiltration3 x) = d.toFiltration3 x := by
  have lim : Tendsto (fun n : ℕ => x.truncate2 n) atTop (𝓝 x) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm] using Filtration2.tendsto_dist_truncate x)
  have e (n : ℕ) : d.toFiltration3 (c.pushforward2.toFiltration3 (x.truncate2 n)) = d.toFiltration3 (x.truncate2 n) := by
    have hs := truncate_usesStepsOf (n : ℝ≥0) x
    refine map_pushforward_eq_of_bounded c d hd (Filtration2.truncate_supportedIn x n) ?_ ((hs.pushforward2 d).eval_pairing_cancels hd hk)
    rw [inner_comm, hs.inner_toFiltration_cell d (by rwa [inner_comm, inner_comm c.z]), inner_comm]
  have l₁ := (((lipschitz_toFiltration d).continuous.comp (lipschitz_toFiltration c.pushforward2).continuous).tendsto x).comp lim
  exact tendsto_nhds_unique (l₁.congr e) (((lipschitz_toFiltration d).continuous.tendsto x).comp lim)

theorem pushforward_commutes_with_action {G : Type} [Group G] (a : GroupAction2 G M) (g : G) (h : a.toFiltration3 g c.z = c.z)
    (h' : a.toFiltration3 g c.z' = c.z') (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.pushforward2.inducedMap ι ((a.hom g).app ι S) = (a.hom g).app ι (c.pushforward2.inducedMap ι S) := by
  have hAppConst (A : M.Sub Unit) : (a.hom g).app ι (LocalModels.productSub fun _ : ι => A) =
      LocalModels.productSub fun _ => (a.hom g).app Unit A := by
    rw [LocalModels.productSub, LocalModels.productSub, ← SubmoduleModel.GroupAction2.orderIso_apply, OrderIso.map_iInf]
    exact iInf_congr fun j => (a.hom g).comapComm _ _
  have hz (m : ℝ) : (a.hom g).app Unit (c.z.step m) = c.z.step m := congrArg (Filtration2.step · m) h
  have hz' (m : ℝ) : (a.hom g).app Unit (c.z'.step m) = c.z'.step m := congrArg (Filtration2.step · m) h'
  show c.cellClosure ι _ = a.toGroupAction2.orderIso g ι (c.cellClosure ι S)
  simp only [LocalModels.CellDecomposition.cellClosure, OrderIso.map_iSup, OrderIso.map_inf, OrderIso.map_sup,
    SubmoduleModel.GroupAction2.orderIso_apply, hAppConst, hz, hz']

structure RoundedOppositePair (b b' : M.F) (k : ℕ) (c : LocalModels.CellDecomposition M) : Prop where
  z : c.z = LocalModels.normalizeTrunc (k * k) ((k : ℝ≥0) • b)
  eval_pairing_cancels : ∀ x, Filtration2.CancelsOnSteps b b' x → Filtration2.CancelsOnSteps c.z c.z' x

theorem exists_roundedOppositePair {b b' : M.F} (h : Filtration2.IsOpposite b b') {k : ℕ} (hk : k ≠ 0) :
    ∃ c, RoundedOppositePair b b' k c := by
  obtain ⟨c, -, hz, hk'⟩ := LocalModels.exists_cellDecomposition h (inv_ne_zero (Nat.cast_ne_zero.2 hk)) 0 (k * k)
  exact ⟨c, by rw [hz, inv_inv, Filtration2.translate_zero], fun x hx a => hk' _ (hx a)⟩

private theorem normalizeTrunc_step_eq_map {x : M.F} {y : N.F} (f : M.Sub Unit → N.Sub Unit) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (h : ∀ a, y.step a = f (x.step a)) (R : ℕ) (a : ℝ) :
    (LocalModels.normalizeTrunc R y).step a = f ((LocalModels.normalizeTrunc R x).step a) := by
  simp only [LocalModels.normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate, h]
  split_ifs <;> simp [ht, hb]

theorem map_normalizeTrunc (d : FiniteRankModel.DimensionPreservingMap M N) (R : ℕ) (x : M.F) :
    d.toFiltration3 (LocalModels.normalizeTrunc R x) = LocalModels.normalizeTrunc R (d.toFiltration3 x) :=
  Filtration2.ext (funext fun a => (normalizeTrunc_step_eq_map _ (d.graph_subgroup_top_eq Unit) d.split_bot (fun _ => rfl) R a).symm)

namespace RoundedOppositePair
variable {c} {b b' : M.F} {k : ℕ} (hc : RoundedOppositePair b b' k c) (h : Filtration2.IsOpposite b b') (hk : k ≠ 0)
include hc hk

theorem compatible_z_of_normalize_trunc : UsesStepsOf2 c.z b := fun a => by
  rw [hc.z]
  simp only [LocalModels.normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, Filtration2.smul_step_of_ne_zero (Nat.cast_ne_zero.2 hk) b _⟩), .inr (.inl rfl)]

theorem dist_le2 : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.mass2 / k + dist b (b.truncate2 k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hScaledDistLe : dist ((k : ℝ≥0)⁻¹ • c.z) (b.truncate2 k) ≤ √M.mass2 / k := by
    rw [← inv_smul_smul₀ hk' (b.truncate2 k), MetricCone.dist_smul_smul, hc.z, LocalModels.normalizeTrunc, Nat.cast_mul,
      truncate_smul2 hk', dist_comm, div_eq_inv_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left ((Filtration2.dist_discretize_le one_pos _).trans_eq (one_mul _))
      (by positivity)
  linarith [dist_triangle ((k : ℝ≥0)⁻¹ • c.z) (b.truncate2 k) b, dist_comm b (b.truncate2 k)]

omit hk in
include h in
theorem admissibleMultiplicityFamilies : Filtration2.CancelsOnSteps b b' c.z ∧ Filtration2.CancelsOnSteps b b' c.z' :=
  cancelsOnSteps_swap_opposite_pairs h c.of_equiv2 (hc.eval_pairing_cancels b h.compatible_left) (hc.eval_pairing_cancels b' h.compatible_right)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  dist_opposites_eq_of_cancels h (c.of_equiv2.smul _) (h.compatible_smul (hc.admissibleMultiplicityFamilies h).2 _)
    (c.of_equiv2.compatible_smul_pair (hc.eval_pairing_cancels b h.compatible_left) _)

theorem pushforward2 (d : FiniteRankModel.DimensionPreservingMap M N) (hd : Filtration2.IsOpposite (d.toFiltration3 b) (d.toFiltration3 b')) :
    ∃ e, RoundedOppositePair (d.toFiltration3 b) (d.toFiltration3 b') k e ∧ e.z = d.toFiltration3 c.z ∧ e.z' = d.toFiltration3 c.z' := by
  have hDAux := map_cancellation_and_gram d hd (hc.admissibleMultiplicityFamilies (opposite_of_toFiltration_opposite d hd)).2
  obtain ⟨e, he⟩ := exists_roundedOppositePair hd hk
  have hZEqFiltration : e.z = d.toFiltration3 c.z := by rw [he.z, hc.z, map_normalizeTrunc, toFiltration_smul]
  refine ⟨e, he, hZEqFiltration, (opposite_unique_of_cancelsOnSteps e.of_equiv2 ?_ (he.eval_pairing_cancels _ hDAux.1)).symm⟩
  rw [hZEqFiltration]
  exact isOpposite_of_eventually_isOpposite d c.of_equiv2 (by rw [inner_comm, (hc.compatible_z_of_normalize_trunc hk).inner_toFiltration_cell d hDAux.2.1.le, inner_comm])

theorem map_pushforward_eq_of_cancels (d : FiniteRankModel.DimensionPreservingMap M N) (hd : Filtration2.IsOpposite (d.toFiltration3 b) (d.toFiltration3 b')) {x : M.F}
    (hip : pairing2 (d.toFiltration3 x) (d.toFiltration3 b) ≤ pairing2 x b) (hx : Filtration2.CancelsOnSteps (d.toFiltration3 b) (d.toFiltration3 b') (d.toFiltration3 x)) :
    d.toFiltration3 (c.pushforward2.toFiltration3 x) = d.toFiltration3 x := by
  obtain ⟨e, he, hZEqFiltration, heAux⟩ := hc.pushforward2 hk d hd
  have ho := e.of_equiv2
  have hk' := he.eval_pairing_cancels _ hx
  rw [hZEqFiltration, heAux] at ho hk'
  exact Truncation2.map_pushforward_eq_of_cancels c d ho ((hc.compatible_z_of_normalize_trunc hk).inner_toFiltration_cell d hip).le hk'

omit hk in
include h in
theorem fixed_of_fixed_endpoints {G : Type} [Group G] (a : GroupAction2 G M) (g : G) (hb : a.toFiltration3 g b = b)
    (hb' : a.toFiltration3 g b' = b') : a.toFiltration3 g c.z = c.z ∧ a.toFiltration3 g c.z' = c.z' := by
  have hFixScaledB : a.toFiltration3 g ((k : ℝ≥0) • b) = (k : ℝ≥0) • b := by
    rw [GroupAction2.toFiltration3, isoTransfer_smul, ← GroupAction2.toFiltration3, hb]
  have hz : a.toFiltration3 g c.z = c.z := by
    rw [hc.z]
    exact Filtration2.ext (funext fun s => (normalizeTrunc_step_eq_map _ (SubmoduleModel.Hom.app_top _) (SubmoduleModel.Hom.app_bot _)
      (fun t => (congrArg (Filtration2.step · t) hFixScaledB).symm) _ s).symm)
  have hw := (mapFiltration_cancelsOnSteps_iff (a.hom g) (a.size2 g Unit)).2 (hc.admissibleMultiplicityFamilies h).2
  rw [← GroupAction2.toFiltration3, ← GroupAction2.toFiltration3, ← GroupAction2.toFiltration3, hb, hb'] at hw
  refine ⟨hz, opposite_unique_of_cancelsOnSteps c.of_equiv2 ?_ (hc.eval_pairing_cancels _ hw)⟩
  rw [← hz]
  exact (isoTransfer_equiv (a.hom g) (a.size2 g Unit)).2 c.of_equiv2

end RoundedOppositePair

end AuxiliaryTheory.PrimeCoordinates.Truncation2
