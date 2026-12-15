/- Reading edition
Constructs rounded approximations to opposite filtration pairs, bounds their rescaled
distances, and proves compatibility with dimension-preserving maps and group actions
fixing both filtrations.
-/

module

public import P.PrimeCoordinates.O.OppositeFiltrationsAndStepInheritance
public import P.Auxiliary.C.CellSplittingClosureOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.OppositeApproximation
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K} (c : LocalModels.CellDecomposition M)

theorem cancelsOnSteps_pushforward (x : M.F) : Filtration2.CancelsOnSteps c.z c.z' (c.pushforward2.toFiltration3 x) := fun _ => c.isCellSplit_cellClosure _
theorem pushforward_eq_self_of_cancels {x : M.F} (h : Filtration2.CancelsOnSteps c.z c.z' x) : c.pushforward2.toFiltration3 x = x :=
  Filtration2.ext (funext fun a => c.cellClosure_of_isCellSplit (h a))

theorem cancelsOnSteps_box_large_smul {x : M.F} {B : ℝ} (hx : Filtration2.SupportedIn x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    Filtration2.CancelsOnSteps c.z c.z' (x ⊞₂ Λ • c.z) := fun s => by
  have pos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h₀)
  obtain ⟨low, high⟩ := box_step_bounds_of_bounded hx (Λ • c.z) s
  rw [Filtration2.smul_step_of_ne_zero h₀] at low high
  refine isCellSplit_of_comparable_steps c.of_equiv2 fun a => ?_
  rw [c.int.1 a]
  rcases le_or_gt ⌈a⌉ ⌈(s - B) / Λ⌉ with le | lt
  · rw [c.int.1] at high
    exact .inl (high.trans (c.z.anti (Int.cast_le.2 le)))
  · refine .inr ((c.z.anti ?_).trans low)
    have h₁ : ((⌈(s - B) / Λ⌉ + 1 : ℤ) : ℝ) ≤ ⌈a⌉ := Int.cast_le.2 lt
    have h₂ := Int.le_ceil ((s - B) / Λ)
    have h₃ : (s + B) / Λ ≤ (s - B) / Λ + 1 := by
      rw [div_add_one pos.ne']
      exact div_le_div_of_nonneg_right (by linarith) pos.le
    push_cast at h₁
    linarith

theorem pushforward_box_large_smul_eq {x : M.F} {B : ℝ} (hx : Filtration2.SupportedIn x B) {Λ : ℝ≥0} (h₀ : Λ ≠ 0) (hΛ : 2 * B ≤ Λ) :
    c.pushforward2.toFiltration3 x ⊞₂ Λ • c.z = x ⊞₂ Λ • c.z := by
  have fix : c.pushforward2.toFiltration3 (Λ • c.z) = Λ • c.z := by rw [c.pushforward2.transfer_smul, pushforward_eq_self_of_cancels c c.of_equiv2.compatible_left]
  rw [← pushforward_eq_self_of_cancels c (cancelsOnSteps_box_large_smul c hx h₀ hΛ), c.pushforward2.transfer_add_of_inner_eq, fix]
  rw [fix, inner_smul_right2, inner_smul_right2, c.inner_toFiltration_cell]

theorem map_pushforward_eq_of_bounded (d : FiniteRankModel.DimensionPreservingMap M N) (hd : Filtration2.IsOpposite (d.toFiltration3 c.z) (d.toFiltration3 c.z')) {x : M.F} {B : ℝ≥0}
    (hx : Filtration2.SupportedIn x B) (hip : pairing2 (d.toFiltration3 x) (d.toFiltration3 c.z) = pairing2 x c.z)
    (hk : Filtration2.CancelsOnSteps (d.toFiltration3 c.z) (d.toFiltration3 c.z') (d.toFiltration3 x)) : d.toFiltration3 (c.pushforward2.toFiltration3 x) = d.toFiltration3 x := by
  obtain ⟨admissibleMultiplicityFamilies, hConstructionProp, -⟩ := map_cancellation_and_gram d hd (cancelsOnSteps_pushforward c x)
  have box : ∀ (Λ : ℝ≥0) {y}, pairing2 (d.toFiltration3 y) (d.toFiltration3 c.z) = pairing2 y c.z →
      d.toFiltration3 (y ⊞₂ Λ • c.z) = d.toFiltration3 y ⊞₂ Λ • d.toFiltration3 c.z := fun Λ y hy => by
    rw [d.transfer_add_of_inner_eq, d.transfer_smul]
    rw [d.transfer_smul, inner_smul_right2, inner_smul_right2, hy]
  refine (hd.smul (2 * B + 1)).field_point_ext_of_base_change (hd.compatible_smul_pair admissibleMultiplicityFamilies _) (hd.compatible_smul_pair hk _) ?_
  rw [← box _ hip, ← box _ hConstructionProp, pushforward_box_large_smul_eq c hx (by positivity) (by push_cast; linarith)]

theorem map_pushforward_eq_of_cancels (d : FiniteRankModel.DimensionPreservingMap M N) (hd : Filtration2.IsOpposite (d.toFiltration3 c.z) (d.toFiltration3 c.z')) {x : M.F}
    (hip : pairing2 (d.toFiltration3 x) (d.toFiltration3 c.z) ≤ pairing2 x c.z) (hk : Filtration2.CancelsOnSteps (d.toFiltration3 c.z) (d.toFiltration3 c.z') (d.toFiltration3 x)) :
    d.toFiltration3 (c.pushforward2.toFiltration3 x) = d.toFiltration3 x := by
  have clip : ∀ A : ℝ≥0, d.toFiltration3 (c.pushforward2.toFiltration3 (x.truncate2 A)) = d.toFiltration3 (x.truncate2 A) := fun A => by
    refine map_pushforward_eq_of_bounded c d hd (Filtration2.truncate_supportedIn x A) ?_ (((truncate_usesStepsOf A x).pushforward2 d).eval_pairing_cancels hd hk)
    rw [inner_comm, inner_comm (x.truncate2 A)]
    exact (truncate_usesStepsOf A x).inner_toFiltration_cell d (by rwa [inner_comm, inner_comm c.z])
  have lim := Filtration2.tendsto_truncate x
  exact tendsto_nhds_unique ((((d.lipschitz_one_transfer.continuous.comp c.pushforward2.lipschitz_one_transfer.continuous).tendsto x).comp lim).congr clip)
    ((d.lipschitz_one_transfer.continuous.tendsto x).comp lim)

theorem pushforward_commutes_with_action {G : Type} [Group G] (a : GroupAction2 G M) (g : G) (h : a.toFiltration3 g c.z = c.z) (h' : a.toFiltration3 g c.z' = c.z')
    (ι : Type) [Fintype ι] (S : M.Sub ι) :
    c.pushforward2.inducedMap ι ((a.hom g).app ι S) = (a.hom g).app ι (c.pushforward2.inducedMap ι S) := by
  have sum : ∀ {y : M.F}, a.toFiltration3 g y = y → ∀ t,
      (a.hom g).app ι (LocalModels.productSub fun _ => y.step t) = LocalModels.productSub fun _ => y.step t := fun {y} hy t => by
    have step : (a.hom g).app Unit (y.step t) = y.step t := congrArg (fun w : M.F => w.step t) hy
    refine (OrderIso.map_iInf (α := M.Sub ι) (β := M.Sub ι) (a.toGroupAction2.orderIso g ι) _).trans (iInf_congr fun j => ?_)
    exact ((a.hom g).comapComm _ _).trans (congrArg _ step)
  refine Eq.trans (iSup_congr fun m => ?_)
    (OrderIso.map_iSup (α := M.Sub ι) (β := M.Sub ι) (a.toGroupAction2.orderIso g ι) _).symm
  rw [SubmoduleModel.GroupAction2.orderIso_apply, (a.hom g).app_inf, (a.hom g).app_sup, (a.hom g).app_inf, sum h, sum h, sum h']

structure RoundedOppositePair (b b' : M.F) (k : ℕ) (c : LocalModels.CellDecomposition M) : Prop where
  z : c.z = LocalModels.normalizeTrunc (k * k) ((k : ℝ≥0) • b)
  eval_pairing_cancels : ∀ x, Filtration2.CancelsOnSteps b b' x → Filtration2.CancelsOnSteps c.z c.z' x

theorem exists_roundedOppositePair {b b' : M.F} (h : Filtration2.IsOpposite b b') {k : ℕ} (hk : k ≠ 0) : ∃ c, RoundedOppositePair b b' k c := by
  obtain ⟨c, -, hz, eval_pairing_cancels⟩ := LocalModels.exists_cellDecomposition h (δ := (k : ℝ≥0)⁻¹) (by positivity) 0 (k * k)
  rw [inv_inv, Filtration2.translate_zero] at hz
  exact ⟨c, hz, fun x hx a => eval_pairing_cancels _ (hx a)⟩

theorem map_normalizeTrunc (d : FiniteRankModel.DimensionPreservingMap M N) (R : ℕ) (x : M.F) : d.toFiltration3 (LocalModels.normalizeTrunc R x) = LocalModels.normalizeTrunc R (d.toFiltration3 x) :=
  congrArg (Filtration2.discretize 1 0 one_pos) (Filtration2.map_truncate _ _ _ R x)

namespace RoundedOppositePair
variable {c} {b b' : M.F} {k : ℕ} (hc : RoundedOppositePair b b' k c) (h : Filtration2.IsOpposite b b') (hk : k ≠ 0)
include hc hk

theorem compatible_z_of_normalize_trunc : UsesStepsOf2 c.z b := fun a => by
  rw [hc.z, LocalModels.normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate, Filtration2.smul_step_of_ne_zero (Nat.cast_ne_zero.2 hk)]
  split_ifs
  exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]

theorem dist_le2 : dist ((k : ℝ≥0)⁻¹ • c.z) b ≤ √M.mass2 / k + dist b (b.truncate2 k) := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  have round : dist ((k : ℝ≥0)⁻¹ • c.z) (b.truncate2 k) ≤ √M.mass2 / k := by
    have := Filtration2.dist_discretize_le (θ := 0) one_pos ((k : ℝ≥0) • b.truncate2 k)
    conv_lhs => rw [← inv_smul_smul₀ hk' (b.truncate2 k)]
    rw [MetricCone.dist_smul_smul, hc.z, LocalModels.normalizeTrunc, Nat.cast_mul, truncate_smul2 hk', dist_comm, div_eq_inv_mul]
    rw [one_mul] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  linarith [dist_triangle_right ((k : ℝ≥0)⁻¹ • c.z) b (b.truncate2 k)]

omit hk in
include h in
theorem admissibleMultiplicityFamilies : Filtration2.CancelsOnSteps b b' c.z ∧ Filtration2.CancelsOnSteps b b' c.z' :=
  cancelsOnSteps_swap_opposite_pairs h c.of_equiv2 (hc.eval_pairing_cancels b h.compatible_left) (hc.eval_pairing_cancels b' h.compatible_right)

omit hk in
include h in
theorem dist_le' : dist ((k : ℝ≥0)⁻¹ • c.z') b' = dist ((k : ℝ≥0)⁻¹ • c.z) b :=
  dist_opposites_eq_of_cancels h (c.of_equiv2.smul _) (h.compatible_smul (hc.admissibleMultiplicityFamilies h).2 _) (c.of_equiv2.compatible_smul_pair (hc.eval_pairing_cancels b h.compatible_left) _)

theorem pushforward2 (d : FiniteRankModel.DimensionPreservingMap M N) (hd : Filtration2.IsOpposite (d.toFiltration3 b) (d.toFiltration3 b')) :
    ∃ e, RoundedOppositePair (d.toFiltration3 b) (d.toFiltration3 b') k e ∧ e.z = d.toFiltration3 c.z ∧ e.z' = d.toFiltration3 c.z' := by
  obtain ⟨e, he⟩ := exists_roundedOppositePair hd hk
  have hz : e.z = d.toFiltration3 c.z := by rw [he.z, hc.z, map_normalizeTrunc, d.transfer_smul]
  obtain ⟨admissibleMultiplicityFamilies, hip, -⟩ := map_cancellation_and_gram d hd (hc.admissibleMultiplicityFamilies (opposite_of_toFiltration_opposite d hd)).2
  have of_equiv2 : Filtration2.IsOpposite (d.toFiltration3 c.z') (d.toFiltration3 c.z) :=
    isOpposite_of_eventually_isOpposite d c.of_equiv2.symm ((hc.compatible_z_of_normalize_trunc hk).inner_toFiltration_cell d hip.le).le
  exact ⟨e, he, hz, (opposite_unique_of_cancelsOnSteps e.of_equiv2 (hz ▸ of_equiv2.symm) (he.eval_pairing_cancels _ admissibleMultiplicityFamilies)).symm⟩

theorem map_pushforward_eq_of_cancels (d : FiniteRankModel.DimensionPreservingMap M N) (hd : Filtration2.IsOpposite (d.toFiltration3 b) (d.toFiltration3 b')) {x : M.F}
    (hip : pairing2 (d.toFiltration3 x) (d.toFiltration3 b) ≤ pairing2 x b) (hx : Filtration2.CancelsOnSteps (d.toFiltration3 b) (d.toFiltration3 b') (d.toFiltration3 x)) :
    d.toFiltration3 (c.pushforward2.toFiltration3 x) = d.toFiltration3 x := by
  obtain ⟨e, he, hz, hz'⟩ := hc.pushforward2 hk d hd
  exact OppositeApproximation.map_pushforward_eq_of_cancels c d (hz ▸ hz' ▸ e.of_equiv2) ((hc.compatible_z_of_normalize_trunc hk).inner_toFiltration_cell d hip).le (hz ▸ hz' ▸ he.eval_pairing_cancels _ hx)

omit hk in
include h in
theorem fix_target_keys {G : Type} [Group G] (a : GroupAction2 G M) (g : G) (hb : a.toFiltration3 g b = b) (hb' : a.toFiltration3 g b' = b') :
    a.toFiltration3 g c.z = c.z ∧ a.toFiltration3 g c.z' = c.z' := by
  have hz : a.toFiltration3 g c.z = c.z := by
    conv_rhs => rw [hc.z, ← hb]
    rw [hc.z]
    exact congrArg (Filtration2.discretize 1 0 one_pos) ((isoTransfer_truncate _ _ _ _).trans (congrArg _ (isoTransfer_smul _ _ _ _)))
  have of_equiv2 : Filtration2.IsOpposite (a.toFiltration3 g c.z) (a.toFiltration3 g c.z') := (isoTransfer_equiv _ _).2 c.of_equiv2
  have admissibleMultiplicityFamilies : Filtration2.CancelsOnSteps (a.toFiltration3 g b) (a.toFiltration3 g b') (a.toFiltration3 g c.z') := (mapFiltration_cancelsOnSteps_iff _ _).2 (hc.admissibleMultiplicityFamilies h).2
  rw [hz] at of_equiv2
  rw [hb, hb'] at admissibleMultiplicityFamilies
  exact ⟨hz, opposite_unique_of_cancelsOnSteps c.of_equiv2 of_equiv2 (hc.eval_pairing_cancels _ admissibleMultiplicityFamilies)⟩
end RoundedOppositePair

end AuxiliaryTheory.PrimeCoordinates.OppositeApproximation
