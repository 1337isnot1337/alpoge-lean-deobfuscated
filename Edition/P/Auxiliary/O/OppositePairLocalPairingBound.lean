/- Reading edition
When g.det ≠ 0, proves 𝔟.localPairing g y - 𝔟.localPairing g c.z ≤ pairing2 (indicator2
(𝔟.gradedJetSpace g c)) ((pushforward of y) ⊞₂ c.z') for saturated family 𝔟 and cell
decomposition c. Uses window counts for integer steps, averaging and continuity.
-/

module

public import P.Auxiliary.G.GradedJetsForOppositeFiltrations
public import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
public import P.Auxiliary.F.FiltrationApproximationAndMerging

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.OppositePair
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c : CellDecomposition M)

theorem innerCancels_pushforward (y : M.F) : PairingSumZero c.z c.z' (c.pushforward2.toFiltration3 y) := (c.isOpposite.compatible_iff_inner_add_eq_zero _).1 fun _ => c.isCellSplit_cellSplit _

theorem cancelsOnSteps_pushforward_add (y : M.F) : Filtration2.CancelsOnSteps c.z c.z' (c.pushforward2.toFiltration3 y ⊞₂ c.z') :=
  (c.isOpposite.compatible_iff_inner_add_eq_zero _).2 (PairingSumZero.box c.isOpposite (innerCancels_pushforward c y) (compatible_self_of_box_eq_zero (swap c).isOpposite).symm)

theorem isIntegerStep_pushforward {y : M.F} {S : ℕ} (hy : IsIntegerStep y S) : IsIntegerStep (c.pushforward2.toFiltration3 y) S :=
  ⟨fun a => congrArg (c.cellSplit Unit) (hy.1 a), (congrArg (c.cellSplit Unit) hy.2.1).trans (c.cellSplit_top _),
    (congrArg (c.cellSplit Unit) hy.2.2).trans (c.cellSplit_bot _)⟩

private theorem dim_inf_split_le {U : M.Sub Unit} (hU : Filtration2.IsCellSplit c.z c.z' U) :
    FiniteRankModel.relativeDimension (M := M) (stableLead 𝔟 g c ⊓ U) ≤ FiniteRankModel.relativeDimension (M := M) (𝔟.gradedJetSpace g c ⊓ U) := by
  rw [← (swap c).dim_cellSplit, gradedJetSpace_eq_graded_jetLead]
  refine FiniteRankModel.dim_mono (le_inf ((swap c).cellSplit_mono _ inf_le_left) ?_)
  exact ((swap c).cellSplit_mono _ inf_le_right).trans ((swap c).cellSplit_of_isCellSplit (compatibility_swap_iff.2 hU)).le

variable {n : ℕ} {N L : ℤ}
include hg

private theorem dim_window_sub_succ (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    FiniteRankModel.relativeDimension (filteredWindow 𝔟 (intStep c.z) g n N) - FiniteRankModel.relativeDimension (filteredWindow 𝔟 (intStep c.z) g n (N + 1)) = 𝔟.growthRate := by
  rw [← dimension_stable_lead 𝔟 hg c, ← lead_eq_stable_lead 𝔟 hg h₀ h₁, dimension_lead (filtered_window_le_window _ _), filteredWindow, inf_assoc,
    inf_eq_right.2 (coefficient_window_succ_le (intStep_antitone _) _ _), filteredWindow]

private theorem dim_window_sub_add (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    FiniteRankModel.relativeDimension (filteredWindow 𝔟 (intStep c.z) g n N) - FiniteRankModel.relativeDimension (filteredWindow 𝔟 (intStep c.z) g n (N + D)) = D * 𝔟.growthRate := by
  induction D with
  | zero => simp
  | succ D ih =>
    have := dim_window_sub_succ hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega)
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc]
    linarith [ih (by omega)]

private theorem dim_sub_succ_le_gradedJet (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    FiniteRankModel.relativeDimension (M := M) (filteredWindow 𝔟 (intStep y) g n L ⊓ coefficientWindow (intStep c.z) n N) -
        FiniteRankModel.relativeDimension (M := M) (filteredWindow 𝔟 (intStep y) g n L ⊓ coefficientWindow (intStep c.z) n (N + 1)) ≤
      FiniteRankModel.relativeDimension (M := M) (𝔟.gradedJetSpace g c ⊓ intStep (c.pushforward2.toFiltration3 y ⊞₂ c.z') (L - N)) := by
  have hInfRight := dimension_lead (S := filteredWindow 𝔟 (intStep y) g n L ⊓ coefficientWindow (intStep c.z) n N) inf_le_right
  rw [inf_assoc, inf_eq_right.2 (coefficient_window_succ_le (intStep_antitone _) _ _)] at hInfRight
  rw [← hInfRight]
  refine (FiniteRankModel.dim_mono (le_inf ?_ ?_)).trans (dim_inf_split_le 𝔟 c (cancelsOnSteps_pushforward_add c y _))
  · exact (lead_mono (inf_le_inf_right _ inf_le_left)).trans (lead_eq_stable_lead 𝔟 hg h₀ h₁).le
  · refine le_of_toSubmodule_le fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := (mem_lead_iff inf_le_right).1 hw
    refine Submodule.sum_mem _ fun i _ => ?_
    have box := Filtration2.inf_step_le_box_step_add (c.pushforward2.toFiltration3 y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = (L - N : ℤ) by push_cast; ring] at box
    exact toSubmodule_mono box (mem_inf_toSubmodule.2 ⟨projection_mem_gradedSubobject (mem_coefficient_window_iff.1 hx.1.2 i) (mem_coefficient_window_iff.1 hx.2 i), projection_mem_opposite_intStep c _ _⟩)

omit hg in
private theorem coefficientWindow_le_of_integer {y y' : M.F} {S S' : ℕ} (hy : IsIntegerStep y S) (hy' : IsIntegerStep y' S') {N' : ℤ}
    (h : N' + S + S' ≤ N) : coefficientWindow (intStep y) n N ≤ coefficientWindow (intStep y') n N' := coefficient_window_mono fun i => by
  rcases lt_or_ge (S : ℤ) (N - i) with hi | hi
  · rw [intStep_eq_bot_of_lt hy hi]; exact bot_le
  · rw [intStep_eq_top_of_le_neg hy' (by omega)]; exact le_top

theorem localPairing_sub_le_of_integer {y : M.F} {S : ℕ} (hy : IsIntegerStep y S) :
    𝔟.localPairing g y - 𝔟.localPairing g c.z ≤ pairing2 (Filtration2.indicator2 (𝔟.gradedJetSpace g c)) (c.pushforward2.toFiltration3 y ⊞₂ c.z') := by
  obtain ⟨D, hD⟩ : ∃ D, D = S + c.R := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = D + c.R + 1 := ⟨_, rfl⟩
  let F : ℕ → ℝ := fun i => FiniteRankModel.relativeDimension (M := M) (filteredWindow 𝔟 (intStep y) g (2 * L) L ⊓ coefficientWindow (intStep c.z) (2 * L) (L - D + i))
  have first : F 0 = FiniteRankModel.relativeDimension (filteredWindow 𝔟 (intStep y) g (2 * L) L) :=
    congrArg FiniteRankModel.relativeDimension (inf_eq_left.2 ((filtered_window_le_window _ _).trans (coefficientWindow_le_of_integer hy c.int (by omega))))
  have last : F (2 * D) = FiniteRankModel.relativeDimension (filteredWindow 𝔟 (intStep c.z) g (2 * L) (L + D)) := by
    simp only [F, show (L : ℤ) - D + (2 * D : ℕ) = L + D by omega, filteredWindow]
    rw [inf_assoc, inf_eq_right.2 (coefficientWindow_le_of_integer c.int hy (by omega))]
  have hTelescopeLe : F 0 - F (2 * D) ≤ ∑ i ∈ Finset.range (2 * D),
      FiniteRankModel.relativeDimension (M := M) (𝔟.gradedJetSpace g c ⊓ (c.pushforward2.toFiltration3 y ⊞₂ c.z').step (D - i)) := by
    rw [← Finset.sum_range_sub']
    refine Finset.sum_le_sum fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [step_eq_intStep _ (m := L - (L - D + i)) (by push_cast; ring)]
    simp only [F, Nat.cast_succ, ← add_assoc]
    exact dim_sub_succ_le_gradedJet hg 𝔟 c y (by omega) (by omega)
  have steps := dim_window_sub_add hg 𝔟 c (n := 2 * L) (N := L) (by omega) D (by omega)
  have total := IsIntegerStep.inner_indicator_add_eq_step_sum (hD ▸ (isIntegerStep_pushforward c hy).box c.boundedBy_dual) (𝔟.gradedJetSpace g c)
  rw [dim_gradedJetSpace hg] at total
  rw [𝔟.localPairing_eq_truncated hg (hy.mono (R' := L) (by omega)), 𝔟.localPairing_eq_truncated hg (c.int.mono (R' := L) (by omega)),
    SaturatedFamily.truncatedLocalPairing, SaturatedFamily.truncatedLocalPairing, jetStepSpace_eq_coefficient_window, jetStepSpace_eq_coefficient_window]
  simp only [filteredWindow] at first last steps
  linarith

open MeasureTheory Filter Topology

private theorem localPairing_sub_le_sqrt_mul_dist (y y' : M.F) : 𝔟.localPairing g y - 𝔟.localPairing g y' ≤ √𝔟.growthRate * dist y y' := by
  have hr : 0 ≤ 𝔟.growthRate := dimension_stable_lead 𝔟 hg ⟨0, 0, 0, box_zero 0, IsIntegerStep.zero_filtration⟩ ▸ FiniteRankModel.dim_nonneg _
  refine le_of_tendsto ((𝔟.tendsto_localPairing hg y).sub (𝔟.tendsto_localPairing hg y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have e : norm2 (Filtration2.indicator2 (𝔟.jets g q)) * dist (shiftedJetFiltration y q) (shiftedJetFiltration y' q) = √𝔟.growthRate * dist y y' * q := by
    refine (sq_eq_sq₀ (mul_nonneg (normOf_nonneg _) dist_nonneg) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, Filtration2.norm_indicator_sq, FiniteRankModel.val_eq_dim, 𝔟.val_jet hg, dist_shiftedJetFiltration_sq, Real.sq_sqrt hr]
    ring
  rw [← sub_div, sub_sub_sub_cancel_right, div_le_iff₀ (Nat.cast_pos.2 hq), ← e, inner_comm, inner_comm (shiftedJetFiltration y' q)]
  exact inner_sub_le_norm_mul_dist _ _ _

private theorem continuous_localPairing : Continuous (𝔟.localPairing g) :=
  (LipschitzWith.of_le_add_mul' √𝔟.growthRate fun y y' => sub_le_iff_le_add'.1 (localPairing_sub_le_sqrt_mul_dist hg 𝔟 y y')).continuous

private theorem intervalIntegrable_localPairing_translate (x : M.F) :
    IntervalIntegrable (fun θ : ℝ => 𝔟.localPairing g ((x.translate2 θ).discretize 1 0 one_pos)) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ h => 𝔟.localPairing_mono2 hg fun _ => x.anti (sub_le_sub_left h _)

omit hg in
private theorem isIntegerStep_discretize_truncate (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsIntegerStep (((y.truncate2 A).translate2 θ).discretize 1 0 one_pos) (A + 1) := by
  have step : ∀ m : ℤ, (((y.truncate2 A).translate2 θ).discretize 1 0 one_pos).step m = (y.truncate2 A).step (m - θ) := by simp
  refine ⟨fun a => by simp, ?_, ?_⟩
  · rw [show -((A + 1 : ℕ) : ℝ) = (-(A + 1) : ℤ) by simp, step, Filtration2.step_truncate, ite_eq_left]
    push_cast
    linarith [hθ.1]
  · rw [show ((A + 1 : ℕ) : ℝ) + 1 = (A + 2 : ℤ) by push_cast; ring, step, Filtration2.step_truncate, ite_eq_right,
      ite_eq_right] <;> push_cast <;> linarith [hθ.2, (Nat.cast_nonneg A : (0 : ℝ) ≤ A)]

private theorem gram_pushforward_add_eq (y : M.F) : pairing2 (Filtration2.indicator2 (𝔟.gradedJetSpace g c)) (c.pushforward2.toFiltration3 y ⊞₂ c.z') =
    (SaturatedFamily.const (𝔟.gradedJetSpace g c)).localPairing g (c.pushforward2.toFiltration3 y) + pairing2 (Filtration2.indicator2 (𝔟.gradedJetSpace g c)) c.z' := by
  rw [SaturatedFamily.localPairing_const hg]
  exact PairingSumZero.inner_box_right_of_pairingSumZero (swap c).isOpposite (innerCancels_pushforward c y).symm (PairingSumZero.symm (isCellSplit_gradedJetSpace 𝔟 g c))

private theorem localPairing_truncate_sub_le (y : M.F) (A : ℕ) :
    𝔟.localPairing g (y.truncate2 A) - 𝔟.localPairing g c.z ≤ pairing2 (Filtration2.indicator2 (𝔟.gradedJetSpace g c)) (c.pushforward2.toFiltration3 (y.truncate2 A) ⊞₂ c.z') := by
  have int := intervalIntegrable_localPairing_translate hg (SaturatedFamily.const (𝔟.gradedJetSpace g c)) (c.pushforward2.toFiltration3 (y.truncate2 A))
  have mean := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_localPairing_translate hg 𝔟 (y.truncate2 A))
    (int.add (intervalIntegrable_const (c := pairing2 (Filtration2.indicator2 (𝔟.gradedJetSpace g c)) c.z' + 𝔟.localPairing g c.z))) fun θ hθ => by
      have := localPairing_sub_le_of_integer hg 𝔟 c (isIntegerStep_discretize_truncate y A hθ)
      rw [gram_pushforward_add_eq hg, sub_le_iff_le_add, add_assoc] at this
      exact this
  rw [intervalIntegral.integral_add int intervalIntegrable_const, ← SaturatedFamily.localPairing_eq_integral_discretize hg,
    ← SaturatedFamily.localPairing_eq_integral_discretize hg, intervalIntegral.integral_const, sub_zero, one_smul] at mean
  rw [gram_pushforward_add_eq hg]
  linarith

theorem localPairing_sub_le_inner_gradedJet (y : M.F) :
    𝔟.localPairing g y - 𝔟.localPairing g c.z ≤ pairing2 (Filtration2.indicator2 (𝔟.gradedJetSpace g c)) (c.pushforward2.toFiltration3 y ⊞₂ c.z') := by
  have lim : Tendsto (fun A : ℕ => y.truncate2 A) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm y] using Filtration2.tendsto_dist_truncate y)
  have hCont : Continuous c.pushforward2.toFiltration3 :=
    (Filtration2.lipschitz_map _ (c.pushforward2.rank_split_eq Unit) (c.pushforward2.split_top Unit)).continuous
  have right : Continuous fun y => pairing2 (Filtration2.indicator2 (𝔟.gradedJetSpace g c)) (c.pushforward2.toFiltration3 y ⊞₂ c.z') :=
    continuous_inner2.comp (continuous_const.prodMk (continuous_box.comp (hCont.prodMk continuous_const)))
  exact le_of_tendsto_of_tendsto' ((((continuous_localPairing hg 𝔟).tendsto y).comp lim).sub_const _)
    ((right.tendsto y).comp lim) (localPairing_truncate_sub_le hg 𝔟 c y)

end LocalModels.OppositePair
end AuxiliaryTheory
