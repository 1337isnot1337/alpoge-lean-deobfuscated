/- Reading edition
Compares the local pairing of a filtration with that of a base point via the pushforward
filtration, using truncation, discretization, translation and a Lipschitz bound in
distance.
-/

module
public import P.Auxiliary.G.GradedJetSpaceCellDecomposition
public import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
public import P.Auxiliary.F.FiltrationSupportAndDensity

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.GradedJet
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c : CellDecomposition M)

theorem orthogonal_pushforward (y : M.F) : Orthogonal2 c.z c.z' (c.pushforward2.toFiltration3 y) :=
  c.of_equiv2.compatible_iff_params_ok.1 fun a => by rw [FiniteRankModel.DimensionPreservingMap.toFiltration_step]; exact c.isCellSplit_cellClosure _

theorem cancelsOnSteps_pushforward_add (y : M.F) : Filtration2.CancelsOnSteps c.z c.z' (c.pushforward2.toFiltration3 y ⊞₂ c.z') :=
  c.of_equiv2.compatible_box (c.of_equiv2.compatible_iff_params_ok.2 (orthogonal_pushforward c y)) c.of_equiv2.compatible_right

theorem isIntegerStep_pushforward {y : M.F} {S : ℕ} (hy : IsIntegerStep y S) : IsIntegerStep (c.pushforward2.toFiltration3 y) S := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [FiniteRankModel.DimensionPreservingMap.toFiltration_step]
  · rw [← hy.1 a]
  · rw [hy.2.1]; exact c.pushforward2.graph_subgroup_top_eq Unit
  · rw [hy.2.2]; exact c.cellClosure_bot Unit

variable {n : ℕ} {N L : ℤ}

private theorem dim_inf_split_le {U : M.Sub Unit} (hU : Filtration2.IsCellSplit c.z c.z' U) :
    FiniteRankModel.size2 (M := M) (gradedMatrixAction 𝔟 g c ⊓ U) ≤ FiniteRankModel.size2 (M := M) (𝔟.gradedJetSpace g c ⊓ U) := by
  rw [← (swap c).dim_cellClosure Unit, gradedJetSpace_eq_graded_jetLead]
  refine FiniteRankModel.dim_mono (le_inf ((swap c).cellClosure_mono Unit inf_le_left) ?_)
  exact ((swap c).cellClosure_mono Unit inf_le_right).trans ((swap c).cellClosure_of_isCellSplit (compatibility_swap_iff.2 hU)).le

omit hg in
private theorem shiftedUnit_le_of_integer {y y' : M.F} {S S' : ℕ} (hy : IsIntegerStep y S) (hy' : IsIntegerStep y' S')
    {N' : ℤ} (h : N' + S + S' ≤ N) : joinShiftedUnit (intStep y) n N ≤ joinShiftedUnit (intStep y') n N' :=
  coefficient_window_mono fun i => by
    rcases le_or_gt (N' - i) (-S') with h' | h'
    · rw [intStep_eq_top_of_le_neg hy' h']; exact le_top
    · rw [intStep_eq_bot_of_lt hy (by omega)]; exact bot_le

include hg

private theorem dim_window_sub_succ (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    FiniteRankModel.size2 (filteredWindow 𝔟 (intStep c.z) g n N) - FiniteRankModel.size2 (filteredWindow 𝔟 (intStep c.z) g n (N + 1)) = 𝔟.growthRate := by
  have e : filteredWindow 𝔟 (intStep c.z) g n N ⊓ joinShiftedUnit (intStep c.z) n (N + 1) = filteredWindow 𝔟 (intStep c.z) g n (N + 1) := by
    rw [filteredWindow, filteredWindow, inf_assoc, inf_eq_right.2 (coefficient_window_succ_le (intStep_antitone _) n N)]
  rw [← e, ← dimension_lead (filtered_window_le_window 𝔟 _), lead_eq_stable_lead 𝔟 hg h₀ h₁, dimension_stable_lead 𝔟 hg]

private theorem dim_window_sub_add (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    FiniteRankModel.size2 (filteredWindow 𝔟 (intStep c.z) g n N) - FiniteRankModel.size2 (filteredWindow 𝔟 (intStep c.z) g n (N + D)) = D * 𝔟.growthRate := by
  induction D with
  | zero => simp
  | succ D ih =>
    push_cast at h₁ ⊢
    rw [← add_assoc]
    linarith [dim_window_sub_succ hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega), ih (by omega)]

private theorem dim_eq2 (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    FiniteRankModel.size2 (M := M) (filteredWindow 𝔟 (intStep y) g n L ⊓ joinShiftedUnit (intStep c.z) n N) -
        FiniteRankModel.size2 (M := M) (filteredWindow 𝔟 (intStep y) g n L ⊓ joinShiftedUnit (intStep c.z) n (N + 1)) ≤
      FiniteRankModel.size2 (M := M) (𝔟.gradedJetSpace g c ⊓ intStep (c.pushforward2.toFiltration3 y ⊞₂ c.z') (L - N)) := by
  have hY : filteredWindow 𝔟 (intStep y) g n L ⊓ joinShiftedUnit (intStep c.z) n N ≤ joinShiftedUnit (intStep c.z) n N := inf_le_right
  rw [← inf_eq_right.2 (coefficient_window_succ_le (intStep_antitone _) n N), ← inf_assoc, ← dimension_lead hY]
  refine (FiniteRankModel.dim_mono (le_inf ?_ ?_)).trans (dim_inf_split_le 𝔟 c (cancelsOnSteps_pushforward_add c y _))
  · rw [← lead_eq_stable_lead 𝔟 hg h₀ h₁]
    exact lead_mono (inf_le_inf_right _ inf_le_left)
  · refine SubmoduleModel.Sub.le_of_toSubmodule_le fun v hvMem => ?_
    obtain ⟨x, hx, rfl⟩ := (mem_lead_iff hY).1 hvMem
    have hy := mem_coefficient_window_iff.1 ((inf_le_left.trans (filtered_window_le_window 𝔟 (intStep y))) hx)
    have hz := mem_coefficient_window_iff.1 (hY hx)
    refine Submodule.sum_mem _ fun i _ => ?_
    have h := Filtration2.inf_step_le_box_step_add (c.pushforward2.toFiltration3 y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = ((L - N : ℤ) : ℝ) by push_cast; ring] at h
    exact SubmoduleModel.Sub.toSubmodule_mono h ⟨projection_mem_gradedSubobject (hy i) (hz i), projection_mem_opposite_intStep c _ _⟩

theorem localPairing_sub_le_of_integer {y : M.F} {S : ℕ} (hy : IsIntegerStep y S) :
    𝔟.localPairing g y - 𝔟.localPairing g c.z ≤ pairing2 (Filtration2.indicator2 (𝔟.gradedJetSpace g c)) (c.pushforward2.toFiltration3 y ⊞₂ c.z') := by
  set D := S + c.R + 1 with hD
  set T := D + c.R + 1 with hT
  set φ := 𝔟.gradedJetSpace g c
  set w := c.pushforward2.toFiltration3 y ⊞₂ c.z'
  have hw : IsIntegerStep w D := ((isIntegerStep_pushforward c hy).box c.boundedBy_dual).mono (by omega)
  have local_pairing_root_chart : ∀ {x : M.F} {P : ℕ}, IsIntegerStep x P → P ≤ T →
      𝔟.localPairing g x = FiniteRankModel.size2 (filteredWindow 𝔟 (intStep x) g (2 * T) T) - T * 𝔟.growthRate := fun hx hP => by
    rw [SaturatedFamily.localPairing_eq_truncated hg 𝔟 (hx.mono hP), SaturatedFamily.truncatedLocalPairing, support_eq_coefficient_window]; rfl
  rw [local_pairing_root_chart hy (by omega), local_pairing_root_chart c.int (by omega)]
  set f : ℕ → ℝ := fun k =>
    FiniteRankModel.size2 (M := M) (filteredWindow 𝔟 (intStep y) g (2 * T) T ⊓ joinShiftedUnit (intStep c.z) (2 * T) ((T : ℤ) - D + k))
  have hFZero : f 0 = FiniteRankModel.size2 (filteredWindow 𝔟 (intStep y) g (2 * T) T) := by
    simp only [f, Nat.cast_zero, add_zero, inf_eq_left.2 ((filtered_window_le_window 𝔟 (intStep y)).trans
      (shiftedUnit_le_of_integer hy c.int (N := T) (N' := T - D) (by omega)))]
  have hFTwoD : f (2 * D) = FiniteRankModel.size2 (filteredWindow 𝔟 (intStep c.z) g (2 * T) (T + D)) := by
    simp only [f, filteredWindow]
    rw [inf_assoc, show (T : ℤ) - D + ((2 * D : ℕ) : ℤ) = T + D by push_cast; ring,
      inf_eq_right.2 (shiftedUnit_le_of_integer c.int hy (by omega))]
  have hStepDiffLeDim : ∀ k ∈ Finset.range (2 * D),
      f k - f (k + 1) ≤ FiniteRankModel.size2 (M := M) (φ ⊓ w.step ((D : ℝ) - k)) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have h := dim_eq2 hg 𝔟 c (n := 2 * T) (N := (T : ℤ) - D + k) (L := T) y (by omega)
      (by push_cast; omega)
    simp only [f, Nat.cast_add, Nat.cast_one, ← add_assoc]
    rwa [intStep, show (((T : ℤ) - (T - D + k) : ℤ) : ℝ) = (D : ℝ) - k by push_cast; ring] at h
  have sum := Finset.sum_le_sum hStepDiffLeDim
  have hPhiAux := hw.inner_indicator_add_eq_step_sum φ
  rw [Finset.sum_range_sub', hFZero, hFTwoD] at sum
  rw [dim_gradedJetSpace hg] at hPhiAux
  linarith [dim_window_sub_add hg 𝔟 c (n := 2 * T) (N := T) (by omega) D (by push_cast; omega)]

open MeasureTheory Filter Topology

private theorem localPairing_sub_le_sqrt_mul_dist (y y' : M.F) : 𝔟.localPairing g y - 𝔟.localPairing g y' ≤ √𝔟.growthRate * dist y y' := by
  refine le_of_tendsto ((SaturatedFamily.tendsto_localPairing hg 𝔟 y).sub (SaturatedFamily.tendsto_localPairing hg 𝔟 y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  have ha : norm2 (Filtration2.indicator2 (𝔟.jets g q)) = √(q * 𝔟.growthRate) := by
    rw [← Real.sqrt_sq (normOf_nonneg _), Filtration2.norm_indicator_sq, FiniteRankModel.val_eq_dim, SaturatedFamily.val_jet 𝔟 hg]
  have hb : dist (shiftedJetFiltration y q) (shiftedJetFiltration y' q) = √q * dist y y' := by
    rw [← Real.sqrt_sq dist_nonneg, dist_shiftedJetFiltration_sq, Real.sqrt_mul hq'.le, Real.sqrt_sq dist_nonneg]
  have h := inner_sub_le_norm_mul_dist (Filtration2.indicator2 (𝔟.jets g q)) (shiftedJetFiltration y q) (shiftedJetFiltration y' q)
  rw [ha, hb, Real.sqrt_mul hq'.le, inner_comm, inner_comm (Filtration2.indicator2 _) (shiftedJetFiltration y' q), mul_mul_mul_comm,
    Real.mul_self_sqrt hq'.le] at h
  rw [div_sub_div_same, sub_sub_sub_cancel_right, div_le_iff₀ hq']
  linarith

private theorem localPairing_discretize_translate_monotone (x : M.F) :
    Monotone fun θ : ℝ => 𝔟.localPairing g ((x.translate2 θ).discretize 1 0 one_pos) :=
  fun θ θ' h => SaturatedFamily.localPairing_mono2 hg 𝔟 fun a => by
    simp only [Filtration2.step_discretize, Filtration2.step_translate]
    exact x.anti (by linarith)

omit hg in
private theorem toFiltration_discretize_translate_comm (x : M.F) (θ : ℝ) :
    c.pushforward2.toFiltration3 ((x.translate2 θ).discretize 1 0 one_pos) =
      ((c.pushforward2.toFiltration3 x).translate2 θ).discretize 1 0 one_pos := by
  ext a
  simp only [FiniteRankModel.DimensionPreservingMap.toFiltration_step, Filtration2.step_discretize, Filtration2.step_translate]

omit hg in
private theorem isIntegerStep_discretize_truncate (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsIntegerStep (((y.truncate2 A).translate2 θ).discretize 1 0 one_pos) (A + 1) := by
  have hA := Filtration2.truncate_supportedIn y A
  refine ⟨fun a => ?_, hA.low _ ?_, hA.high _ ?_⟩ <;> simp [Filtration2.step_discretize, Filtration2.step_translate]
  · linarith [hθ.1, Int.ceil_lt_add_one (-1 + -(A : ℝ))]
  · linarith [hθ.2, Int.le_ceil ((A : ℝ) + 1 + 1)]

private theorem gram_pushforward_add_eq (y : M.F) : pairing2 (Filtration2.indicator2 (𝔟.gradedJetSpace g c)) (c.pushforward2.toFiltration3 y ⊞₂ c.z') =
    (SaturatedFamily.const (𝔟.gradedJetSpace g c)).localPairing g (c.pushforward2.toFiltration3 y) + pairing2 (Filtration2.indicator2 (𝔟.gradedJetSpace g c)) c.z' := by
  rw [SaturatedFamily.localPairing_const hg]
  exact Orthogonal2.inner_box_left_of_compatible c.of_equiv2.symm (orthogonal_pushforward c y).symm (gradedJetSpace_cancels 𝔟 g c).symm

private theorem localPairing_truncate_sub_le (y : M.F) (A : ℕ) :
    𝔟.localPairing g (y.truncate2 A) - 𝔟.localPairing g c.z ≤
      pairing2 (Filtration2.indicator2 (𝔟.gradedJetSpace g c)) (c.pushforward2.toFiltration3 (y.truncate2 A) ⊞₂ c.z') := by
  have i₁ := (localPairing_discretize_translate_monotone hg 𝔟 (y.truncate2 A)).intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have i₂ := (localPairing_discretize_translate_monotone hg (SaturatedFamily.const (𝔟.gradedJetSpace g c)) (c.pushforward2.toFiltration3 (y.truncate2 A)))
    |>.intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have h := intervalIntegral.integral_mono_on zero_le_one (i₁.sub intervalIntegrable_const)
    (i₂.add (intervalIntegrable_const (c := pairing2 (Filtration2.indicator2 (𝔟.gradedJetSpace g c)) c.z'))) fun θ hθ => by
      rw [← toFiltration_discretize_translate_comm, ← gram_pushforward_add_eq hg 𝔟 c]
      exact localPairing_sub_le_of_integer hg 𝔟 c (isIntegerStep_discretize_truncate y A hθ)
  rw [intervalIntegral.integral_sub i₁ intervalIntegrable_const,
    intervalIntegral.integral_add i₂ intervalIntegrable_const, ← SaturatedFamily.localPairing_eq_integral_discretize hg,
    ← SaturatedFamily.localPairing_eq_integral_discretize hg] at h
  rw [gram_pushforward_add_eq hg 𝔟 c]
  simpa using h

theorem localPairing_sub_le_inner_gradedJet (y : M.F) :
    𝔟.localPairing g y - 𝔟.localPairing g c.z ≤ pairing2 (Filtration2.indicator2 (𝔟.gradedJetSpace g c)) (c.pushforward2.toFiltration3 y ⊞₂ c.z') := by
  set φ := 𝔟.gradedJetSpace g c
  set k := √𝔟.growthRate + norm2 (Filtration2.indicator2 φ)
  have bound : ∀ A : ℕ, 𝔟.localPairing g y - 𝔟.localPairing g c.z - pairing2 (Filtration2.indicator2 φ) (c.pushforward2.toFiltration3 y ⊞₂ c.z') ≤
      k * dist y (y.truncate2 A) := fun A => by
    have h₁ := localPairing_sub_le_sqrt_mul_dist hg 𝔟 y (y.truncate2 A)
    have h₂ := localPairing_truncate_sub_le hg 𝔟 c y A
    rw [gram_pushforward_add_eq hg 𝔟 c, SaturatedFamily.localPairing_const hg] at h₂ ⊢
    have h₃ := inner_sub_le_norm_mul_dist (Filtration2.indicator2 φ) (c.pushforward2.toFiltration3 (y.truncate2 A)) (c.pushforward2.toFiltration3 y)
    have h₄ := c.pushforward2.lipschitz_one_transfer.dist_le_mul (y.truncate2 A) y
    rw [NNReal.coe_one, one_mul, dist_comm (y.truncate2 A)] at h₄
    nlinarith [normOf_nonneg (Filtration2.indicator2 φ)]
  have lim := (Filtration2.tendsto_dist_truncate y).const_mul k
  rw [mul_zero] at lim
  exact sub_nonpos.1 (ge_of_tendsto' lim bound)

end LocalModels.GradedJet
end AuxiliaryTheory
