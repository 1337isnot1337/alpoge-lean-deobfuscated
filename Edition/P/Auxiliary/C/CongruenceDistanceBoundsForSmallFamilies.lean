/- Reading edition
Combines single-variable and paired distance estimates for approximate congruences modulo
Pʳ to bound scaled cone images of families with at most two coordinates.
-/

module

public import P.Auxiliary.O.OrthogonalChainShiftStability
import P.Auxiliary.A.AuxiliarySummandsInConeDistanceBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open GrowthScale AuxiliarySummandComparison

private theorem single_error_nonneg (n r : ℕ) : 0 ≤ firstErrorBound n r := Real.sqrt_nonneg _

private theorem single_error_mul_sq (n : ℕ) {r : ℕ} (hr : 0 < r) : (firstErrorBound n r * r) ^ 2 = 32 * n * r + 64 * n ^ 2 := by
  have : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [mul_pow, firstErrorBound, Real.sq_sqrt (by positivity)]
  field_simp

private theorem single_error_le_family_error (n r : ℕ) : firstErrorBound n r ≤ secondErrorBound n r := by
  have h0 := single_error_nonneg n r
  have h : firstErrorBound n r ≤ √(8 * firstErrorBound n r + 4 * firstErrorBound n r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [secondErrorBound]
  linarith

namespace HeightModel
variable {R : GrowthScale} (W : HeightModel R)

private theorem dimension_mul_kappa_nonneg : 0 ≤ W.topGram := mul_nonneg R.n.cast_nonneg W.growth.le

theorem dist_sq_le_of_linear_relation {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {𝔖} (hc : W.DefectFreeFamilies 𝔭 𝔖) {r z} (hl : W.ForwardChain 𝔭 𝔖 r z) {X L Y V : IntegerProcess}
    {hXAux levelProfile} (hX : R.BoxLaw X hXAux) (hL : R.BoxLaw L levelProfile) (hX' : hXAux ∈ 𝔖) (hL' : levelProfile ∈ 𝔖) (hY : ∀ i, Loc (Y i))
    {β : IntegerSequence} (hβ : R.ExpBounded β) (hBetaEventuallyNeZero : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (hLBound8 : R.ApproxEqualProcesses L (β • X + (𝔭.convolveMatrix ^ r) • Y)) (hb : R.ImportedBelow Y fun i => Real.exp (z r i) / R.J i)
    (hEventually17 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (hXAux i) ≤ Real.exp (z 0 i))
    (hV : R.BoxLaw V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y i ω)) pairConsistencyIndicator) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.topGram + 8 * r * W.lexKey 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have d : LinearComparisonData R 𝔭 r z X L Y hXAux levelProfile β := ⟨hX, hL, hY, hβ, hBetaEventuallyNeZero, hLBound8, hb, hEventually17⟩
  have hi' : R.ApproxIndependent V ![X, L, Y] := approx_indep_of_indepFun (hV.1 ()) d.compare_of_coordinate_dependence fun i => by
    convert (hi i).comp (ψ := fun c : ℤ × ℤ × ℤ => ![c.1, c.2.1, c.2.2]) measurable_id Measurable.of_discrete using 1
    · rfl
    · funext ω α
      fin_cases α <;> rfl
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.topGram + 8 * r * W.lexKey 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
    have := W.dimension_mul_kappa_nonneg
    have := W.defect_nonneg hWithinBounds3 (W.ζ 1 V) (W.ζ r (V + β • X))
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (dist_le_of_auxiliary_sum_bound W hWithinBounds3 hc hX hL hX' hL' hY (hV.2.1 ()) (hl.1 0 r.zero_le).1 r
    fun V' hV' hi'' => Real.le_sqrt_of_sq_le ?_)
  rw [← lex_key_independent_of_auxiliary W hWithinBounds3 (X := X) (box_pair_of_indep_family hV d.compare_of_coordinate_dependence hi' 0 hX) (box_pair_of_indep_family hV' d.compare_of_coordinate_dependence hi'' 0 hX)
    (d.box_and_indep_add_smul hV hi').1]
  exact d.exists_power_series_correction W hWithinBounds3 hc hl hV' hi''

def TowerConstants2 (R : GrowthScale) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem TowerConstants2.mem4 {𝔖} {z : ℕ → ℝ} (h : TowerConstants2 R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0

private theorem tower_of_log_shift_closure {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) (hg : W.Good 𝔖 P)
    {z} (hz : TowerConstants2 R 𝔖 z) (hs : R.AdmissibleLogWidth z) (r : ℕ) :
    W.ForwardChain (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * chainIndex R i := by
  refine ⟨fun α _ => ⟨hz _, scale_add_nat_mul_shift hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * chainIndex R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * chainIndex R i) := by
    filter_upwards [tendsto_scale_atTop.eventually_ge_atTop 1] with i hIndexJ
    rw [← exp_scale_shift hIndexJ, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, tendsto_scale_atTop.eventually_ge_atTop 1] with i hi hPi hIndexJ
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.mem_coefficient_window_iff hPi hIndexJ).2.2.2
  calc R.J i * ((Place2.fin P).convolveMatrix i : ℝ) = R.J i * P i := by simp [Place2.convolveMatrix]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ hIndexJ two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring

private theorem eventually_exp_le_exp_shift (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * chainIndex R i) := by
  filter_upwards [tendsto_scale_atTop.eventually_ge_atTop 1] with i hIndexJ
  rw [Real.exp_add, Real.exp_nat_mul, exp_scale_shift hIndexJ, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (one_le_scale_shift_factor hIndexJ) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ hIndexJ two_ne_zero, one_le_initial_power hIndexJ]

theorem dist_le_of_approx_congruence {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) (hg : W.Good 𝔖 P) {z}
    (hz : TowerConstants2 R 𝔖 z) {X X₂ : IntegerProcess} (h : R.BoxLaw X z) (h₂ : R.BoxLaw X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.CompatibleOrder (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ firstErrorBound R.n r * r * √W.topGram := by
  have hl := W.tower_of_log_shift_closure hP hg hz (h.2.1 ()) r
  set Q : ℕ → ℕ := fun i => P i ^ r
  have hLocAux := loc_difference_quotient Q (h.1 ()) (h₂.1 ())
  have l : ∀ α i, Loc (![X, X₂, differenceQuotient Q X X₂] α i) := fun α i => by
    fin_cases α
    exacts [h.1 () i, h₂.1 () i, hLocAux i]
  obtain ⟨V, hV, hi⟩ := remove_basic_tensor l (hl.1 0 r.zero_le).2
  have hEventually17 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z i) ≤ Real.exp (z i + (r + 1 - 0 : ℕ) * chainIndex R i) := by
    filter_upwards [eventually_exp_le_exp_shift (R := R) z (k := r + 1 - 0) (by omega), ModularEquidistribution.eventually_J_pos] with i hi hIndexJ
    linarith [mul_pos hIndexJ (Real.exp_pos (z i))]
  have d : LinearComparisonData R (.fin P) r (fun α i => z i + (r + 1 - α : ℕ) * chainIndex R i) X X₂ (differenceQuotient Q X X₂) z z 1 := by
    refine ⟨h, h₂, hLocAux, exponential_bound_const 1, Eventually.of_forall fun _ => one_ne_zero, ?_, difference_quotient_imported_below Q h h₂ ?_, ?_⟩
    · have e : (Place2.fin P).convolveMatrix ^ r = constantLift Q := funext fun i => by simp [Place2.convolveMatrix, Q]
      rw [one_smul, e]
      exact approx_eq_add_mul_quotient hc
    · filter_upwards [eventually_exp_le_exp_shift (R := R) z (k := r + 1 - r) (by omega), ModularEquidistribution.eventually_J_pos] with i hi hIndexJ
      rw [le_div_iff₀ hIndexJ]
      linarith
    · simpa using hEventually17
  have hMain := W.dist_sq_le_of_linear_relation (withinBounds_fin_of_eventually hP) hg.1 hl h h₂ hz.mem4 hz.mem4 hLocAux d.exp d.ne d.form d.below d.hundred_le_lam hV fun i =>
    (hi i).comp (ψ := fun x : Fin 3 → ℤ => (x 0, x 1, x 2)) measurable_id Measurable.of_discrete
  have hi' : R.ApproxIndependent V ![X, X₂, differenceQuotient Q X X₂] := approx_indep_of_indepFun (hV.1 ()) l hi
  have hRel : R.JointBoxLaw ![V, X] _ := box_pair_of_indep_family hV l hi' 0 h
  have weightedColumnBlocks : StructuralData R ![V + (1 : IntegerSequence) • X, V] :=
    graded_pair_add_smul (.of_joint_box_law (box_family_pair_swap hRel)) d.exp d.ne (d.box_and_indep_add_smul hV hi').1
  rw [one_smul] at weightedColumnBlocks hMain
  have clean : W.DefectVanishesOn (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ hRel (Fin.forall_fin_two.2 ⟨(hl.1 0 r.zero_le).1, hz.mem4⟩) hEventually17
  have hcd : W.lexKey (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := clean _ (zeta_mem_range_K W weightedColumnBlocks r 0) _ (zeta_mem_range_K W weightedColumnBlocks 1 1)
  rw [hcd, mul_zero, add_zero, ← single_error_mul_sq R.n hr, ← Real.sq_sqrt W.dimension_mul_kappa_nonneg, ← mul_pow] at hMain
  exact (pow_le_pow_iff_left₀ dist_nonneg
    (mul_nonneg (mul_nonneg (single_error_nonneg _ _) r.cast_nonneg) (Real.sqrt_nonneg _)) two_ne_zero).1 hMain

private theorem box_dist_le_of_left_congruence {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) (hg : W.Good 𝔖 P) {x y}
    (hx : TowerConstants2 R 𝔖 x) (hy : TowerConstants2 R 𝔖 y) {X X' Y : IntegerProcess} (h : R.JointBoxLaw ![X, Y] ![x, y])
    (h' : R.JointBoxLaw ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.CompatibleOrder (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * firstErrorBound R.n r + 4 * firstErrorBound R.n r ^ 2) * r * √W.topGram := by
  have weightedColumnBlocks := StructuralData.of_joint_box_law h
  have p : pairing2 (W.ζ r X) (W.ζ r Y) = 0 := gram_zeta_eq_zero_of_ne W weightedColumnBlocks zero_ne_one r r
  have p' : pairing2 (W.ζ r X') (W.ζ r Y) = 0 := gram_zeta_eq_zero_of_ne W (.of_joint_box_law h') zero_ne_one r r
  have hcd : W.lexKey (.fin P) (W.ζ r Y) (W.ζ r X) = 0 :=
    hg.1 _ _ h (Fin.forall_fin_two.2 ⟨hx.mem4, hy.mem4⟩) _ (zeta_mem_range_K W weightedColumnBlocks r 0) _ (zeta_mem_range_K W weightedColumnBlocks r 1)
  have h4 := dist_sq_add_common_le W (withinBounds_fin_of_eventually hP) (p.trans p'.symm).le (W.dist_le_of_approx_congruence hP hg hx (h.coordinate2 0) (h'.coordinate2 0) hr hc)
  rw [hcd, show norm2 (W.ζ r Y) = _ from W.norm_zeta (h.coordinate2 1) r, NNReal.coe_natCast] at h4
  have h0 := single_error_nonneg R.n r
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 (h4.trans_eq ?_)
  rw [mul_assoc √_, mul_pow √_, Real.sq_sqrt (by positivity)]
  ring

private theorem box_dist_le_of_two_congruences {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) (hg : W.Good 𝔖 P) {x y}
    (hx : TowerConstants2 R 𝔖 x) (hy : TowerConstants2 R 𝔖 y) {X Y X₂ Y₂ : IntegerProcess} (h : R.JointBoxLaw ![X, Y] ![x, y])
    (h₂ : R.JointBoxLaw ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.CompatibleOrder (fun i => P i ^ r) X X₂)
    (hY : R.CompatibleOrder (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ secondErrorBound R.n r * r * √W.topGram := by
  obtain ⟨X₃, c₁, c₂, e₁, e₂⟩ := exists_common_congruent_coordinate h h₂ _ (eventually_prime_pow_exp_bounds hP (h.2.1 0) r) hX
  have s₁ := W.box_dist_le_of_left_congruence hP hg hx hy h c₁ hr e₁
  have s₂ := W.box_dist_le_of_left_congruence hP hg hy hx (box_family_pair_swap c₁) (box_family_pair_swap c₂) hr hY
  have s₃ := W.box_dist_le_of_left_congruence hP hg hx hy c₂ h₂ hr e₂
  rw [GramCone.box_comm (W.ζ r Y), GramCone.box_comm (W.ζ r Y₂)] at s₂
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three s₁ s₂ s₃).trans_eq ?_)
  rw [secondErrorBound]
  ring

theorem scaled_K_dist_le_of_card_le_two {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) (hg : W.Good 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, TowerConstants2 R 𝔖 (z α) ∧ 0 < R.budget (z α))
    {Z Z₂ : σ → IntegerProcess} (h : R.JointBoxLaw Z z) (h₂ : R.JointBoxLaw Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.CompatibleOrder (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ secondErrorBound R.n r * r * √W.topGram := by
  have scale : ∀ {Z : σ → IntegerProcess}, StructuralData R Z →
      (r : ℝ≥0) • W.K Z (fun p => top R.n 1 p.2) = W.K Z fun p => top R.n r p.2 := fun hDataZ => by
    rw [← W.combination_smul hDataZ]
    exact congrArg (W.K _) (funext fun p => by simp [top])
  have weightedColumnBlocks := StructuralData.of_joint_box_law h
  have hGradedTwo := StructuralData.of_joint_box_law h₂
  rw [scale weightedColumnBlocks, scale hGradedTwo]
  have hcases : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2 := by omega
  rcases hcases with hk | hk | hk
  · have := Fintype.card_eq_zero_iff.1 hk
    rw [Subsingleton.elim Z₂ Z, dist_self]
    exact mul_nonneg (mul_nonneg ((single_error_nonneg _ _).trans (single_error_le_family_error _ _)) r.cast_nonneg) (Real.sqrt_nonneg _)
  · let e : Unit ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    rw [← W.combination_reindex_equiv weightedColumnBlocks e, ← W.combination_reindex_equiv hGradedTwo e]
    refine (W.dist_le_of_approx_congruence hP hg (hz (e ())).1 (h.coordinate2 _) (h₂.coordinate2 _) hr (hc _)).trans ?_
    gcongr
    exact single_error_le_family_error _ _
  · let e : Fin 2 ≃ σ := Fintype.equivOfCardEq (by simp [hk])
    have pair : ∀ {β : Type} (f : σ → β), f ∘ e = ![f (e 0), f (e 1)] := fun f =>
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    have c : R.JointBoxLaw (Z ∘ e) (z ∘ e) := h.comp e.toEmbedding
    have c₂ : R.JointBoxLaw (Z₂ ∘ e) (z ∘ e) := h₂.comp e.toEmbedding
    rw [← W.combination_reindex_equiv weightedColumnBlocks e, ← W.combination_reindex_equiv hGradedTwo e]
    rw [pair, pair] at c c₂
    rw [pair, pair, K_pair_top_eq_zeta_sum W (.of_joint_box_law c), K_pair_top_eq_zeta_sum W (.of_joint_box_law c₂)]
    exact W.box_dist_le_of_two_congruences hP hg (hz _).1 (hz _).1 c c₂ hr (hc _) (hc _)
end HeightModel
theorem tendsto_family_error_zero (n : ℕ) : Tendsto (secondErrorBound n) atTop (𝓝 0) := by
  have inner : Tendsto (fun r : ℕ => (32 * n / r + 64 * n ^ 2 / r ^ 2 : ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (32 * n : ℝ)).add
      (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  have h : Tendsto (firstErrorBound n) atTop (𝓝 0) := by
    unfold firstErrorBound
    simpa using inner.sqrt
  unfold secondErrorBound
  simpa using ((h.const_mul 8).add ((h.pow 2).const_mul 4)).sqrt.const_mul 3

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
