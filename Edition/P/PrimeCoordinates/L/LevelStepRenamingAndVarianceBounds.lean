/- Reading edition
Transfers prime power approximations through renamings and derives eventual variance
estimates, level step norm bounds and the exact distance to the next level.
-/

module

public import P.PrimeCoordinates.H.HeightTransferPushforwardsAndBoxEstimates
import P.PrimeCoordinates.L.LogarithmicWindowsAndProjectiveWeights
import P.Auxiliary.F.FiltrationTruncationGeometry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
open MetricCone

theorem event_measure_le_add_of_imp_or {A B B' : SampleDomain → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : prob A ≤ prob B + prob B' :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | B' ω}) fun ω hω => h ω hω).trans (measureReal_union_le _ _)

theorem rename_inv_rename {Γ : Type} (g : RenamingGroup) (Z : SampleDomain → Γ) : rename2 g⁻¹ (rename2 g Z) = Z := by
  funext ω
  change Z (g.1.symm (g.1 ω)) = Z ω
  rw [Equiv.symm_apply_apply]

theorem uniform_linearCombo {m : ℕ} [NeZero m] {E₁ E₂ : SampleDomain → ZMod m} (h : Uniform2 (pair2 E₁ E₂)) (c : ℤ) : Uniform2 (linearCombo E₁ E₂ c) := by
  obtain ⟨h₁, -, hi⟩ := uniform_pair_iff.1 h
  exact (Indep.uniform_and_indep_fiberwise_equiv h₁ hi fun z => Equiv.addRight ((c : ZMod m) * z)).1

theorem approximation_rename_inv {s : Sc} {m : ℕ} [NeZero m] {E : SampleDomain → ZMod m} {V : SampleDomain → ℤ} {g : RenamingGroup} (h : PrimePowerApproximation s E (rename2 g V))
    (hV : Loc V) : PrimePowerApproximation s (rename2 g⁻¹ E) V := by
  simpa only [rename_inv_rename] using h.rename2 (hV.rename2 g) g⁻¹

theorem line_pair_approx_of_rename_error {s : Sc} (hFourLeJ : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : SampleDomain → ZMod m} {X Y : SampleDomain → ℤ} {g : RenamingGroup} {v : ℤ}
    (hE : Uniform2 (pair2 E₁ E₂)) (h : prob (fun ω => E₁ ω ≠ project2 _ X ω ∨ E₂ ω ≠ project2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : prob (fun ω => rename2 g (pair2 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    PrimePowerApproximation s (linearCombo E₁ E₂ v) (rename2 g X) ∧ PrimePowerApproximation s E₂ (rename2 g Y) := by
  have hJPos : 0 < s.J := by linarith
  have four : 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 :=
    calc 3 * s.J⁻¹ ^ 5 + s.J⁻¹ ^ 5 = 4 * s.J⁻¹ * s.J⁻¹ ^ 4 := by ring
      _ ≤ s.J * s.J⁻¹ * s.J⁻¹ ^ 4 := by gcongr
      _ = s.J⁻¹ ^ 4 := by rw [mul_inv_cancel₀ hJPos.ne', one_mul]
  have key : ∀ B : SampleDomain → Prop, (∀ ω, E₁ ω = project2 m X ω → E₂ ω = project2 m Y ω → rename2 g X ω = X ω + v * Y ω →
      rename2 g Y ω = Y ω → ¬ B ω) → prob B ≤ s.J⁻¹ ^ 4 := fun B hB => by
    refine (event_measure_le_add_of_imp_or fun ω hω => ?_).trans ((add_le_add h hg).trans four)
    by_contra hAgree
    simp only [not_or, not_not, Prod.ext_iff] at hAgree
    exact hB ω hAgree.1.1 hAgree.1.2 hAgree.2.1 hAgree.2.2 hω
  refine ⟨⟨uniform_linearCombo hE v, key _ fun ω h₁ h₂ h₃ _ => ?_⟩, (uniform_pair_iff.1 hE).2.1, key _ fun ω _ h₂ _ h₄ => ?_⟩
  · simp only [linearCombo, project2, h₁, h₂, h₃, not_not]
    push_cast
    rfl
  · simp only [project2, h₂, h₄, not_not]

theorem error_nonneg {C₀ : ℕ} {J ε : ℝ} {Q : PrimeInDyadicInterval C₀ J → Prop} (h : ForMostGoodPrimes ε Q) (hn : 0 < goodPrimeCount C₀ J) : 0 ≤ ε := by
  obtain ⟨b, hb, -⟩ := h
  exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hb) (by exact_mod_cast hn)

theorem norm_box_le_add {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y : X) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  simpa only [box_zero, norm2] using dist_box_le_add_dist x y 0 0

theorem abs_norm_sub_norm_le_dist {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) : |norm2 x - norm2 y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem dist_centered_eq_abs_first_moment {L : Type*} [CompleteValuedLattice L] (hm : mass2 L = 1) (y : Filtration2 L) : dist y.centerByFirstMoment y = |y.firstMoment| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), Filtration2.dist_sq_eq_centerByFirstMoment_add_firstMoment hm, Filtration2.centerByFirstMoment_idempotent hm, Filtration2.firstMoment_centerByFirstMoment hm]
  simp

structure WindowScaleBounds (η l : ℝ) : Prop where
  pos : 0 < η
  small : η < 1 / 4
  hLowerLe : η / 2 ≤ windowLogWidth η
  windowLogWidth_le : windowLogWidth η ≤ η
  scaled_bound_le : Real.exp (windowLogWidth η) ≤ 1 + η
  lamLower : l / 2 ≤ lo η l
  lo_le : lo η l ≤ l
  len : upperWindow η l - lo η l ≤ (1 + η) * lo η l * windowLogWidth η

theorem windowScaleBounds_of_lt_quarter {η l : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 0 ≤ l) : WindowScaleBounds η l := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  obtain ⟨h₁, h₂, h₃⟩ := WindowParams.windowLogWidth_bounds (p := 7) (η := η) (l := 2) ⟨le_rfl, h0, h4, le_rfl, by norm_num⟩
  have hlo : l / 2 ≤ lo η l := by unfold lo; nlinarith
  refine ⟨h0, h4, h₁, h₂, h₃, hlo, by unfold lo; nlinarith, ?_⟩
  have hw : 0 ≤ windowLogWidth η := by linarith
  have hhi : upperWindow η l = lo η l * Real.exp (windowLogWidth η) := by
    have : 0 < 1 - η / 4 := by linarith
    have h₀ := h0.le
    rw [windowLogWidth, Real.exp_log (by positivity), upperWindow, lo, mul_assoc, mul_div_cancel₀ _ this.ne']
  have hExpSubOneLe : Real.exp (windowLogWidth η) - 1 ≤ Real.exp (windowLogWidth η) * windowLogWidth η := by
    have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-windowLogWidth η)) (Real.exp_pos (windowLogWidth η)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  calc upperWindow η l - lo η l = lo η l * (Real.exp (windowLogWidth η) - 1) := by rw [hhi]; ring
    _ ≤ lo η l * ((1 + η) * windowLogWidth η) := by
        gcongr
        · linarith
        · exact hExpSubOneLe.trans (by gcongr)
    _ = _ := by ring

theorem eventually_windowScaleBounds : ∀ᶠ s : Sc in scaleFilter, WindowScaleBounds s.etaOfScale s.lam := by
  filter_upwards [eventually_le_log 3, eventually_le_lambda 0] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine windowScaleBounds_of_lt_quarter (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith

theorem eventually_sqrt_variance_bounds : ∀ᶠ s : Sc in scaleFilter, s.t⁻¹ / 2 ≤ √(windowLogWidth s.etaOfScale) ∧ √(windowLogWidth s.etaOfScale) ≤ s.t⁻¹ := by
  filter_upwards [eventually_windowScaleBounds, eventually_le_log 1] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.etaOfScale = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.windowLogWidth_le⟩⟩
  have := h.hLowerLe
  rw [e] at this ⊢
  nlinarith

theorem eventually_scaled_variance_bounds : ∀ᶠ s : Sc in scaleFilter, 0 ≤ (1 + 3 / √s.t) * lo s.etaOfScale s.lam * windowLogWidth s.etaOfScale ∧
    (1 + 3 / √s.t) * lo s.etaOfScale s.lam * windowLogWidth s.etaOfScale ≤ s.lam := by
  filter_upwards [eventually_windowScaleBounds, eventually_le_log 1, eventually_le_lambda 0] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.etaOfScale s.lam := by linarith [h.lamLower]
  have h₄ : 0 ≤ windowLogWidth s.etaOfScale := by linarith [h.hLowerLe, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.etaOfScale s.lam * windowLogWidth s.etaOfScale ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.windowLogWidth_le, h.small]
    _ = s.lam := by ring

section interpolated
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n j : ℕ} {lam η α : ℝ} (T : TowerConstants2 W n lam η)

theorem levelStep_one (j : ℕ) : T.interpolated j 1 = T.G (j + 1) := by
  funext E
  simp [TowerConstants2.interpolated, geodesicPoint]

theorem levelStep_symmetric (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : EquivariantPolarFamily (T.interpolated j α) := T.equivariant_polar_family_of_weights j hj α hα
theorem levelStep_le_partitionElement (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.interpolated j α) (partitionValue W) := T.weighted_family_le_of_le j hj α hα

theorem norm_levelStep_le (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ windowLogWidth η) {E} (hE : Uniform2 E) :
    norm2 (T.interpolated j α E) ≤ √(n * windowLogWidth η) := by
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.growth_geodesic_moments_and_bounds j hj α hα E hE).2.1.trans (by gcongr))

theorem norm_level_le (hj : j ≤ n) (hw : 0 ≤ windowLogWidth η) {E} (hE : Uniform2 E) : norm2 (T.G j E) ≤ √(n * windowLogWidth η) :=
  Real.le_sqrt_of_sq_le ((T.G_norm_sq_and_gaussian_moments j hj E hE).1.trans_le (by gcongr))

theorem dist_levelStep_next (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : Uniform2 E) :
    dist (T.interpolated j α E) (T.G (j + 1) E) = (1 - α) * √(windowLogWidth η) := by
  have h := congrArg (√·) (T.growth_geodesic_moments_and_bounds j hj α hα E hE).2.2
  have h₁ : 0 ≤ 1 - α := sub_nonneg.2 hα.2
  simpa only [TowerConstants2.interpolated, Real.sqrt_sq dist_nonneg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h₁] using h
end interpolated

end AuxiliaryTheory.PrimeCoordinates.LevelStepLifting
