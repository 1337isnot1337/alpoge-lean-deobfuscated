/- Reading edition
Collects union bounds, inverse renaming lemmas, eventual validity of scale-window
inequalities, and norm and distance bounds for interpolations between consecutive level
terms.
-/

module

public import P.AuxiliaryBounds.G.GoodApproximationTransferLemmas
import P.AuxiliaryBounds.L.LogWindowEnergyDecomposition
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (ForMostGoodPrimes)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Branch2
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone

theorem event_measure_le_add_of_imp_or {A B B' : SampleDomain → Prop} (h : ∀ ω, A ω → B ω ∨ B' ω) : prob A ≤ prob B + prob B' := by
  calc prob A ≤ prob fun ω => B ω ∨ B' ω := measureReal_mono fun ω hω => h ω hω
    _ ≤ prob B + prob B' := measureReal_union_le _ _

theorem rename_inv_rename {Γ : Type} (g : RenamingGroup) (Z : SampleDomain → Γ) : rename2 g⁻¹ (rename2 g Z) = Z := by
  funext ω; simp [rename2, Equiv.Perm.inv_def]

theorem nondegenerate_line_point_pair {m : ℕ} [NeZero m] {E₁ E₂ : SampleDomain → ZMod m} (h : Uniform2 (pair2 E₁ E₂)) (c : ℤ) :
    Uniform2 (scaledCombination E₁ E₂ c) := by
  let e : ZMod m × ZMod m ≃ ZMod m × ZMod m := ⟨fun x => (x.1 + c * x.2, x.2),
    fun x => (x.1 - c * x.2, x.2), fun x => by simp, fun x => by simp⟩
  exact (nondegenerate_pair_iff.1 (h.comp (uniform_fibers_equiv e) : Uniform2 (pair2 (scaledCombination E₁ E₂ c) E₂))).1

theorem prime_power_approx_rename_inv {s : Sc} {m : ℕ} [NeZero m] {E : SampleDomain → ZMod m} {V : SampleDomain → ℤ} {g : RenamingGroup}
    (h : PrimePowerApproximation s E (rename2 g V)) (hV : Loc V) : PrimePowerApproximation s (rename2 g⁻¹ E) V := by
  simpa [rename_inv_rename] using h.rename2 (hV.rename2 g) g⁻¹

theorem prime_power_approx_linear_combo_and_rename {s : Sc} (hIndexJ : 4 ≤ s.J) {m : ℕ} [NeZero m] {E₁ E₂ : SampleDomain → ZMod m} {X Y : SampleDomain → ℤ}
    {g : RenamingGroup} {v : ℤ} (hE : Uniform2 (pair2 E₁ E₂))
    (h : prob (fun ω => E₁ ω ≠ project2 _ X ω ∨ E₂ ω ≠ project2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5)
    (hg : prob (fun ω => rename2 g (pair2 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) :
    PrimePowerApproximation s (scaledCombination E₁ E₂ v) (rename2 g X) ∧ PrimePowerApproximation s E₂ (rename2 g Y) := by
  have h4 : s.J⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hIndexJ
  have key : 4 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 := by
    rw [pow_succ]; nlinarith [pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4]
  have hMismatchBound : ∀ A : SampleDomain → Prop, (∀ ω, A ω → (E₁ ω ≠ project2 _ X ω ∨ E₂ ω ≠ project2 _ Y ω) ∨
      rename2 g (pair2 X Y) ω ≠ (X ω + v * Y ω, Y ω)) → prob A ≤ s.J⁻¹ ^ 4 := fun A hA =>
    (event_measure_le_add_of_imp_or hA).trans (by linarith)
  refine ⟨⟨nondegenerate_line_point_pair hE v, hMismatchBound _ fun ω hω => ?_⟩, ⟨(nondegenerate_pair_iff.1 hE).2.1, hMismatchBound _ fun ω hω => ?_⟩⟩
  all_goals
    by_contra hc; push Not at hc; obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    simp only [rename2, pair2, Function.comp, Prod.mk.injEq] at h3
    apply hω; simp only [scaledCombination, project2, rename2, Function.comp, h1, h2, h3.1, h3.2]
    all_goals push_cast; ring

theorem error_nonneg2 {C₀ : ℕ} {J ε : ℝ} {Q : PowerOfTwoConstraints C₀ J → Prop} (h : ForMostGoodPrimes ε Q) (hn : 0 < goodPrimeCount C₀ J) :
    0 ≤ ε := by
  obtain ⟨ha, hb, -⟩ := h
  have : (0 : ℝ) < goodPrimeCount C₀ J := by exact_mod_cast hn
  nlinarith [(Nat.cast_nonneg ha.card : (0 : ℝ) ≤ _)]

theorem norm_box_le_add {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y : X) :
    norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  simpa [norm2] using dist_box_eq_of_compatible x y 0 0

theorem abs_norm_from_zero_sub_le_dist {X : Type*} [MetricSpace X] [MetricCone X] (x y : X) :
    |norm2 x - norm2 y| ≤ dist x y :=
  abs_dist_sub_le x y 0

theorem dist_centered_eq_abs_first_moment {L : Type*} [CompleteValuedLattice L] (hm : mass2 L = 1) (y : Filtration2 L) :
    dist y.center2 y = |y.mean2| := by
  have h := Filtration2.dist_sq_eq_truncation_add_degree hm y.center2 y
  rw [Filtration2.truncation_idempotent hm, dist_self, Filtration2.degree_truncation hm] at h
  rw [← Real.sqrt_sq dist_nonneg, h, ← Real.sqrt_sq_eq_abs]; ring_nf

structure IntervalBounds2 (η l : ℝ) : Prop where
  pos : 0 < η
  small : η < 1 / 4
  hLowerLe : η / 2 ≤ logWindowWidth η
  dyadic_scale_le_eta : logWindowWidth η ≤ η
  mul_ninety_le_of_large_bound : Real.exp (logWindowWidth η) ≤ 1 + η
  halfLeLo : l / 2 ≤ lo η l
  lo_le : lo η l ≤ l
  len : hi2 η l - lo η l ≤ (1 + η) * lo η l * logWindowWidth η

theorem joinShiftedUnit {η l : ℝ} (h0 : 0 < η) (h4 : η < 1 / 4) (hl : 0 ≤ l) : IntervalBounds2 η l := by
  have hx : 0 < 1 - η / 4 := by linarith
  have hq : 0 < (1 + η / 2) / (1 - η / 4) := by positivity
  have hw : logWindowWidth η = Real.log ((1 + η / 2) / (1 - η / 4)) := rfl
  have up := Real.log_le_sub_one_of_pos hq
  have hLogLower := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div, one_sub_div (by positivity), div_le_iff₀ (by linarith), ← hw] at hLogLower
  rw [div_sub_one hx.ne', le_div_iff₀ hx, ← hw] at up
  have hw0 : 0 ≤ logWindowWidth η := by nlinarith
  refine ⟨h0, h4, by nlinarith, by nlinarith, ?_, by simp only [lo]; nlinarith,
    by simp only [lo]; nlinarith, ?_⟩
  · rw [hw, Real.exp_log hq, div_le_iff₀ hx]; nlinarith
  · simp only [hi2, lo]
    nlinarith [mul_le_mul_of_nonneg_left hLogLower hl, mul_nonneg (mul_nonneg hl hw0) h0.le,
      mul_nonneg (mul_nonneg hl hw0) (mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ 1 - η))]

theorem eventually_unit_interval_model : ∀ᶠ s : Sc in scaleFilter, IntervalBounds2 s.etaOfScale s.lam := by
  filter_upwards [eventually_le_log 3, eventually_le_lambda 0] with s ht hl
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have hp : 0 < s.t⁻¹ := inv_pos.2 (by linarith)
  have he : s.etaOfScale = s.t⁻¹ ^ 2 := rfl
  exact joinShiftedUnit (by rw [he]; positivity) (by rw [he]; nlinarith) hl

theorem eventually_sqrt_dyadic_scale_bounds : ∀ᶠ s : Sc in scaleFilter, s.t⁻¹ / 2 ≤ √(logWindowWidth s.etaOfScale) ∧ √(logWindowWidth s.etaOfScale) ≤ s.t⁻¹ := by
  filter_upwards [eventually_unit_interval_model, eventually_le_log 3] with s w ht
  have hInvTNonneg : 0 ≤ s.t⁻¹ := inv_nonneg.2 (by linarith)
  have he : s.etaOfScale = s.t⁻¹ ^ 2 := rfl
  constructor
  · rw [← Real.sqrt_sq (by positivity : 0 ≤ s.t⁻¹ / 2)]
    exact Real.sqrt_le_sqrt (by nlinarith [w.hLowerLe])
  · rw [← Real.sqrt_sq hInvTNonneg, ← he]; exact Real.sqrt_le_sqrt w.dyadic_scale_le_eta

theorem eventually_scaled_dyadic_scale_bounds : ∀ᶠ s : Sc in scaleFilter, 0 ≤ (1 + 3 / √s.t) * lo s.etaOfScale s.lam * logWindowWidth s.etaOfScale ∧
    (1 + 3 / √s.t) * lo s.etaOfScale s.lam * logWindowWidth s.etaOfScale ≤ s.lam := by
  filter_upwards [eventually_unit_interval_model, eventually_le_log 3] with s w ht
  have hr : 3 / √s.t ≤ 3 := div_le_self (by norm_num) (Real.one_le_sqrt.2 (by linarith))
  have h3 : s.t⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) ht
  have he : s.etaOfScale ≤ 1 / 9 := show s.t⁻¹ ^ 2 ≤ 1 / 9 by nlinarith [inv_pos.2 (by linarith : 0 < s.t)]
  have hl : 0 ≤ s.lam := by linarith [w.halfLeLo, w.lo_le]
  have hLoNonneg : 0 ≤ lo s.etaOfScale s.lam := by linarith [w.halfLeLo]
  have hw0 : 0 ≤ logWindowWidth s.etaOfScale := by linarith [w.hLowerLe, w.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.etaOfScale s.lam * logWindowWidth s.etaOfScale ≤ 4 * s.lam * s.etaOfScale := by
        gcongr <;> first | linarith | exact w.lo_le | exact w.dyadic_scale_le_eta
    _ ≤ s.lam := by nlinarith [mul_le_mul_of_nonneg_left he hl]

section interpolateGenerators
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n j : ℕ} {lam η α : ℝ}
  (T : TowerConstants2 W n lam η)

theorem interpolated_one (j : ℕ) : T.interpolateGenerators j 1 = T.G (j + 1) := by
  funext E; simp [TowerConstants2.interpolateGenerators, convexCombination]

theorem equivariant_polar_family_interpolated (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : EquivariantPolarFamily (T.interpolateGenerators j α) :=
  T.equivariant_polar_family_of_weights j hj α hα

theorem interpolated_le_partition_element (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) : Le (T.interpolateGenerators j α) (partitionValue W) :=
  T.interp_le_partition j hj α hα

theorem norm_interpolated_le_sqrt (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ logWindowWidth η) {E} (hE : Uniform2 E) :
    norm2 (T.interpolateGenerators j α E) ≤ √(n * logWindowWidth η) := by
  have hn : ((j : ℝ) + 1) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le ((T.interp_gaussian j hj α hα E hE).2.1.trans (by nlinarith))

theorem norm_G_le_sqrt (hj : j ≤ n) (hw : 0 ≤ logWindowWidth η) {E} (hE : Uniform2 E) :
    norm2 (T.G j E) ≤ √(n * logWindowWidth η) := by
  have hn : (j : ℝ) ≤ n := by exact_mod_cast hj
  exact Real.le_sqrt_of_sq_le (by nlinarith [(T.norm_sq_spec j hj E hE).1])

theorem dist_interpolated_G_succ (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {E} (hE : Uniform2 E) :
    dist (T.interpolateGenerators j α E) (T.G (j + 1) E) = (1 - α) * √(logWindowWidth η) := by
  rw [← Real.sqrt_sq dist_nonneg, TowerConstants2.interpolateGenerators, (T.interp_gaussian j hj α hα E hE).2.2,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith [hα.2])]

end interpolateGenerators

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Branch2
