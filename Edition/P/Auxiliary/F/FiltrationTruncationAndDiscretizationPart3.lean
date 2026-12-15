/- Reading edition
Proves truncation of filtrations is one-Lipschitz, centering distance equals the first
moment, discretization preserves integer step structure, and degree estimates for scaling,
truncation and sums of integral filtrations.
-/

module

public import P.Auxiliary.I.IntegerStepFiltrationBounds
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.FiltrationApproximation
open MetricCone

section Lattice
variable {L : Type*} [CompleteValuedLattice L]

private theorem truncate_le_translate_truncate (x : Filtration2 L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.truncate2 a ≤ (x.truncate2 b).translate2 δ := by
  intro c
  simp only [Filtration2.step_translate, Filtration2.step_truncate]
  split_ifs <;> first
    | exact le_top | exact bot_le | (exfalso; linarith) | exact x.anti (by linarith)

theorem dist_truncate_le_abs_sub (hm : mass2 L = 1) (x : Filtration2 L) (a b : ℝ≥0) :
    dist (x.truncate2 a) (x.truncate2 b) ≤ |(a : ℝ) - b| := by
  have e : (b : ℝ) - a ≤ |(a : ℝ) - b| := by rw [abs_sub_comm]; exact le_abs_self _
  have h := Filtration2.dist_le_of_le_translate (abs_nonneg _) (truncate_le_translate_truncate x (le_abs_self _) e)
    (truncate_le_translate_truncate x e (le_abs_self _))
  rwa [hm, Real.sqrt_one, mul_one] at h

theorem centered_truncate_zero_bounded (a : ℝ≥0) : (0 : Filtration2 L).truncate2 a = 0 :=
  (Filtration2.zero_bounded.mono a.coe_nonneg).truncate_eq_self

theorem dist_centered_eq_abs_first_moment (hm : mass2 L = 1) (x : Filtration2 L) : dist x x.center2 = |x.mean2| := by
  rw [dist_comm, Filtration2.center2, Filtration2.dist_translate_self hm, abs_neg]

theorem abs_first_moment_le_of_bounded (hm : mass2 L = 1) {x : Filtration2 L} {r : ℝ} (h : x.SupportedIn r) (hr : 0 ≤ r) :
    |x.mean2| ≤ r := by
  have h₁ := Filtration2.abs_degree_sub_le_dist hm x 0
  rw [Filtration2.first_moment_eq_zero2, sub_zero] at h₁
  exact h₁.trans (h.norm_le_of_boundedBy hr hm.le)

private theorem discretize_translate_step (x : Filtration2 L) (θ a : ℝ) :
    ((x.discretize 1 θ one_pos).translate2 (-θ)).step a = x.step (θ + ⌈a⌉) := by
  simp only [Filtration2.step_translate, Filtration2.step_discretize, sub_neg_eq_add, add_sub_cancel_right, div_one,
    one_mul]

end Lattice

section AdmissibleFamily
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {y : M.F} {ρ : ℕ}

theorem integer_step_truncate_nat (h : LocalModels.IsIntegerStep y ρ) (n : ℕ) : LocalModels.IsIntegerStep (y.truncate2 n) n := by
  refine LocalModels.IsIntegerStep.of_bounded (fun a => ?_) (by simpa using Filtration2.truncate_supportedIn y n)
  have key : ∀ k : ℤ, a ≤ k ↔ (⌈a⌉ : ℝ) ≤ k := fun k => by rw [Int.cast_le, Int.ceil_le]
  have k₁ := key (-n)
  have k₂ := key n
  push_cast at k₁ k₂
  simp only [Filtration2.step_truncate, NNReal.coe_natCast, k₁, k₂, h.1 a]

theorem truncate_eq_self (h : LocalModels.IsIntegerStep y ρ) : y.truncate2 ρ = y :=
  Filtration2.SupportedIn.truncate_eq_self (by rw [NNReal.coe_natCast]; exact h.bounded2)

theorem integer_step_discretize_translate {r : ℝ} (h : y.SupportedIn r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    LocalModels.IsIntegerStep ((y.discretize 1 θ one_pos).translate2 (-θ)) (⌈r⌉₊ + 1) := by
  have cN : ∀ n : ℕ, ⌈-(n : ℝ)⌉ = -(n : ℤ) ∧ ⌈(n : ℝ) + 1⌉ = (n : ℤ) + 1 := fun n =>
    ⟨by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith,
      by rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith⟩
  have hr := Nat.le_ceil r
  obtain ⟨h₀, h₁⟩ := hθ
  refine ⟨fun a => by rw [discretize_translate_step, discretize_translate_step, Int.ceil_intCast], ?_, ?_⟩
  · rw [discretize_translate_step, (cN _).1]
    exact h.low _ (by push_cast; linarith)
  · rw [discretize_translate_step, (cN _).2]
    exact h.high _ (by push_cast; linarith)

theorem isIntegerStep_modularAction {A : EquivariantModel K} {y : A.M.F} (h : LocalModels.IsIntegerStep y ρ) (g : finiteRenamingGroup CoordSlot) :
    LocalModels.IsIntegerStep (A.modularAction g y) ρ := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [EquivariantModel.actOn_step, EquivariantModel.actOn_step, h.1 a]
  · rw [EquivariantModel.actOn_step, h.2.1]; simp
  · rw [EquivariantModel.actOn_step, h.2.2]; simp
end AdmissibleFamily

section EffectiveMixedShimuraModelForm
variable {A : ArithmeticModel} (d : DegreeTheory A) {y z : A.M.F}

theorem mass_eq_one (A : ArithmeticModel) : mass2 (A.M.Sub Unit) = 1 := A.mass

theorem defect_translate (y : A.M.F) (c : ℝ) : d.D (y.translate2 c) = d.D y := by
  unfold DegreeTheory.D
  exact congrArg Neg.neg (integral_sub_right_eq_self (fun b => d.deg (y.step b)) c)

theorem exists_finite_approx_smul (compatibility_of_successive_data : A.isFiniteBasic y) (t : ℝ≥0) : ∃ y', A.isFiniteBasic y' ∧ d.D y' ≤ t * d.D y ∧
    dist y' (t • y) ≤ 2 ∧ ∀ ρ, LocalModels.IsIntegerStep y ρ → LocalModels.IsIntegerStep y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.exists_dyadic_approx (compatibility_of_successive_data.smul t) one_pos
  refine ⟨_, ((compatibility_of_successive_data.smul t).discretize θ one_pos).translate2 (-θ), ?_, ?_,
    fun ρ h => integer_step_discretize_translate (h.bounded2.smul t) hθ⟩
  · rw [defect_translate, ← d.D_smul_translate t 0 y, Filtration2.translate_zero]; exact hD
  refine (Filtration2.dist_le_of_le_translate (by norm_num : (0 : ℝ) ≤ 2) (fun a => ?_) fun a => ?_).trans
    (by simp [mass_eq_one A])
  · rw [discretize_translate_step, Filtration2.step_translate]; exact Filtration2.anti _ (by linarith [Int.le_ceil a, hθ.1])
  · rw [Filtration2.step_translate, discretize_translate_step]
    exact Filtration2.anti _ (by linarith [Int.ceil_lt_add_one (a - 2), hθ.2])

theorem exists_truncate_rep_stepsIn {ρ : ℕ} (compatibility_of_successive_data : A.isFiniteBasic y) (hy : LocalModels.IsIntegerStep y ρ) (a : ℝ≥0) :
    ∃ y', A.isFiniteBasic y' ∧ d.D y' ≤ d.D y ∧ dist y' (y.truncate2 a).center2 ≤ 2 ∧
      LocalModels.IsIntegerStep y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := mass_eq_one A
  set n := ⌊(a : ℝ)⌋₊
  have hn₁ : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hN : 2 * (a : ℝ) ≤ ⌈2 * (a : ℝ)⌉₊ := Nat.le_ceil _
  have hc := integer_step_truncate_nat hy n
  obtain ⟨m₁, m₂⟩ := abs_le.1 (abs_first_moment_le_of_bounded hm hc.bounded2 n.cast_nonneg)
  set k := ⌊(y.truncate2 n).mean2⌋
  have hk₁ := Int.floor_le (y.truncate2 n).mean2
  have hk₂ := Int.lt_floor_add_one (y.truncate2 n).mean2
  have hk₃ : -(n : ℤ) ≤ k := Int.le_floor.2 (by push_cast; linarith)
  have hk₄ : -(n : ℝ) ≤ k := by exact_mod_cast hk₃
  refine ⟨(y.truncate2 n).translate2 (-k), (compatibility_of_successive_data.truncate2 n).translate2 _, ?_, ?_, ?_⟩
  · rw [defect_translate]; exact d.D_truncate_le compatibility_of_successive_data n
  · have h₁ : dist ((y.truncate2 n).translate2 (-k)) (y.truncate2 n).center2 ≤ 1 := by
      rw [← Filtration2.truncation_translate hm _ (-k), dist_centered_eq_abs_first_moment hm, Filtration2.degree_translate, hm, abs_le]
      constructor <;> linarith
    have h₂ := (Filtration2.dist_truncation_le hm _ _).trans (dist_truncate_le_abs_sub hm y n a)
    rw [NNReal.coe_natCast, abs_sub_comm, abs_of_nonneg (by linarith)] at h₂
    linarith [dist_triangle ((y.truncate2 n).translate2 (-k)) (y.truncate2 n).center2 (y.truncate2 a).center2,
      Nat.lt_floor_add_one (a : ℝ)]
  refine LocalModels.IsIntegerStep.of_bounded (fun b => ?_) ⟨fun b hb => ?_, fun b hb => ?_⟩ <;>
    simp only [Filtration2.step_translate, sub_neg_eq_add]
  · rw [hc.1, hc.1 (_ + _), Int.ceil_add_intCast, ← Int.cast_add, Int.ceil_intCast]
  · exact hc.bounded2.low _ (by linarith)
  · exact hc.bounded2.high _ (by linarith)

theorem defect_sum_le_add_quadratic {C : ℝ} (hC : 0 ≤ C) (box : d.BoxDefectLowerBound C) {r : ℕ} (hr : 1 ≤ r) (compatibility_of_successive_data : A.isFiniteBasic y)
    (hFixedPair : A.isFiniteBasic z) (hy : LocalModels.IsIntegerStep y r) (hz : LocalModels.IsIntegerStep z r) :
    d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hb := box y z 1 r one_pos (by exact_mod_cast hr) compatibility_of_successive_data hFixedPair (grid_bounded_one_iff_integer_step.2 hy)
    (grid_bounded_one_iff_integer_step.2 hz)
  have hs : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.mapVector ℓ y z := tsum_nonneg fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) (ArithmeticModel.map_vector_nonneg ℓ y z)
  have hl := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < 2 * r) : (0 : ℝ) < 2 * r)
  unfold DegreeTheory.boxDegreeDefect at hb
  rw [div_one] at hb
  nlinarith [mul_le_mul_of_nonneg_left hl (mul_nonneg hC r.cast_nonneg),
    mul_nonneg hC r.cast_nonneg]
end EffectiveMixedShimuraModelForm

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.FiltrationApproximation
