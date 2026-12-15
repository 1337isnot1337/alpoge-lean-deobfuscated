/- Reading edition
Bounds distances under truncation and centering, constructs finite integer-step
approximations of scaled filtrations, and derives a quadratic defect bound for their sums.
-/

module

public import P.Auxiliary.I.IntegerStepBoundedFiltrations
public import P.Auxiliary.F.FiltrationTruncationGeometry
public import P.Auxiliary.B.BoundedStepFiltrationsIntegrals
public import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.FiltrationApproximation
open MetricCone

section Lattice
variable {L : Type*} [CompleteValuedLattice L]

private theorem truncate_le_translate_truncate (x : Filtration2 L) {a b : ℝ≥0} {δ : ℝ} (h₁ : a - b ≤ δ) (h₂ : b - a ≤ δ) :
    x.truncate2 a ≤ (x.truncate2 b).translate2 δ := fun c => by
  rw [Filtration2.step_translate, Filtration2.step_truncate, Filtration2.step_truncate]
  by_cases low : c - δ ≤ -b
  · rw [ite_eq_left low]; exact le_top
  rw [ite_eq_right low, ite_eq_right (show ¬c ≤ -a by linarith)]
  by_cases high : c ≤ a
  · rw [ite_eq_left high, ite_eq_left (by linarith)]
    exact x.anti (by linarith)
  · rw [ite_eq_right high]; exact bot_le

theorem dist_truncate_le_abs_sub (hm : mass2 L = 1) (x : Filtration2 L) (a b : ℝ≥0) : dist (x.truncate2 a) (x.truncate2 b) ≤ |(a : ℝ) - b| := by
  have h₁ := le_abs_self ((a : ℝ) - b)
  have h₂ : (b : ℝ) - a ≤ |(a : ℝ) - b| := abs_sub_comm (b : ℝ) a ▸ le_abs_self _
  simpa [hm] using Filtration2.dist_le_of_le_translate (abs_nonneg _) (truncate_le_translate_truncate x h₁ h₂) (truncate_le_translate_truncate x h₂ h₁)

theorem centered_truncate_zero_bounded (a : ℝ≥0) : (0 : Filtration2 L).truncate2 a = 0 := (Filtration2.zero_bounded.mono a.coe_nonneg).truncate_eq_self

theorem dist_centered_eq_abs_first_moment (hm : mass2 L = 1) (x : Filtration2 L) : dist x x.center2 = |x.mean2| := by
  rw [dist_comm, Filtration2.center2, Filtration2.dist_translate_self hm, abs_neg]

theorem abs_first_moment_le_of_bounded (hm : mass2 L = 1) {x : Filtration2 L} {r : ℝ} (h : x.SupportedIn r) (hr : 0 ≤ r) :
    |x.mean2| ≤ r := by
  have := Filtration2.abs_degree_sub_le_dist hm x 0
  rw [Filtration2.first_moment_eq_zero2, sub_zero] at this
  exact this.trans (h.norm_le_of_boundedBy hr hm.le)
end Lattice

section AdmissibleFamily
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {y : M.F} {ρ : ℕ}

theorem integer_step_truncate_nat (h : LocalModels.IsIntegerStep y ρ) (n : ℕ) : LocalModels.IsIntegerStep (y.truncate2 n) n := by
  refine .of_bounded (fun a => ?_) (Filtration2.truncate_supportedIn y n)
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [Filtration2.step_truncate, NNReal.coe_natCast, low, high, ← h.1 a]

theorem truncate_eq_self (h : LocalModels.IsIntegerStep y ρ) : y.truncate2 ρ = y := Filtration2.SupportedIn.truncate_eq_self h.bounded2

theorem integer_step_discretize_translate {r : ℝ} (h : y.SupportedIn r) {θ : ℝ} (hθ : θ ∈ Set.Ico (0 : ℝ) 1) :
    LocalModels.IsIntegerStep ((y.discretize 1 θ one_pos).translate2 (-θ)) (⌈r⌉₊ + 1) := by
  have step : ∀ a, ((y.discretize 1 θ one_pos).translate2 (-θ)).step a = y.step (θ + ⌈a⌉) := fun a => by simp
  have hr := Nat.le_ceil r
  refine ⟨fun a => by rw [step, step, Int.ceil_intCast], ?_, ?_⟩
  · rw [step, Int.ceil_neg, Int.floor_natCast]
    refine h.low _ ?_
    push_cast
    linarith [hθ.2]
  · rw [step, Int.ceil_add_one, Int.ceil_natCast]
    refine h.high _ ?_
    push_cast
    linarith [hθ.1]

theorem isIntegerStep_modularAction {A : EquivariantModel K} {y : A.M.F} (h : LocalModels.IsIntegerStep y ρ) (g : finiteRenamingGroup CoordSlot) : LocalModels.IsIntegerStep (A.modularAction g y) ρ :=
  ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), (congrArg _ h.2.1).trans (SubmoduleModel.Hom.app_top _),
    (congrArg _ h.2.2).trans (SubmoduleModel.Hom.app_bot _)⟩
end AdmissibleFamily

section EffectiveMixedShimuraModelForm
variable {A : ArithmeticModel} (d : DegreeTheory A) {y z : A.M.F}

theorem mass_eq_one (A : ArithmeticModel) : mass2 (A.M.Sub Unit) = 1 := A.mass

theorem defect_translate (y : A.M.F) (c : ℝ) : d.D (y.translate2 c) = d.D y := by
  simpa using d.D_smul_translate 1 c y

theorem exists_finite_approx_smul (compatibility_of_successive_data : A.isFiniteBasic y) (t : ℝ≥0) : ∃ y', A.isFiniteBasic y' ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 ∧
    ∀ ρ, LocalModels.IsIntegerStep y ρ → LocalModels.IsIntegerStep y' (⌈(t : ℝ) * ρ⌉₊ + 1) := by
  obtain ⟨θ, hθ, hD⟩ := d.exists_dyadic_approx (compatibility_of_successive_data.smul t) one_pos
  refine ⟨((t • y).discretize 1 θ one_pos).translate2 (-θ), ((compatibility_of_successive_data.smul t).discretize θ one_pos).translate2 _, ?_, ?_,
    fun ρ h => integer_step_discretize_translate (h.bounded2.smul t) hθ⟩
  · rw [defect_translate, ← d.D_smul_translate t 0 y, Filtration2.translate_zero]
    exact hD
  · have shift := Filtration2.dist_translate_self (mass_eq_one A) ((t • y).discretize 1 θ one_pos) (-θ)
    have round := Filtration2.dist_discretize_le (θ := θ) one_pos (t • y)
    rw [mass_eq_one, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).discretize 1 θ one_pos).translate2 (-θ)) ((t • y).discretize 1 θ one_pos) (t • y), hθ.2]

theorem exists_truncation_approx {ρ : ℕ} (compatibility_of_successive_data : A.isFiniteBasic y) (hy : LocalModels.IsIntegerStep y ρ) (a : ℝ≥0) : ∃ y', A.isFiniteBasic y' ∧ d.D y' ≤ d.D y ∧
    dist y' (y.truncate2 a).center2 ≤ 2 ∧ LocalModels.IsIntegerStep y' ⌈2 * (a : ℝ)⌉₊ := by
  have hm := mass_eq_one A
  set n := ⌊(a : ℝ)⌋₊
  have hn : (n : ℝ) ≤ a := Nat.floor_le a.coe_nonneg
  have hn' : (a : ℝ) < n + 1 := Nat.lt_floor_add_one _
  set m := (y.truncate2 n).mean2
  have mean : |m| ≤ n := abs_first_moment_le_of_bounded hm (Filtration2.truncate_supportedIn y n) (Nat.cast_nonneg n)
  have q₁ : -(n : ℤ) ≤ ⌈-m⌉ := by
    have := Int.le_ceil (-m)
    exact_mod_cast (show -(n : ℝ) ≤ ⌈-m⌉ by linarith [(abs_le.1 mean).2])
  have q₂ : ⌈-m⌉ ≤ n := Int.ceil_le.2 (by push_cast; linarith [(abs_le.1 mean).1])
  refine ⟨(y.truncate2 n).translate2 (⌈-m⌉ : ℤ), (compatibility_of_successive_data.truncate2 n).translate2 _, ?_, ?_,
    ((integer_step_truncate_nat hy n).translate2 _).of_le2 ?_⟩
  · rw [defect_translate]
    exact d.D_truncate_le compatibility_of_successive_data n
  · have shift : dist ((y.truncate2 n).translate2 (⌈-m⌉ : ℤ)) (y.truncate2 n).center2 ≤ 1 := by
      have e : (y.truncate2 n).translate2 (⌈-m⌉ : ℤ) = (y.truncate2 n).center2.translate2 (⌈-m⌉ + m) := by
        rw [Filtration2.center2, Filtration2.translate2_translate2]; congr 1; ring
      rw [e, Filtration2.dist_translate_self hm, abs_le]
      constructor <;> linarith [Int.le_ceil (-m), Int.ceil_lt_add_one (-m)]
    have level : dist (y.truncate2 n).center2 (y.truncate2 a).center2 ≤ 1 := by
      refine (Filtration2.dist_truncation_le hm _ _).trans ((dist_truncate_le_abs_sub hm y n a).trans ?_)
      rw [NNReal.coe_natCast, abs_le]
      constructor <;> linarith
    linarith [dist_triangle ((y.truncate2 n).translate2 (⌈-m⌉ : ℤ)) (y.truncate2 n).center2 (y.truncate2 a).center2]
  · have : n + n ≤ ⌈2 * (a : ℝ)⌉₊ := by
      exact_mod_cast (show (n : ℝ) + n ≤ ⌈2 * (a : ℝ)⌉₊ by linarith [Nat.le_ceil (2 * (a : ℝ))])
    omega

theorem defect_sum_le_add_quadratic {C : ℝ} (hC : 0 ≤ C) (box : d.BoxDefectLowerBound C) {r : ℕ} (hr : 1 ≤ r) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z)
    (hy : LocalModels.IsIntegerStep y r) (hz : LocalModels.IsIntegerStep z r) : d.D (y ⊞₂ z) ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have main := d.adjustedD_boxplus_le (ArithmeticModel.LocalPointData.triv A) box one_pos hr' compatibility_of_successive_data hFixedPair (grid_bounded_one_iff_integer_step.2 hy) (grid_bounded_one_iff_integer_step.2 hz)
  simp only [d.adjustedD_triv, div_one] at main
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have := mul_le_mul_of_nonneg_left log (mul_nonneg hC (by linarith : (0 : ℝ) ≤ r))
  linarith
end EffectiveMixedShimuraModelForm

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.FiltrationApproximation
