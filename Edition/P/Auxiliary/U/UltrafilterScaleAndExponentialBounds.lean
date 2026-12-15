/- Reading edition
Develops asymptotic comparisons along divergent ultrafilter scales, constructs rational
exponential approximations, and proves closure properties for exponential bounds on
scalars and matrices.
-/

module

public import P.Auxiliary.R.RationalVolumeOfMatrices

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

structure UltrafilterScale where
  𝒰 : Ultrafilter ℕ
  le : (𝒰 : Filter ℕ) ≤ atTop
  u : ℕ → ℝ
  tendstoAtTop : Tendsto u 𝒰 atTop

def rationalExp (u ϑ : ℝ) : ℚ := if 0 ≤ ϑ then ⌈Real.exp (ϑ * u)⌉ else (⌈Real.exp (-ϑ * u)⌉ : ℚ)⁻¹

namespace ConeMatrices

theorem ceil_exp_pos (x : ℝ) : (0 : ℚ) < ⌈Real.exp x⌉ := by
  exact_mod_cast Int.ceil_pos.2 (Real.exp_pos x)

theorem rational_exp_pos (u ϑ : ℝ) : 0 < rationalExp u ϑ := by
  unfold rationalExp
  split_ifs
  exacts [ceil_exp_pos _, inv_pos.2 (ceil_exp_pos _)]

theorem abs_log_ceil_exp_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (⌈Real.exp x⌉ : ℤ) - x| ≤ Real.log 2 := by
  have hle : Real.exp x ≤ (⌈Real.exp x⌉ : ℝ) := Int.le_ceil _
  have lo := Real.log_le_log (Real.exp_pos x) hle
  have hi := Real.log_le_log ((Real.exp_pos x).trans_le hle) (y := 2 * Real.exp x)
    (by linarith [Int.ceil_lt_add_one (Real.exp x), Real.one_le_exp hx])
  rw [Real.log_exp] at lo
  rw [Real.log_mul two_ne_zero (Real.exp_ne_zero x), Real.log_exp] at hi
  rw [abs_le]
  constructor <;> linarith [Real.log_pos one_lt_two]

theorem abs_log_rational_exp_sub_le {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) :
    |Real.log (rationalExp u ϑ) - ϑ * u| ≤ Real.log 2 := by
  unfold rationalExp
  split_ifs with h
  · rw [Rat.cast_intCast]
    exact abs_log_ceil_exp_sub_le (mul_nonneg h hu)
  · rw [Rat.cast_inv, Rat.cast_intCast, Real.log_inv, ← abs_neg]
    convert abs_log_ceil_exp_sub_le (x := -ϑ * u) (by nlinarith) using 2
    ring

variable {σ : UltrafilterScale}

theorem eventually_scale_pos (σ : UltrafilterScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 0 < σ.u J :=
  σ.tendstoAtTop.eventually_gt_atTop 0

theorem eventually_const_le_mul_scale (σ : UltrafilterScale) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ ε * σ.u J :=
  (σ.tendstoAtTop.eventually_ge_atTop (C / ε)).mono fun J hIndexJ => by
    rw [div_le_iff₀ hε] at hIndexJ
    linarith

def AsymptoticLE (σ : UltrafilterScale) (f g : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + ε * σ.u J

section AsymptoticLE
variable {f g h : ℕ → ℝ} {a b : ℝ}

theorem AsymptoticLE.of_const_mul_error {K : ℝ} (hK : 0 < K)
    (H : ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J ≤ g J + K * (ε * σ.u J)) :
    AsymptoticLE σ f g := by
  intro ε hε
  filter_upwards [H (ε / K) (div_pos hε hK)] with J hIndexJ
  have e : K * (ε / K * σ.u J) = ε * σ.u J := by field_simp
  linarith

theorem AsymptoticLE.trans (h₁ : AsymptoticLE σ f g) (h₂ : AsymptoticLE σ g h) : AsymptoticLE σ f h := by
  intro ε hε
  filter_upwards [h₁ (ε / 2) (half_pos hε), h₂ (ε / 2) (half_pos hε)] with J a b
  linarith

theorem AsymptoticLE.eventually_div_le_add (H : AsymptoticLE σ f g) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), f J / σ.u J ≤ g J / σ.u J + ε := by
  filter_upwards [H ε hε, eventually_scale_pos σ] with J h hu
  rw [div_add' _ _ _ hu.ne']
  exact div_le_div_of_nonneg_right h hu.le

theorem AsymptoticLE.normalized_volume_limit_le (H : AsymptoticLE σ f g) (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 b)) : a ≤ b :=
  le_of_forall_pos_le_add fun ε hε => le_of_tendsto_of_tendsto hf (hg.add_const ε) (H.eventually_div_le_add hε)

theorem tendsto_div_of_asymptotic_bounds (h₁ : AsymptoticLE σ f g) (h₂ : AsymptoticLE σ g h)
    (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a))
    (hh : Tendsto (fun J => h J / σ.u J) σ.𝒰 (𝓝 b)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 (exists_ultrafilter_limit σ.𝒰 fun J => g J / σ.u J)) := by
  refine tendsto_ultrafilterLimit_of_bounded σ.𝒰 (C := |a| + |b| + 2) ?_
  filter_upwards [h₁.eventually_div_le_add one_pos, h₂.eventually_div_le_add one_pos,
    hf.eventually (eventually_gt_nhds (sub_one_lt a)),
    hh.eventually (eventually_lt_nhds (lt_add_one b))] with J x y z w
  rw [abs_le]
  constructor <;> linarith [neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]

theorem tendsto_div_of_mutual_bounds (h₁ : AsymptoticLE σ f g) (h₂ : AsymptoticLE σ g f)
    (hf : Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a)) :
    Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a) := by
  have hg := tendsto_div_of_asymptotic_bounds h₁ h₂ hf hf
  rwa [le_antisymm (h₂.normalized_volume_limit_le hg hf) (h₁.normalized_volume_limit_le hf hg)] at hg

theorem tendsto_mul_scale_div_scale (σ : UltrafilterScale) (a : ℝ) : Tendsto (fun J => a * σ.u J / σ.u J) σ.𝒰 (𝓝 a) :=
  tendsto_const_nhds.congr' ((eventually_scale_pos σ).mono fun J hIndexJ => by
    show a = a * σ.u J / σ.u J
    rw [mul_div_assoc, div_self hIndexJ.ne', mul_one])

theorem tendsto_log_rational_exp_div_scale (σ : UltrafilterScale) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (rationalExp (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  have hb : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |Real.log (rationalExp (σ.u J) ϑ) - ϑ * σ.u J| ≤ Real.log 2 :=
    (eventually_scale_pos σ).mono fun J hIndexJ => abs_log_rational_exp_sub_le hIndexJ.le ϑ
  refine tendsto_div_of_mutual_bounds (f := fun J => ϑ * σ.u J) ?_ ?_ (tendsto_mul_scale_div_scale σ ϑ)
  all_goals
    intro ε hε
    filter_upwards [hb, eventually_const_le_mul_scale σ (Real.log 2) hε] with J h₁ h₂
    linarith [(abs_le.1 h₁).1, (abs_le.1 h₁).2]

end AsymptoticLE

def UniformlyBounded (σ : UltrafilterScale) (m : ℕ → ℕ) : Prop :=
  ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

section UniformlyBounded
variable {m m' : ℕ → ℕ}

theorem cube_bounded_const (σ : UltrafilterScale) (k : ℕ) : UniformlyBounded σ fun _ => k :=
  ⟨(k : ℝ) ^ 3, (σ.tendstoAtTop.eventually_ge_atTop 1).mono fun _ hIndexJ =>
    le_mul_of_one_le_right (by positivity) hIndexJ⟩

theorem UniformlyBounded.add (h : UniformlyBounded σ m) (h' : UniformlyBounded σ m') : UniformlyBounded σ fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h₁ h₂
  have ha : (0 : ℝ) ≤ m J := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ m' J := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg ((m J : ℝ) - m' J))]

theorem UniformlyBounded.sum2 {κ : Type} (s : Finset κ) {m : κ → ℕ → ℕ} (h : ∀ i, UniformlyBounded σ (m i)) :
    UniformlyBounded σ fun J => ∑ i ∈ s, m i J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using cube_bounded_const σ 0
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem mul_error_le_cubic_add_const {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ m : ℕ, m * sizeLogCost m ≤ δ * (m : ℝ) ^ 3 + C := by
  set L := |Real.log (4 / δ)|
  set a := 4 * L / (3 * δ) with ha
  have hL : 0 ≤ L := abs_nonneg _
  have ha0 : 0 ≤ a := by positivity
  have hLEq : L = 3 * δ * a / 4 := by rw [ha]; field_simp
  refine ⟨δ * a ^ 3 / 4, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, sizeLogCost, zero_mul]
    positivity
  have hx : (0 : ℝ) < m := by exact_mod_cast hm
  have hLogLe : Real.log (2 * m) ≤ δ * m / 2 + 3 * δ * a / 4 := by
    have h2 : (2 * m : ℝ) = (δ * m / 2) * (4 / δ) := by field_simp; ring
    rw [h2, Real.log_mul (by positivity) (by positivity), ← hLEq]
    linarith [Real.log_le_sub_one_of_pos (show 0 < δ * m / 2 by positivity),
      le_abs_self (Real.log (4 / δ))]
  have key : 0 ≤ δ / 2 * ((m : ℝ) - a) ^ 2 * (m + a / 2) := by positivity
  unfold sizeLogCost
  nlinarith [mul_le_mul_of_nonneg_left hLogLe (by positivity : (0 : ℝ) ≤ m * m)]

theorem UniformlyBounded.mul_error_asymptotic_le_zero (h : UniformlyBounded σ m) : AsymptoticLE σ (fun J => m J * sizeLogCost (m J)) fun _ => 0 := by
  obtain ⟨c, hc⟩ := h
  have hc' : (0 : ℝ) < max c 1 := one_pos.trans_le (le_max_right _ _)
  refine AsymptoticLE.of_const_mul_error (mul_pos two_pos hc') fun ε hε => ?_
  obtain ⟨C, hC⟩ := mul_error_le_cubic_add_const hε
  filter_upwards [hc, eventually_scale_pos σ, eventually_const_le_mul_scale σ C (mul_pos hc' hε)] with J h₁ h₂ h₃
  linarith [hC (m J), mul_le_mul_of_nonneg_left h₁ hε.le,
    mul_le_mul_of_nonneg_right (le_max_left c 1) (mul_pos hε h₂).le]

private theorem size_log_cost_bounds (m : ℕ) : m * Real.log 2 ≤ sizeLogCost m ∧ sizeLogCost m ≤ m * sizeLogCost m := by
  unfold sizeLogCost
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast h
  have := Real.log_le_log two_pos (by linarith : (2 : ℝ) ≤ 2 * m)
  exact ⟨mul_le_mul_of_nonneg_left this (by positivity),
    le_mul_of_one_le_left (mul_nonneg (by positivity) ((Real.log_pos one_lt_two).le.trans this)) hm⟩

theorem UniformlyBounded.eventually_error_le_mul_scale (h : UniformlyBounded σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), sizeLogCost (m J) ≤ ε * σ.u J := by
  filter_upwards [h.mul_error_asymptotic_le_zero ε hε] with J h₁
  linarith [(size_log_cost_bounds (m J)).2]

theorem UniformlyBounded.eventually_le_exp (h : UniformlyBounded σ m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ≤ Real.exp (ε * σ.u J) := by
  have h2 := Real.log_pos one_lt_two
  filter_upwards [h.eventually_error_le_mul_scale (mul_pos hε h2)] with J hIndexJ
  have : (m J : ℝ) ≤ ε * σ.u J := by nlinarith [(size_log_cost_bounds (m J)).1]
  linarith [Real.add_one_le_exp (ε * σ.u J)]

end UniformlyBounded

def ScalarExpBound (σ : UltrafilterScale) (a : ℝ) (c : ℕ → ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), |(c J : ℝ)| ≤ Real.exp ((a + ε) * σ.u J)
def MatrixExpBound (σ : UltrafilterScale) (a : ℝ) {ι κ : ℕ → Type} (g : ∀ J, Matrix (κ J) (ι J) ℚ) : Prop :=
  ∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (g J) (Real.exp ((a + ε) * σ.u J))

section MatrixExpBound
variable {ι ι' κ κ' μ : ℕ → Type} {a b : ℝ} {c c' : ℕ → ℚ} {g g' : ∀ J, Matrix (κ J) (ι J) ℚ}

theorem eventually_const_le_exp_mul_scale (σ : UltrafilterScale) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), C ≤ Real.exp (ε * σ.u J) :=
  (eventually_const_le_mul_scale σ C hε).mono fun J hIndexJ => by linarith [Real.add_one_le_exp (ε * σ.u J)]

theorem exp_half_error_mul_exp_half_error (a b ε u : ℝ) :
    Real.exp ((a + ε / 2) * u) * Real.exp ((b + ε / 2) * u) = Real.exp ((a + b + ε) * u) := by
  rw [← Real.exp_add]
  congr 1
  ring

theorem scalar_exp_bound_const (σ : UltrafilterScale) (x : ℚ) : ScalarExpBound σ 0 fun _ => x := fun ε hε =>
  (eventually_const_le_exp_mul_scale σ |(x : ℝ)| hε).mono fun J hIndexJ => by rwa [zero_add]

theorem ScalarExpBound.mul (h : ScalarExpBound σ a c) (h' : ScalarExpBound σ b c') :
    ScalarExpBound σ (a + b) fun J => c J * c' J := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with J h₁ h₂
  rw [Rat.cast_mul, abs_mul, ← exp_half_error_mul_exp_half_error a b ε]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) (Real.exp_pos _).le

theorem scalar_exp_bound_of_log_le (pos : ∀ J, 0 < c J)
    (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), Real.log (c J) ≤ a * σ.u J + Real.log 2) :
    ScalarExpBound σ a c := by
  intro ε hε
  filter_upwards [h, eventually_const_le_mul_scale σ (Real.log 2) hε] with J h₁ h₂
  have hc : (0 : ℝ) < c J := by exact_mod_cast pos J
  rw [abs_of_pos hc, ← Real.exp_log hc]
  exact Real.exp_le_exp.2 (by linarith)

theorem scalar_exp_bound_rational_exp (σ : UltrafilterScale) (ϑ : ℝ) : ScalarExpBound σ ϑ fun J => rationalExp (σ.u J) ϑ :=
  scalar_exp_bound_of_log_le (fun _ => rational_exp_pos _ _) ((eventually_scale_pos σ).mono fun J hIndexJ => by
    linarith [(abs_le.1 (abs_log_rational_exp_sub_le hIndexJ.le ϑ)).2])

theorem scalar_exp_bound_inv_rational_exp (σ : UltrafilterScale) (ϑ : ℝ) : ScalarExpBound σ (-ϑ) fun J => (rationalExp (σ.u J) ϑ)⁻¹ :=
  scalar_exp_bound_of_log_le (fun _ => inv_pos.2 (rational_exp_pos _ _)) ((eventually_scale_pos σ).mono fun J hIndexJ => by
    rw [Rat.cast_inv, Real.log_inv]
    linarith [(abs_le.1 (abs_log_rational_exp_sub_le hIndexJ.le ϑ)).1])

theorem MatrixExpBound.mono (h : MatrixExpBound σ a g) (le : a ≤ b) : MatrixExpBound σ b g := fun ε hε =>
  ((h ε hε).and (eventually_scale_pos σ)).mono fun _ hIndexJ k i =>
    (hIndexJ.1 k i).trans (Real.exp_le_exp.2 (by nlinarith [hIndexJ.2]))

theorem matrix_exp_bound_of_eventually_le (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (g J) (Real.exp (a * σ.u J))) :
    MatrixExpBound σ a g := fun ε hε => (h.and (eventually_scale_pos σ)).mono fun _ hIndexJ k i =>
  (hIndexJ.1 k i).trans (Real.exp_le_exp.2 (by nlinarith [hIndexJ.2]))

theorem matrix_exp_bound_of_uniform_bound {C : ℝ} (h : ∀ J k i, |(g J k i : ℝ)| ≤ C) : MatrixExpBound σ 0 g := by
  intro ε hε
  filter_upwards [eventually_const_le_exp_mul_scale σ C hε] with J hIndexJ
  exact fun k i => (h J k i).trans (by rwa [zero_add])

theorem matrix_exp_bound_zero : MatrixExpBound σ a fun J => (0 : Matrix (κ J) (ι J) ℚ) :=
  fun _ _ => Eventually.of_forall fun _ _ _ => by simp [(Real.exp_pos _).le]

theorem matrix_exp_bound_selection (f : ∀ J, κ J → ι J) : MatrixExpBound σ 0 fun J => selectionMatrix ℚ (f J) := by
  refine matrix_exp_bound_of_uniform_bound (C := 1) fun J k i => ?_
  simp only [selectionMatrix]
  split_ifs <;> simp

theorem matrix_exp_bound_const {ρ ρ' : Type} [Finite ρ] [Finite ρ'] (p : Matrix ρ' ρ ℚ) :
    MatrixExpBound σ 0 fun _ => p := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun q : ρ' × ρ => |(p q.1 q.2 : ℝ)|).bddAbove
  exact matrix_exp_bound_of_uniform_bound fun _ k i => hC ⟨(k, i), rfl⟩

theorem MatrixExpBound.transpose2 (h : MatrixExpBound σ a g) : MatrixExpBound σ a fun J => (g J).transpose :=
  fun ε hε => (h ε hε).mono fun _ hIndexJ k i => hIndexJ i k

theorem MatrixExpBound.smul (hc : ScalarExpBound σ a c) (h : MatrixExpBound σ b g) : MatrixExpBound σ (a + b) fun J => c J • g J := by
  intro ε hε
  filter_upwards [hc (ε / 2) (half_pos hε), h (ε / 2) (half_pos hε)] with J h₁ h₂
  intro k i
  rw [Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, abs_mul, ← exp_half_error_mul_exp_half_error a b ε]
  exact mul_le_mul h₁ (h₂ k i) (abs_nonneg _) (Real.exp_pos _).le

theorem MatrixExpBound.add (h : MatrixExpBound σ a g) (h' : MatrixExpBound σ a g') : MatrixExpBound σ a fun J => g J + g' J := by
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε),
    eventually_const_le_mul_scale σ (Real.log 2) (half_pos hε)] with J h₁ h₂ h₃ k i
  have := Real.exp_le_exp.2 (show Real.log 2 + (a + ε / 2) * σ.u J ≤ (a + ε) * σ.u J by linarith)
  rw [Real.exp_add, Real.exp_log two_pos] at this
  rw [Matrix.add_apply, Rat.cast_add]
  linarith [abs_add_le (g J k i : ℝ) (g' J k i), h₁ k i, h₂ k i]

theorem MatrixExpBound.mul [∀ J, Fintype (κ J)] (hCardBound4 : UniformlyBounded σ fun J => Fintype.card (κ J))
    {s : ∀ J, Matrix (μ J) (κ J) ℚ} (hs : MatrixExpBound σ a s) (h : MatrixExpBound σ b g) :
    MatrixExpBound σ (a + b) fun J => s J * g J := by
  intro ε hε
  have hEpsThirdPos : 0 < ε / 3 := by positivity
  filter_upwards [hs (ε / 3) hEpsThirdPos, h (ε / 3) hEpsThirdPos, hCardBound4.eventually_le_exp hEpsThirdPos] with J h₁ h₂ h₃
  intro k i
  set A := Real.exp ((a + ε / 3) * σ.u J) * Real.exp ((b + ε / 3) * σ.u J)
  rw [Matrix.mul_apply, Rat.cast_sum]
  calc _ ≤ ∑ j, |((s J k j * g J j i : ℚ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : κ J, A := Finset.sum_le_sum fun j _ => by
        rw [Rat.cast_mul, abs_mul]
        exact mul_le_mul (h₁ k j) (h₂ j i) (abs_nonneg _) (by positivity)
    _ ≤ Real.exp (ε / 3 * σ.u J) * A := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; gcongr
    _ = _ := by simp only [A, ← Real.exp_add]; congr 1; ring

theorem MatrixExpBound.from_cols {g' : ∀ J, Matrix (κ J) (ι' J) ℚ} (h : MatrixExpBound σ a g) (h' : MatrixExpBound σ a g') :
    MatrixExpBound σ a fun J => Matrix.fromCols (g J) (g' J) := by
  intro ε hε
  filter_upwards [h ε hε, h' ε hε] with J h₁ h₂
  rintro k (i | i)
  exacts [h₁ k i, h₂ k i]

theorem MatrixExpBound.sigma2 {I : Type} [Finite I] {ι : I → ℕ → Type} {g : ∀ i J, Matrix (κ J) (ι i J) ℚ}
    (h : ∀ i, MatrixExpBound σ a (g i)) :
    MatrixExpBound σ a fun J => Matrix.of fun k (p : Σ i, ι i J) => g p.1 J k p.2 := by
  intro ε hε
  filter_upwards [Filter.eventually_all.2 fun i => h i ε hε] with J hIndexJ
  intro k p
  exact hIndexJ p.1 k p.2

end MatrixExpBound

end ConeMatrices
end AuxiliaryTheory
