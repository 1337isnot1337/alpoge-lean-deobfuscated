/- Reading edition
Establishes eventual scale inequalities, derives bounds for powers and inverse powers, and
proves auxiliary results on coordinates, integer lifts, renamings and finite descent.
-/

module

public import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ImportedChain
open MetricCone

structure ScaleBounds3 (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem eventually_scale_bounds : ∀ᶠ s : Sc in scaleFilter, ScaleBounds3 s := by
  filter_upwards [eventually_le_log 100, eventually_mul_log_pow_le_lambda 100 2, eventually_mul_lambda_pow_le_J 1 1] with s h₁ h₂ h₃
    using ⟨h₁, h₂, by simpa using h₃⟩

namespace ScaleBounds3
variable {s : Sc} (h : ScaleBounds3 s)
include h
theorem t_pos : 0 < s.t := by linarith [h.t]
theorem hundred_mul_t_le_sq : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem hundred_le_lam : 100 ≤ s.lam := by nlinarith [h.t, h.lam]
theorem one_le_height : 1 ≤ s.lam := by linarith [h.hundred_le_lam]
theorem eventually_lam_pos : 0 < s.lam := by linarith [h.hundred_le_lam]
theorem errorBound_pos (a : ℕ) : 0 < s.invLogPow a := pow_pos (inv_pos.2 h.t_pos) a
theorem exceptionRate_pos (c : ℕ) : 0 < s.invLambdaPow c := pow_pos (inv_pos.2 h.eventually_lam_pos) c
theorem errorBound_antitone {a b : ℕ} (hab : a ≤ b) : s.invLogPow b ≤ s.invLogPow a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.t_pos.le) (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem exceptionRate_antitone {a b : ℕ} (hab : a ≤ b) : s.invLambdaPow b ≤ s.invLambdaPow a :=
  pow_le_pow_of_le_one (inv_nonneg.2 h.eventually_lam_pos.le) (inv_le_one_of_one_le₀ h.one_le_height) hab
theorem exceptionRate_le_one (c : ℕ) : s.invLambdaPow c ≤ 1 :=
  pow_le_one₀ (inv_nonneg.2 h.eventually_lam_pos.le) (inv_le_one_of_one_le₀ h.one_le_height)
theorem lam_mul_exceptionRate_one : s.lam * s.invLambdaPow 1 = 1 := by
  rw [Sc.invLambdaPow, pow_one, mul_inv_cancel₀ h.eventually_lam_pos.ne']
theorem t_pow_mul_errorBound_add (r a : ℕ) : s.t ^ r * s.invLogPow (a + r) = s.invLogPow a := by
  rw [Sc.invLogPow, Sc.invLogPow, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.t_pos.ne', one_pow,
    mul_one]
theorem hundred_mul_errorBound_succ_le (a : ℕ) : 100 * s.invLogPow (a + 1) ≤ s.invLogPow a := by
  have h₁ : 100 * s.t⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h.t_pos]; exact h.t
  rw [Sc.invLogPow, Sc.invLogPow, pow_succ]; nlinarith [pow_pos (inv_pos.2 h.t_pos) a]
theorem hundred_mul_errorBound_le_of_lt {a b : ℕ} (hab : a < b) : 100 * s.invLogPow b ≤ s.invLogPow a :=
  (mul_le_mul_of_nonneg_left (h.errorBound_antitone hab) (by norm_num)).trans (h.hundred_mul_errorBound_succ_le a)
theorem hundred_mul_errorBound_le_one {a : ℕ} (ha : 0 < a) : 100 * s.invLogPow a ≤ 1 := by
  simpa [Sc.invLogPow] using h.hundred_mul_errorBound_le_of_lt ha
theorem twice_pow_le {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.one_le_height hab
theorem hundred_mul_lam_pow_le_of_lt {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b := by
  have := h.twice_pow_le hab; rw [pow_succ'] at this; nlinarith [h.hundred_le_lam, pow_pos h.eventually_lam_pos a]
theorem one_le_lam_pow (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.one_le_height
theorem add_lam_pow_le_of_lt {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.hundred_mul_lam_pow_le_of_lt ha, h.hundred_mul_lam_pow_le_of_lt hb, pow_pos h.eventually_lam_pos m]
theorem hundred_mul_lam_mul_t_sq_le_lam_sq : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.eventually_lam_pos]
theorem J_le_cube : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.one_le_height.trans h.J) (by norm_num)
theorem J_le_twice_sq : s.J ≤ 2 * s.J ^ 2 := by
  nlinarith [le_self_pow₀ (h.one_le_height.trans h.J) two_ne_zero, sq_nonneg s.J]

end ScaleBounds3

theorem eventually_one_le_scale_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, 1 ≤ s.base_proof n C₀ := by
  filter_upwards [eventually_le_J 1] with s hs using Nat.ceil_pos.2 (pow_pos (by linarith) _)
theorem eventually_log_pow_add_two_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ k ≤ m,
    400 * Real.log (s.base_proof n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [eventually_size_and_log_bounds n h, eventually_one_le_scale_bound n h, eventually_le_log (800 + 400 * m * ((n + 4) * C₀ + 21)), eventually_le_log 1]
    with s hD hb hc h₁ k hk
  have hB : (1 : ℝ) ≤ s.base_proof n C₀ := by exact_mod_cast hb
  have hBasePowLe : ((s.base_proof n C₀ ^ k + 2 : ℕ) : ℝ) ≤ 3 * (s.base_proof n C₀ : ℝ) ^ m := by
    push_cast; linarith [pow_le_pow_right₀ hB hk, one_le_pow₀ (n := m) hB]
  have hl := Real.log_le_log (by positivity) hBasePowLe
  rw [Real.log_mul (by norm_num) (pow_pos (by linarith) m).ne', Real.log_pow] at hl
  have h3 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
  have hm := mul_le_mul_of_nonneg_left hD.2.1 (Nat.cast_nonneg m)
  have ht := mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ s.t)
  rw [Sc.logSizeBound] at hm
  nlinarith

theorem mostPrimes_choice {C₀ : ℕ} {J ε : ℝ} {α : PowerOfTwoConstraints C₀ J → Type*} [∀ p, Nonempty (α p)]
    {Q : ∀ p, α p → Prop}
    (h : ForMostGoodPrimes ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, ForMostGoodPrimes ε fun p => Q p (f p) := by
  classical
  refine ⟨fun p => if hp : ∃ x, Q p x then hp.choose else Classical.arbitrary _, h.mono le_rfl ?_⟩
  exact fun p hp => by simpa only [hp, ↓reduceDIte] using hp.choose_spec

theorem nondegenerate_coord2 {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : Uniform2 (coord2 q l) :=
  Locality.nondegenerate_of_copySupport_card (singleton_copySupport_is_coord hq l)
    ((Locality.card_singleton_coordinates hq l).trans (ZMod.card q).symm)
theorem loc_integerLift {q : ℕ} {X : SampleDomain → ZMod q} (h : Loc X) : Loc (lift2 X) := h.comp fun x => (x.val : ℤ)
theorem abs_integerLift_le_modulus {q : ℕ} [NeZero q] (X : SampleDomain → ZMod q) (ω : SampleDomain) : |(lift2 X ω : ℝ)| ≤ q := by
  show |(((X ω).val : ℤ) : ℝ)| ≤ q
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem nondegenerate_shift_of_indep {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} {V : SampleDomain → ℤ} (hX : Uniform2 X)
    (hi : Indep X V) : Uniform2 (shift2 X V) :=
  (hi.shearMatrix hX fun v => Equiv.addRight (v : ZMod q)).1
theorem rename_inv_rename {Γ : Type} (g : RenamingGroup) (Z : SampleDomain → Γ) : rename2 g⁻¹ (rename2 g Z) = Z := by
  rw [← Locality.rename_mul, inv_mul_cancel]; rfl
theorem rename_rename_inv {Γ : Type} (g : RenamingGroup) (Z : SampleDomain → Γ) : rename2 g (rename2 g⁻¹ Z) = Z := by
  rw [← Locality.rename_mul, mul_inv_cancel]; rfl
theorem exists_digitIndex_ne_pair (q : ℕ) (m : CoordSlot) : ∃ l, m ≠ digitIndex q l :=
  ⟨m.2 + 1, fun e => Nat.succ_ne_self m.2 (congrArg Prod.snd e).symm⟩

theorem exists_of_finite_descent {Y : Type*} {St : ℕ → Y → Prop} {Good : Y → Prop} {N : Y → ℝ}
    {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → Good y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ Good y := by
  by_contra hno
  push Not at hno
  have key : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i
    induction i with
    | zero => intro _; obtain ⟨y, hy, hy'⟩ := start; exact ⟨y, hy, by simpa using hy'⟩
    | succ i ih =>
      intro hi
      obtain ⟨y, hy, hy'⟩ := ih (Nat.le_of_succ_le hi)
      rcases step i hi y hy (by nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
        with hg | ⟨y', hy₂, hYPrimeSpec2⟩
      · exact absurd hg (hno i hi y hy)
      · exact ⟨y', hy₂, by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := key M le_rfl
  linarith [hN y]

end AuxiliaryTheory.PrimeCoordinates.ImportedChain
