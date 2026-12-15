/- Reading edition
Defines the mass of a weight profile as its integral times the level, bounds that mass by
twice the level, and repackages the branching and shrinking steps without a Galois twist.
-/

module
public import P.AuxiliaryBounds.S.SingleLayerProfileReduction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
namespace ImportedChain
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def profileMass (l : ℝ) (e : ℝ → ℝ≥0) : ℝ := l * ∫ x, (e x : ℝ)

theorem profileMass_nonneg {l : ℝ} (hl : 0 ≤ l) (e : ℝ → ℝ≥0) : 0 ≤ profileMass l e :=
  mul_nonneg hl (integral_nonneg fun x => (e x).2)

theorem profileMass_le_two_mul {l : ℝ} (hl : 0 < l) {e : ℝ → ℝ≥0} (he : IsAdmissibleScaledProfile l e) : profileMass l e ≤ 2 * l := by
  obtain ⟨hm, h1, -, hs⟩ := he
  have hle : ∫ x, (e x : ℝ) ≤ ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => (e x).2)
      ((continuous_const.integrableOn_Icc (a := (0 : ℝ)) (b := 2)).integrable_indicator measurableSet_Icc)
      (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : e x = 0
    · simp only [hx, NNReal.coe_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) x
    · obtain ⟨h1x, hxUpper⟩ := hs x hx
      have hx0 : 0 ≤ x := le_trans (by positivity) h1x
      rw [Set.indicator_of_mem (show x ∈ Set.Icc (0 : ℝ) 2 from ⟨hx0, hxUpper⟩)]
      exact_mod_cast h1 x
  have hint : ∫ x, (Set.Icc (0 : ℝ) 2).indicator (fun _ => (1 : ℝ)) x = 2 := by
    rw [integral_indicator measurableSet_Icc]
    simp
  unfold profileMass
  nlinarith [hle, hint]

def IsStepProperty (c : ℕ) : Prop :=
  ∀ (w : Setup2) (ω : PrimeWeights2) (S G L l B err : ℝ) (k b q q₀ : ℕ) [NeZero q] [NeZero q₀] (e : ℝ → ℝ≥0),
    GrowthScale ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → IsAdmissibleScaledProfile l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    IsCovered w ω S l e q₀ B err →
    IsCovered w ω S l (reduceProfile k e) q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (reduceProfile k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * L ^ c)
      (err + 10 / S)

def IsShrinkProperty (w : Setup2) (ω : PrimeWeights2) (S G l : ℝ) : Prop :=
  ∀ (e : ℝ → ℝ≥0) (q q' : ℕ) [NeZero q] [NeZero q'] (B err : ℝ), IsAdmissibleScaledProfile l e →
    SizeParams ω S 1 (fun _ : Unit => q) → SizeParams ω S 1 (fun _ : Unit => q') → (q' : ℝ) * S ^ 20 ≤ q → B ≤ G → err ≤ 1 →
    IsCovered w ω S l e q B err → IsCovered w ω S l e q' (B + 2 * S ^ 45) (err + 2 / S)

structure ProductCompatibility (w : Setup2) (ω : PrimeWeights2) (S G L l : ℝ) (b sExponent K : ℕ) : Prop where
  reg : GrowthScale ω S G
  hKGe : 3 ≤ K
  hKLe24 : (K : ℝ) ≤ L ^ 2
  hLLarge : 100 ≤ L
  hLogSLe9 : Real.log S ≤ L
  hLogPLe : ∀ P ∈ ω.S, Real.log P ≤ L
  hLPowLe3 : L ^ sExponent ≤ S
  hSPowLe : S ^ 60 ≤ l
  hLSqLeG : l ^ 2 ≤ G
  hLSqLeP : ∀ P ∈ ω.S, l ^ 2 ≤ P
  hBLarge2 : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b
  bL : Real.log b ≤ 30 * L
  step : IsStepProperty sExponent
  shrink : IsShrinkProperty w ω S G l

namespace ProductCompatibility
variable {w : Setup2} {ω : PrimeWeights2} {S G L l : ℝ} {b sExponent K : ℕ} (hs : ProductCompatibility w ω S G L l b sExponent K)
include hs

theorem hundred_le_S : 100 ≤ S := hs.reg.1

theorem l_pos2 : 0 < l := lt_of_lt_of_le (by have := hs.hundred_le_S; positivity) hs.hSPowLe

theorem covered_sqrt_step {e : ℝ → ℝ≥0} {q q₀ : ℕ} [NeZero q] [NeZero q₀] {B err : ℝ} (he : IsAdmissibleScaledProfile l e)
    (hbq : b ^ 4 ≤ q) (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hB : B ≤ l * S) (hErrLe16 : err ≤ S ^ (-(1 / 2) : ℝ))
    (hq₀ : q₀ = Nat.sqrt q * b) (h : IsCovered w ω S l e q₀ B err) :
    IsCovered w ω S l (reduceProfile K e) q
      (B + Real.log (Nat.sqrt q) * (2 * profileMass l (reduceProfile K e) - profileMass l e) + l * L ^ sExponent)
      (err + 10 / S) :=
  hs.step w ω S G L l B err K b q q₀ e hs.reg (by linarith [hs.hLLarge]) hs.hLPowLe3 hs.hLogSLe9 hs.hLogPLe hs.hSPowLe
    hs.hLSqLeG he hs.hLSqLeP hs.hKGe hs.hKLe24 hs.hBLarge2 hs.bL hbq hq hB hErrLe16 hq₀ h

end ProductCompatibility

def HasBoundedCover (w : Setup2) (ω : PrimeWeights2) (S l : ℝ) (e : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (X E : ℝ) : Prop :=
  ∃ B err, IsCovered w ω S l e q B err ∧ B ≤ profileMass l e * Real.log q + X ∧ err ≤ E

namespace ProductCompatibility
variable {w : Setup2} {ω : PrimeWeights2} {S G L l : ℝ} {b sExponent K : ℕ} (hs : ProductCompatibility w ω S G L l b sExponent K)
include hs

theorem step_controlled_approx {e : ℝ → ℝ≥0} {q q₀ : ℕ} [NeZero q] [NeZero q₀] {X E : ℝ} (he : IsAdmissibleScaledProfile l e)
    (hbq : b ^ 4 ≤ q) (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hB : profileMass l e * Real.log q₀ + X ≤ l * S)
    (hE : E ≤ S ^ (-(1 / 2) : ℝ)) (hq₀ : q₀ = Nat.sqrt q * b) (h : HasBoundedCover w ω S l e q₀ X E) :
    HasBoundedCover w ω S l (reduceProfile K e) q (X + profileMass l e * Real.log b + l * L ^ sExponent) (E + 10 / S) := by
  obtain ⟨B, err, hH, hBLe11, hErrLe16⟩ := h
  refine ⟨_, _, hs.covered_sqrt_step he hbq hq (hBLe11.trans hB) (hErrLe16.trans hE) hq₀ hH, ?_, by linarith⟩
  have hBNeZero : b ≠ 0 := by
    rintro rfl
    exact NeZero.ne q₀ (by simpa using hq₀)
  have hSqrtQNeZero : Nat.sqrt q ≠ 0 := by
    intro h0
    exact NeZero.ne q₀ (by simp [hq₀, h0])
  have hLogQZeroEqSum : Real.log q₀ = Real.log (Nat.sqrt q) + Real.log b := by
    rw [hq₀]; push_cast
    exact Real.log_mul (by exact_mod_cast hSqrtQNeZero) (by exact_mod_cast hBNeZero)
  have key := add_scale_le_of_bound (B := B) (d := profileMass l e) (d' := profileMass l (reduceProfile K e))
    (logSqrt := Real.log (Nat.sqrt q)) (hHeight4 := Real.log b) (logQ2 := Real.log q) (ex := X)
    (by rw [← hLogQZeroEqSum]; exact hBLe11) (two_log_sqrt_le_log q) (profileMass_nonneg hs.l_pos2.le _)
  linarith

theorem shrink_controlled_approx {e : ℝ → ℝ≥0} {q q' : ℕ} [NeZero q] [NeZero q'] {X E : ℝ} (he : IsAdmissibleScaledProfile l e)
    (hq : SizeParams ω S 1 (fun _ : Unit => q)) (hq' : SizeParams ω S 1 (fun _ : Unit => q')) (hqScaledLe2 : (q' : ℝ) * S ^ 20 ≤ q)
    (hG : profileMass l e * Real.log q + X ≤ G) (hE : E ≤ 1) (h : HasBoundedCover w ω S l e q X E) :
    HasBoundedCover w ω S l e q' (X + profileMass l e * (Real.log q - Real.log q') + 2 * S ^ 45) (E + 2 / S) := by
  obtain ⟨B, err, hH, hBLe11, hErrLe16⟩ := h
  refine ⟨_, _, hs.shrink e q q' B err he hq hq' hqScaledLe2 (hBLe11.trans hG) (hErrLe16.trans hE) hH, ?_, by linarith⟩
  have : profileMass l e * Real.log q' + (X + profileMass l e * (Real.log q - Real.log q') + 2 * S ^ 45) =
      profileMass l e * Real.log q + X + 2 * S ^ 45 := by ring
  linarith

end ProductCompatibility

namespace ProductCompatibility
variable {w : Setup2} {ω : PrimeWeights2} {S G L l : ℝ} {b sExponent K : ℕ} (hs : ProductCompatibility w ω S G L l b sExponent K)
include hs

theorem one_le_scale3 : 1 ≤ S := by linarith [hs.hundred_le_S]

theorem S_le_l : S ≤ l :=
  le_trans (le_self_pow₀ hs.one_le_scale3 (by norm_num)) hs.hSPowLe

theorem S_pow_le_l : S ^ 45 ≤ l :=
  le_trans (pow_le_pow_right₀ hs.one_le_scale3 (by norm_num)) hs.hSPowLe

theorem l_mul_S_le_G : l * S ≤ G := by
  have := hs.S_le_l
  have := hs.l_pos2
  nlinarith [hs.hLSqLeG]

theorem nonempty_of_card_le2 : ω.S.Nonempty := by
  rcases Finset.eq_empty_or_nonempty ω.S with h | h
  · have := ω.weightSum3; rw [h] at this; simp at this
  · exact h

theorem S_pow_le_b : S ^ 21 ≤ b := by
  obtain ⟨P, hP⟩ := hs.nonempty_of_card_le2
  have h1 := hs.hBLarge2 P hP
  have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast P.2.two_le
  have : (0 : ℝ) ≤ S ^ 21 := by have := hs.one_le_scale3; positivity
  nlinarith

theorem one_le_b : 1 ≤ b := by
  have h := hs.S_pow_le_b
  have : (1 : ℝ) ≤ S ^ 21 := one_le_pow₀ hs.one_le_scale3
  exact_mod_cast this.trans h

theorem one_le_log_b : 1 ≤ Real.log b := by
  have h := hs.S_pow_le_b
  have h3 : (3 : ℝ) ≤ S ^ 21 := le_trans (by linarith [hs.hundred_le_S]) (le_self_pow₀ hs.one_le_scale3 (by norm_num))
  have hThreeLeBReal : (3 : ℝ) ≤ b := h3.trans h
  have : Real.exp 1 ≤ b := le_trans (le_of_lt (lt_of_lt_of_le Real.exp_one_lt_d9 (by norm_num))) hThreeLeBReal
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log b := Real.log_le_log (Real.exp_pos 1) this

theorem isSizeParams_const {n : ℕ} (hn : b ≤ n) (hln : Real.log n ≤ S) : SizeParams ω S 1 (fun _ : Unit => n) := by
  intro _
  refine ⟨hln, fun P hP => ?_⟩
  have h1 := hs.hBLarge2 P hP
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hS : S ^ 20 ≤ S ^ 21 := pow_le_pow_right₀ hs.one_le_scale3 (by norm_num)
  have hBLeNReal : (b : ℝ) ≤ n := by exact_mod_cast hn
  have : (0 : ℝ) ≤ S ^ 20 := by have := hs.one_le_scale3; positivity
  nlinarith

def U (_hs : ProductCompatibility w ω S G L l b sExponent K) : ℝ := l * (360 * L + 2 + L ^ sExponent)

theorem log_b_bound_le_U {e : ℝ → ℝ≥0} (he : IsAdmissibleScaledProfile l e) :
    profileMass l e * Real.log b + l * L ^ sExponent ≤ hs.U := by
  have hm := profileMass_le_two_mul hs.l_pos2 he
  have hm0 := profileMass_nonneg hs.l_pos2.le e
  have hlb := hs.bL
  have hLogBNonneg : 0 ≤ Real.log b := le_trans zero_le_one hs.one_le_log_b
  have hl := hs.l_pos2
  have hL := hs.hLLarge
  unfold U
  nlinarith [mul_le_mul hm hlb hLogBNonneg (by linarith)]

theorem linear_bound_le_U {e : ℝ → ℝ≥0} (he : IsAdmissibleScaledProfile l e) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 6 * Real.log b) :
    profileMass l e * x + 2 * S ^ 45 ≤ hs.U := by
  have hm := profileMass_le_two_mul hs.l_pos2 he
  have hm0 := profileMass_nonneg hs.l_pos2.le e
  have hlb := hs.bL
  have hl := hs.l_pos2
  have hL := hs.hLLarge
  have hsProp := hs.S_pow_le_l
  have hLc : 0 ≤ L ^ sExponent := by positivity
  unfold U
  nlinarith [mul_le_mul hm hx hx0 (by linarith)]

end ProductCompatibility

end ImportedChain
end ZeroEstimates
