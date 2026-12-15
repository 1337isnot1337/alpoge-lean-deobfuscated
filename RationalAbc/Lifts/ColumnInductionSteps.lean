import RationalAbc.Lifts.MetricCone
import RationalAbc.Lifts.ConeAlgebra
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Column induction for the lift family

Project 11, `P.M41983`, lines 9–196, and `P.M56764`, lines 9–143.

Given the initial construction rules, build a column with shift j and
factor 1. At the other endpoint, a completed column with shift zero and
factor Θ^j supplies a lift. The steps between these endpoints and the
rational refinement of P.M50577 are inputs here.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Lifts.ColumnInduction

/-! ## Exceptional sets -/

/-- A property holds outside a finite set of total cost at most `b`. -/
def Outside {P : Type*} (cost : ℝ) (b : ℝ) (F : P → Prop) : Prop :=
  ∃ S : Finset P, (S.card : ℝ) * cost ≤ b ∧ ∀ p, p ∉ S → F p

namespace Outside

variable {P : Type*} {cost b c : ℝ} {F G : P → Prop}

theorem everywhere (hb : 0 ≤ b) (h : ∀ p, F p) :
    Outside cost b F := by
  refine ⟨∅, ?_, fun p _ => h p⟩
  simpa using hb

theorem mono (h : Outside cost b F) (hbc : b ≤ c)
    (hFG : ∀ p, F p → G p) : Outside cost c G := by
  obtain ⟨S, hS, hF⟩ := h
  exact ⟨S, hS.trans hbc, fun p hp => hFG p (hF p hp)⟩

open Classical in
/-- The cost of a union is at most the sum of the two costs. -/
theorem combine (hc : 0 ≤ cost) (hF : Outside cost b F)
    (hG : Outside cost c G) :
    Outside cost (b + c) (fun p => F p ∧ G p) := by
  obtain ⟨S, hS, hs⟩ := hF
  obtain ⟨T, hT, ht⟩ := hG
  refine ⟨S ∪ T, ?_, ?_⟩
  · have hcard : ((S ∪ T).card : ℝ) ≤ (S.card : ℝ) + T.card := by
      exact_mod_cast Finset.card_union_le S T
    calc
      ((S ∪ T).card : ℝ) * cost ≤
          ((S.card : ℝ) + T.card) * cost :=
        mul_le_mul_of_nonneg_right hcard hc
      _ ≤ b + c := by nlinarith
  · intro p hp
    exact ⟨hs p (fun h => hp (Finset.mem_union.mpr (Or.inl h))),
      ht p (fun h => hp (Finset.mem_union.mpr (Or.inr h)))⟩

end Outside

/-! ## Scale parameters and column sizes -/

/-- The real scales and discrete size sequence for a column. -/
structure Scale where
  t : ℝ
  lam : ℝ
  J : ℝ
  levels : ℕ → ℕ
  denominator : ℕ
  exponentLimit : ℕ

namespace Scale

def level (s : Scale) (k : ℕ) : ℕ :=
  s.levels k + 2

def radial (s : Scale) : ℝ≥0 :=
  s.lam.toNNReal

def accuracy (s : Scale) (a : ℕ) : ℝ :=
  s.t⁻¹ ^ a

def eta (s : Scale) : ℝ :=
  s.accuracy 2

def enlargedEta (s : Scale) : ℝ :=
  s.eta + 2 / (s.denominator : ℝ)

def epsilon (s : Scale) (n a : ℕ) : ℝ :=
  s.accuracy ((4 * a + 4) * (n + 1) + 1)

def tau (s : Scale) (n a : ℕ) : ℝ :=
  s.epsilon n a * s.lam / s.t

def theta (s : Scale) (a : ℕ) : ℝ :=
  s.t ^ (2 * a + 2)

def lowerRadius (s : Scale) : ℝ≥0 :=
  ((s.radial : ℝ) * (1 - s.eta / 4)).toNNReal

def ratio (s : Scale) : ℝ≥0 :=
  s.radial / s.lowerRadius

def sourceScale (s : Scale) (n : ℕ) : ℝ :=
  2 * (s.level (2 * n + 50) : ℝ)

end Scale

def size (n : ℕ) (s : Scale) (i : ℕ) : ℕ :=
  s.level (3 * n + 51 - i)

def logarithmicLoss (η : ℝ) : ℝ :=
  Real.log ((4 + η) / (4 - η))

/-- Numerical conditions used by both column steps. -/
structure Admissible (n a : ℕ) (s : Scale) : Prop where
  order : 1 ≤ n
  large : 10 ^ 6 * ((n : ℝ) + 1) ≤ s.t
  exponent : (12 * a + 12) * (n + 1) ≤ s.exponentLimit
  scalePower : ∀ k ≤ s.exponentLimit, s.t ^ k ≤ s.lam
  radialPower : s.lam ^ 6 ≤ s.J
  compatible : s.t ^ 6 ≤ s.epsilon n a ^ 3 * s.lam
  growth : ∀ k, 2 * (s.level k : ℝ) * s.J ^ 45 ≤ s.level (k + 1)
  logarithm : (n : ℝ) * Real.log (size n s 0) ≤ s.t ^ 2
  square : s.t ^ 2 ≤ s.J
  denominator : 1 ≤ s.denominator
  normalization :
    s.theta a ^ (n + 1) * √(s.t * s.epsilon n a) = 1
  lossDifference :
    (n : ℝ) * (logarithmicLoss s.enlargedEta - logarithmicLoss s.eta) ≤
      s.accuracy a ^ 2 / 4
  lossBound : (n : ℝ) * logarithmicLoss s.enlargedEta ≤ 1
  accuracyBound : 100 * s.accuracy a ≤ 1

/-! ## Initial numerical estimates -/

-- Project 11 · P.M41983 · lines 13–41
private theorem initial_scale_estimates {n a : ℕ} {s : Scale}
    (h : Admissible n a s) :
    10 ^ 6 * ((n : ℝ) + 1) ≤ s.t ∧
    0 < s.epsilon n a ∧
    s.t * s.epsilon n a ≤ 1 ∧
    s.t ^ 6 ≤ s.epsilon n a * s.lam ∧
    s.tau n a * s.t = s.epsilon n a * s.lam ∧
    1 ≤ s.lam ∧ s.lam ^ 6 ≤ s.J := by
  have ht : 1 ≤ s.t := by
    nlinarith [h.large, Nat.cast_nonneg (α := ℝ) n]
  have ht0 : 0 < s.t := by linarith
  have hinv : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have he : 0 < s.epsilon n a := by
    unfold Scale.epsilon Scale.accuracy
    positivity
  have heinv : s.epsilon n a ≤ s.t⁻¹ := by
    unfold Scale.epsilon Scale.accuracy
    simpa using
      pow_le_pow_of_le_one (inv_nonneg.mpr ht0.le) hinv
        (show 1 ≤ (4 * a + 4) * (n + 1) + 1 by omega)
  have hte : s.t * s.epsilon n a ≤ 1 := by
    calc
      s.t * s.epsilon n a ≤ s.t * s.t⁻¹ :=
        mul_le_mul_of_nonneg_left heinv ht0.le
      _ = 1 := mul_inv_cancel₀ ht0.ne'
  have he1 := heinv.trans hinv
  have hl : 1 ≤ s.lam := by
    simpa using h.scalePower 0 (Nat.zero_le _)
  have he3 : s.epsilon n a ^ 3 ≤ s.epsilon n a := by
    calc
      s.epsilon n a ^ 3 = s.epsilon n a * s.epsilon n a ^ 2 := by ring
      _ ≤ s.epsilon n a * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ he.le he1) he.le
      _ = s.epsilon n a := mul_one _
  refine ⟨h.large, he, hte,
    h.compatible.trans (mul_le_mul_of_nonneg_right he3 (by linarith)),
    ?_, hl, h.radialPower⟩
  unfold Scale.tau
  exact div_mul_cancel₀ _ ht0.ne'

-- Project 11 · P.M41983 · lines 43–79
private theorem initial_source_estimates {t ε l τ ρ N : ℝ}
    (ht : 10 ^ 6 * (N + 1) ≤ t) (hN : 0 ≤ N)
    (he : 0 < ε) (hte : t * ε ≤ 1)
    (hlarge : t ^ 6 ≤ ε * l) (hτ : τ * t = ε * l)
    (hρ : ρ ≤ 2) :
    2 * τ + 1 ≤ √(t * ε) * l ∧
    4 * N * (6 * τ) + 1 ≤ √(t * ε) * l ∧
    ρ * τ + 4 * N * (6 * τ) + 5 ≤ 2 * (ε * l) ∧
    ρ * τ + 4 * N * (6 * τ) + 4 ≤ ε * l ∧
    ρ * (2 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * l * t ^ 2 ∧
    ρ * l ^ 5 + l ^ 138 ≤ 3 * l ^ 255 ∧
    ρ * (2 * l * t ^ 2) ≤ l ^ 2 ∧
    ρ * l ^ 5 ≤ l ^ 6 ∧ l⁻¹ ≤ ε ∧ 1 ≤ l := by
  have ht1 : 1 ≤ t := by nlinarith
  have ht0 : 0 < t := by linarith
  have he1 : ε ≤ 1 :=
    (le_mul_of_one_le_left he.le ht1).trans hte
  have ht6 : t ≤ t ^ 6 := le_self_pow₀ ht1 (by norm_num)
  have hl0 : 0 < l :=
    (mul_pos_iff_of_pos_left he).mp
      (lt_of_lt_of_le (by positivity) hlarge)
  have htl : t ^ 6 ≤ l := by
    exact hlarge.trans (by nlinarith)
  have hl1 : 1 ≤ l := ht1.trans (ht6.trans htl)
  have hτ1 : 1 ≤ τ := by
    apply le_of_mul_le_mul_right _ ht0
    rw [one_mul, hτ]
    exact ht6.trans hlarge
  have hsq : t * ε ≤ √(t * ε) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_pos ht0 he]
  have hkey : t * (τ * t) ≤ √(t * ε) * l := by
    calc
      t * (τ * t) = t * ε * l := by rw [hτ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq hl0.le
  have hcoeff : (24 * N + 7) * τ ≤ t * τ :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hτt : t * τ ≤ t * (τ * t) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht1)
      (mul_nonneg ht0.le (show 0 ≤ τ by linarith))]
  have hρτ : ρ * τ ≤ 2 * τ :=
    mul_le_mul_of_nonneg_right hρ (by linarith)
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
  have hl2 : 2 ≤ l := by nlinarith
  have hlt2 : 2 ≤ l * t ^ 2 := by nlinarith
  have hρt : ρ * (2 * l * t ^ 2) ≤ 2 * (2 * l * t ^ 2) :=
    mul_le_mul_of_nonneg_right hρ (by positivity)
  have ht4 : 4 ≤ t ^ 4 := by
    exact le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 4)
      (pow_le_pow_left₀ (by norm_num) (show 2 ≤ t by linarith) 4)
  have ht26 : 4 * t ^ 2 ≤ t ^ 6 := by
    nlinarith [mul_le_mul_of_nonneg_right ht4 (sq_nonneg t)]
  have hl5 : 0 ≤ l ^ 5 := by positivity
  have hρ5 : ρ * l ^ 5 ≤ 2 * l ^ 5 :=
    mul_le_mul_of_nonneg_right hρ hl5
  have h56 : 2 * l ^ 5 ≤ l ^ 6 := by
    nlinarith [mul_le_mul_of_nonneg_right hl2 hl5]
  have hNt : 0 ≤ N * τ :=
    mul_nonneg hN (by linarith)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith,
    by nlinarith, ?_, ?_, hρ5.trans h56, ?_, hl1⟩
  · have h5 := pow_le_pow_right₀ hl1 (show 5 ≤ 255 by norm_num)
    have h138 := pow_le_pow_right₀ hl1 (show 138 ≤ 255 by norm_num)
    nlinarith [show 0 ≤ l ^ 255 by positivity]
  · have h4l : 4 * t ^ 2 ≤ l := ht26.trans htl
    nlinarith [mul_le_mul_of_nonneg_left h4l hl0.le]
  · rw [inv_le_iff_one_le_mul₀ hl0]
    nlinarith

-- Project 11 · P.M41983 · lines 81–89
private theorem initial_radial_ratio_le_two {s : Scale}
    (hl : 1 ≤ s.lam) (ht : 1 ≤ s.t) :
    (s.ratio : ℝ) ≤ 2 := by
  have ht0 : 0 < s.t := by linarith
  have hη : s.eta ≤ 1 := by
    unfold Scale.eta Scale.accuracy
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  have hη0 : 0 ≤ s.eta := by
    unfold Scale.eta Scale.accuracy
    positivity
  have hr : (s.radial : ℝ) = s.lam :=
    Real.coe_toNNReal _ (by linarith)
  have hfactor : 0 < 1 - s.eta / 4 := by linarith
  have hl0 : 0 < s.lam := by linarith
  have hlo : (s.lowerRadius : ℝ) = s.lam * (1 - s.eta / 4) := by
    unfold Scale.lowerRadius
    rw [hr, Real.coe_toNNReal _ (mul_pos hl0 hfactor).le]
  unfold Scale.ratio
  rw [NNReal.coe_div, hlo, hr, div_le_iff₀ (mul_pos hl0 hfactor)]
  nlinarith [mul_le_mul_of_nonneg_left hη hl0.le]

-- Project 11 · P.M41983 · lines 99–104, 130–151, 153–166
private theorem initial_size_estimates {n a : ℕ} {s : Scale}
    (h : Admissible n a s) (hJ : 1 ≤ s.J) :
    Monotone (fun k => (s.level k : ℝ)) ∧
    (∀ k, 2 ≤ size n s k) ∧
    (∀ k < n, (size n s (k + 1) : ℝ) * s.J ^ 45 ≤ size n s k) ∧
    (∀ i ≤ n, s.sourceScale n * s.J ^ 5 ≤ size n s i) ∧
    (∀ i ≤ n, Real.log (size n s i) ≤ s.J) ∧
    (n : ℝ) ≤ s.J := by
  have hJ45 : 1 ≤ s.J ^ 45 := one_le_pow₀ hJ
  have hmono : Monotone (fun k => (s.level k : ℝ)) :=
    monotone_nat_of_le_succ fun k => by
      have h0 : (0 : ℝ) ≤ s.level k := Nat.cast_nonneg _
      have hg := h.growth k
      nlinarith [mul_le_mul_of_nonneg_left hJ45 h0]
  have hsize : ∀ k, 2 ≤ size n s k := by
    intro k
    unfold size Scale.level
    omega
  have hsep : ∀ k < n,
      (size n s (k + 1) : ℝ) * s.J ^ 45 ≤ size n s k := by
    intro k hk
    have e : 3 * n + 51 - k = 3 * n + 51 - (k + 1) + 1 := by omega
    have hg := h.growth (3 * n + 51 - (k + 1))
    have h0 : (0 : ℝ) ≤
        (s.level (3 * n + 51 - (k + 1)) : ℝ) * s.J ^ 45 :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    unfold size
    rw [e]
    nlinarith
  have hsrc : ∀ i ≤ n, s.sourceScale n * s.J ^ 5 ≤ size n s i := by
    intro i hi
    have hg := h.growth (2 * n + 50)
    have hm := hmono
      (show 2 * n + 50 + 1 ≤ 3 * n + 51 - i by omega)
    have hp : s.J ^ 5 ≤ s.J ^ 45 :=
      pow_le_pow_right₀ hJ (by norm_num)
    have h0 : (0 : ℝ) ≤ s.level (2 * n + 50) := Nat.cast_nonneg _
    unfold Scale.sourceScale size
    nlinarith [mul_le_mul_of_nonneg_left hp h0]
  have hlog : ∀ i ≤ n, Real.log (size n s i) ≤ s.J := by
    intro i _
    have hpos : (0 : ℝ) < size n s i := by
      exact_mod_cast (show 0 < size n s i by have := hsize i; omega)
    have hone : (1 : ℝ) ≤ size n s 0 := by
      exact_mod_cast (show 1 ≤ size n s 0 by have := hsize 0; omega)
    have hnonneg := Real.log_nonneg hone
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast h.order
    have hi0 : (size n s i : ℝ) ≤ size n s 0 := by
      unfold size
      rw [Nat.sub_zero]
      exact hmono (Nat.sub_le _ _)
    calc
      Real.log (size n s i) ≤ Real.log (size n s 0) :=
        Real.log_le_log hpos hi0
      _ ≤ (n : ℝ) * Real.log (size n s 0) :=
        le_mul_of_one_le_left hnonneg hn
      _ ≤ s.t ^ 2 := h.logarithm
      _ ≤ s.J := h.square
  have hnJ : (n : ℝ) ≤ s.J := by
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have ht : (n : ℝ) + 1 ≤ s.t := by nlinarith [h.large]
    nlinarith [h.square]
  exact ⟨hmono, hsize, hsep, hsrc, hlog, hnJ⟩

/-! ## Geometric interfaces -/

variable {P E Γ X : Type*}
variable [MetricSpace X] [Zero X] [MulAction ℝ≥0 X]

/-- The local comparison maps and radial identities used by the induction. -/
structure Geometry (P E Γ X : Type*) [MetricSpace X] [Zero X]
    [MulAction ℝ≥0 X] where
  cost : ℝ
  cost_nonneg : 0 ≤ cost
  actInput : P → Γ → E → E
  actPoint : P → Γ → X → X
  act_zero : ∀ p g, actPoint p g 0 = 0
  evaluate : P → X → X
  embed : P → X → X
  evaluate_zero : ∀ p, evaluate p 0 = 0
  embed_zero : ∀ p, embed p 0 = 0
  evaluate_smul : ∀ p (r : ℝ≥0) x,
    evaluate p (r • x) = r • evaluate p x
  embed_smul : ∀ p (r : ℝ≥0) x, embed p (r • x) = r • embed p x
  embed_dist : ∀ p x y, dist (embed p x) (embed p y) = dist x y
  radial_dist : ∀ (r : ℝ≥0) (x y : X),
    dist (r • x) (r • y) = (r : ℝ) * dist x y
  radial_zero : ∀ r : ℝ≥0, r • (0 : X) = 0
  low : P → ℕ → E → X
  high : P → ℕ → E → X
  displaced : P → ℕ → ℕ → E → X
  target : P → ℕ → E → X
  distribution : P → X → MeasureTheory.Measure ℝ
  low_zero : ∀ p e, low p 0 e = 0
  high_zero : ∀ p e, high p 0 e = 0
  link : ∀ p j e, target p j e = low p j e
  related : P → E → E → Prop
  regular : P → E → Prop
  defect : P → X → ℝ
  defect_zero : ∀ p, defect p 0 = 0
  rational : ℝ → ℝ → X → Prop
  rational_zero : ∀ r b, 0 ≤ r → 0 ≤ b → rational r b 0
  rational_mono : ∀ {r b r' b' x}, rational r b x →
    r ≤ r' → b ≤ b' → rational r' b' x
  rational_smul : ∀ {r b x}, rational r b x → ∀ c : ℝ≥0,
    rational ((c : ℝ) * r) ((c : ℝ) * b) (c • x)
  admissibleSet : Set E → Prop
  height : E → ℕ
  base : ℕ
  base_pos : 1 ≤ base
  liftExponent : ℕ → ℕ
  targetExponent : ℕ → ℕ
  exponent_mono : ∀ j, targetExponent j ≤ liftExponent j

namespace Geometry

variable (D : Geometry P E Γ X)

/-- A shift of zero selects the original high column. -/
def shifted (p : P) (r j : ℕ) : E → X :=
  match r with
  | 0 => D.high p j
  | k + 1 => D.displaced p k j

def Equivariant (p : P) (f : E → X) : Prop :=
  ∀ g e, f (D.actInput p g e) = D.actPoint p g (f e)

def Close (p : P) (b : ℝ) (f g : E → X) : Prop :=
  ∀ e e', D.related p e e' → dist (f e) (g e') ≤ b

def LocalColumn (s : Scale) (n a j r : ℕ) (F : ℝ)
    (y : P → E → X) (p : P) : Prop :=
  D.Close p (F * √(s.t * s.epsilon n a) * s.lam)
      (fun e => s.radial • D.low p j e) (y p) ∧
  D.Close p (F * √(s.t * s.epsilon n a) * s.lam)
      (y p) (fun e => s.radial • D.shifted p r j e) ∧
  ∀ e, D.regular p e →
    D.defect p (y p e) ≤ 2 * (F * s.epsilon n a * s.lam)

def LiftClose (b : ℝ) (u : X) (y : P → E → X)
    (V : Set E) (p : P) : Prop :=
  ∀ e ∈ V, dist (D.evaluate p u) (D.embed p (y p e)) ≤ b

-- Project 11 · P.M79179 · lines 32–33, P.M50577 · lines 94–98
open MeasureTheory in
/-- Conditions on each local target used by rational refinement. -/
def Refinable (y : P → E → X) : Prop :=
  ∀ p e, D.regular p e →
    (∀ k : ℕ, Integrable (fun t : ℝ => t ^ (2 * k)) (D.distribution p (y p e)) ∧
      (∫ t, t ^ (2 * k) ∂(D.distribution p (y p e))) ≤
        (Nat.doubleFactorial (2 * k - 1) : ℝ) * dist (y p e) 0 ^ (2 * k)) ∧
    dist (y p e) 0 ≤ 1 ∧ (∫ t, t ∂(D.distribution p (y p e))) = 0

def HeightBound (V : Set E) (k : ℕ) : Prop :=
  ∀ e ∈ V, D.height e ≤ D.base ^ k

/-- A column consists of local maps and simultaneous rational lifts. -/
def Round (s : Scale) (n a j r : ℕ) (F : ℝ) : Prop :=
  ∃ y : P → E → X,
    (∀ p, D.Equivariant p (y p)) ∧
    Outside D.cost (9 * F * s.epsilon n a)
      (D.LocalColumn s n a j r F y) ∧
    ∀ V : Set E, D.admissibleSet V →
      D.HeightBound V (D.liftExponent j) →
      ∃ u : X,
        D.rational (6 * F * s.lam * s.t ^ 2) (3 * F * s.lam ^ 255) u ∧
        Outside D.cost (9 * F * s.epsilon n a)
          (D.LiftClose (F * s.epsilon n a * s.lam) u y V)

def SelectedLift (s : Scale) (a j : ℕ) (V : Set E) : Prop :=
  ∃ G : X,
    D.rational (s.t + 1) (s.lam ^ 256) G ∧
    Outside D.cost (s.accuracy a)
      (D.LiftClose (s.accuracy a) G (fun p => D.target p j) V)

end Geometry

/-! ## Cyclic coordinates and local source data -/

/-- A coordinate chart records the finite support and its coordinate values. -/
structure Chart (E : Type*) (n : ℕ) (s : Scale) where
  name : ℕ → ℕ
  width : ℕ → ℕ
  support : Finset ℕ
  mem : ∀ i < n, name i ∈ support
  point : E → (k : ℕ) → Fin (width k)

namespace Chart

variable {n : ℕ} {s : Scale} (c : Chart E n s)

def enlarged : Finset ℕ :=
  insert (c.name n) c.support

def Coordinates :=
  (k : ↥c.enlarged) → Fin (c.width k.val)

def restrict (e : E) : c.Coordinates :=
  fun k => c.point e k.val

def cyclic (i : Fin n) (e : E) : ZMod (size n s i.val) :=
  ((c.point e (c.name i.val)).val : ZMod (size n s i.val))

end Chart

/-- The structural and numerical conditions for one local source. -/
structure SourceData {n : ℕ} {s : Scale} (D : Geometry P E Γ X)
    (c : Chart E n s) (p : P) (i : Fin n)
    (x : c.Coordinates → ZMod (size n s i.val))
    (z : X) (j : ℕ) (m : ℝ) (prime : P → ℕ) : Prop where
  projection : x ∘ c.restrict = c.cyclic i
  modulus : 2 ≤ size n s i.val
  fixedPoint : ∀ g : Γ,
    (∀ e, c.restrict (D.actInput p g e) = c.restrict e) →
      D.actPoint p g z = z
  primePower : 2 * (prime p : ℝ) ^ j ≤ m
  separation : m * s.J ^ 5 ≤ size n s i.val
  logarithm : Real.log (size n s i.val) ≤ s.J

/-- Data produced before the initial coordinate selection. -/
structure InitialSeed (D : Geometry P E Γ X) (n a : ℕ) (s : Scale) where
  chart : Chart E n s
  center : X
  localCenter : P → X
  prime : P → ℕ
  prime_pos : ∀ p, 1 ≤ prime p
  prime_bound : ∀ p, (prime p : ℝ) ^ n ≤ s.level 1
  fixedPoint : ∀ p g,
    (∀ e, chart.restrict (D.actInput p g e) = chart.restrict e) →
      D.actPoint p g (localCenter p) = localCenter p
  action_smul : ∀ p g (r : ℝ≥0) z,
    D.actPoint p g (r • z) = r • D.actPoint p g z
  rational : D.rational (2 * s.lam * s.t ^ 2) (s.lam ^ 5) center
  sourceGood : P → Prop
  periodic : P → Prop
  good : Outside D.cost (s.epsilon n a) (fun p =>
    dist (D.evaluate p center) (D.embed p (localCenter p)) ≤ s.tau n a ∧
    sourceGood p)
  period : Outside D.cost (s.epsilon n a) periodic

/-- Local construction and comparison results used for the initial step. -/
structure InitialRules (D : Geometry P E Γ X) (n a : ℕ) (s : Scale)
    (B : InitialSeed D n a s) where
  localMap : P → (E → X) → Prop
  upperSource : P → ℕ → Prop
  lowerSource : P → ℕ → Prop
  construct : ∀ (p : P) (i : Fin n)
    (x : B.chart.Coordinates → ZMod (size n s i.val)) (j : ℕ),
    SourceData D B.chart p i x (s.ratio • B.localCenter p) j
      (s.sourceScale n) B.prime →
    ∃ f : E → X, D.Equivariant p f ∧ localMap p f
  compare : ∀ (p : P) (i : Fin n)
    (x : B.chart.Coordinates → ZMod (size n s i.val)),
    x ∘ B.chart.restrict = B.chart.cyclic i →
    (∀ k < n, (size n s (k + 1) : ℝ) * s.J ^ 45 ≤ size n s k) →
    (∀ k, 2 ≤ size n s k) →
    s.sourceScale n * s.J ^ 5 ≤ size n s n →
    (n : ℝ) ≤ s.J →
    B.sourceGood p → B.periodic p →
    upperSource p (n - i.val) ∧ lowerSource p (n - i.val)
  lower : ∀ (p : P) (i : Fin n)
    (x : B.chart.Coordinates → ZMod (size n s i.val))
    (j : ℕ) (f : E → X), j ≤ n →
    SourceData D B.chart p i x (s.ratio • B.localCenter p) j
      (s.sourceScale n) B.prime →
    localMap p f → lowerSource p j →
    D.Close p (2 * s.tau n a + 1)
      (fun e => s.radial • D.low p j e) f
  upper : ∀ (p : P) (i : Fin n)
    (x : B.chart.Coordinates → ZMod (size n s i.val))
    (j : ℕ) (f : E → X), j ≤ n →
    SourceData D B.chart p i x (s.ratio • B.localCenter p) j
      (s.sourceScale n) B.prime →
    localMap p f → upperSource p j →
    D.Close p (4 * (n : ℝ) * (6 * s.tau n a) + 1)
      f (fun _ => 0)
  high_at_shift : ∀ p j e e', D.related p e e' →
    s.radial • D.shifted p j j e' = 0
  lift : ∀ (i : Fin n)
    (x : B.chart.Coordinates → ZMod (size n s i.val))
    (j : ℕ) (y : P → E → X), j ≤ n →
    (size n s i.val : ℝ) ≤ size n s 0 →
    D.rational ((s.ratio : ℝ) * (2 * s.lam * s.t ^ 2))
      ((s.ratio : ℝ) * s.lam ^ 5) (s.ratio • B.center) →
    (s.ratio : ℝ) * (2 * s.lam * s.t ^ 2) ≤ s.lam ^ 2 →
    (s.ratio : ℝ) * s.lam ^ 5 ≤ s.J →
    (∀ p, SourceData D B.chart p i x (s.ratio • B.localCenter p) j
      (s.sourceScale n) B.prime) →
    (∀ p, D.Equivariant p (y p) ∧ localMap p (y p)) →
    Outside D.cost (2 * s.epsilon n a) (fun p =>
      dist (D.evaluate p (s.ratio • B.center))
        (D.embed p (s.ratio • B.localCenter p)) ≤
          (s.ratio : ℝ) * s.tau n a ∧ upperSource p j) →
    Outside D.cost (2 * s.epsilon n a + 3 * s.lam⁻¹) (fun p =>
      ∀ e, D.regular p e →
        D.defect p (y p e) ≤
          (s.ratio : ℝ) * s.tau n a +
            4 * (n : ℝ) * (6 * s.tau n a) + 5) ∧
    ∀ V : Set E, D.admissibleSet V →
      D.HeightBound V (D.liftExponent j) →
      ∃ u : X,
        D.rational
          ((s.ratio : ℝ) * (2 * s.lam * s.t ^ 2) + s.lam * s.t ^ 2 + 2)
          ((s.ratio : ℝ) * s.lam ^ 5 + s.lam ^ 138) u ∧
        Outside D.cost (2 * s.epsilon n a + 2 * s.lam⁻¹)
          (D.LiftClose
            ((s.ratio : ℝ) * s.tau n a +
              4 * (n : ℝ) * (6 * s.tau n a) + 4) u y V)

-- Project 11 · P.M41983 · lines 91–196
open Classical in
/-- Construct the initial column at every index `j ≤ n`. -/
theorem initial_column {n a : ℕ} {s : Scale}
    (D : Geometry P E Γ X) (hadm : Admissible n a s)
    (prepare : ∃ B : InitialSeed D n a s,
      Nonempty (InitialRules D n a s B))
    (j : ℕ) (hj : j ≤ n) :
    D.Round s n a j j 1 := by
  obtain ⟨ht, he, hte, hlarge, hτ, hl, hlJ⟩ :=
    initial_scale_estimates hadm
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have ht1 : 1 ≤ s.t := by nlinarith
  have ht0 : 0 < s.t := by linarith
  have hl0 : 0 ≤ s.lam := by linarith
  have hJ : 1 ≤ s.J := (one_le_pow₀ hl).trans hlJ
  obtain ⟨hmono, hsize, hsep, hsourceSize, hlog, hnJ⟩ :=
    initial_size_estimates hadm hJ
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · -- Project 11 · P.M41983 · lines 105–117
    have hroot : 0 ≤ √(s.t * s.epsilon n a) * s.lam :=
      mul_nonneg (Real.sqrt_nonneg _) hl0
    have hbudget : 0 ≤ 9 * (1 : ℝ) * s.epsilon n a := by positivity
    refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
    · intro p g e
      exact (D.act_zero p g).symm
    · apply Outside.everywhere hbudget
      intro p
      refine ⟨?_, ?_, ?_⟩
      · intro e e' _
        change dist (s.radial • D.low p 0 e) (0 : X) ≤
          1 * √(s.t * s.epsilon n a) * s.lam
        simpa only [D.low_zero, D.radial_zero, dist_self, one_mul]
          using hroot
      · intro e e' _
        change dist (0 : X) (s.radial • D.high p 0 e') ≤
          1 * √(s.t * s.epsilon n a) * s.lam
        simpa only [D.high_zero, D.radial_zero, dist_self, one_mul]
          using hroot
      · intro e _
        change D.defect p 0 ≤ 2 * (1 * s.epsilon n a * s.lam)
        rw [D.defect_zero]
        positivity
    · intro V _ _
      refine ⟨0, D.rational_zero _ _ (by positivity) (by positivity),
        Outside.everywhere hbudget ?_⟩
      intro p e _
      change dist (D.evaluate p 0) (D.embed p 0) ≤
        1 * s.epsilon n a * s.lam
      rw [D.evaluate_zero, D.embed_zero, dist_self]
      positivity
  · -- Project 11 · P.M41983 · lines 118–151
    obtain ⟨B, ⟨R⟩⟩ := prepare
    let i : Fin n := ⟨n - j, by omega⟩
    have hij : n - i.val = j := by
      change n - (n - j) = j
      omega
    have hmem : B.chart.name i.val ∈ B.chart.enlarged :=
      Finset.mem_insert_of_mem (B.chart.mem i.val i.isLt)
    let x : B.chart.Coordinates → ZMod (size n s i.val) :=
      fun f => ((f ⟨B.chart.name i.val, hmem⟩).val :
        ZMod (size n s i.val))
    have hx : x ∘ B.chart.restrict = B.chart.cyclic i := rfl
    let ρ : ℝ≥0 := s.ratio
    have hρ : (ρ : ℝ) ≤ 2 := initial_radial_ratio_le_two hl ht1
    obtain ⟨hloBound, hupBound, hdefectBound, hliftBound,
      hradius, hheight, hR, hB, hinv, _⟩ :=
      initial_source_estimates ht hn0 he hte hlarge hτ hρ
    have hsrc : ∀ p, SourceData D B.chart p i x
        (ρ • B.localCenter p) j (s.sourceScale n) B.prime := by
      intro p
      refine ⟨hx, hsize i.val, ?_, ?_,
        hsourceSize i.val i.isLt.le, hlog i.val i.isLt.le⟩
      · intro g hg
        rw [B.action_smul, B.fixedPoint p g hg]
      · have hp : (1 : ℝ) ≤ B.prime p := by
          exact_mod_cast B.prime_pos p
        have hpj := (pow_le_pow_right₀ hp hj).trans
          ((B.prime_bound p).trans
            (hmono (show 1 ≤ 2 * n + 50 by omega)))
        unfold Scale.sourceScale
        exact mul_le_mul_of_nonneg_left hpj (by norm_num)
    -- Project 11 · P.M41983 · lines 152–166
    choose y hy using fun p => R.construct p i x j (hsrc p)
    have hlast := hsourceSize n le_rfl
    have hfirst : (size n s i.val : ℝ) ≤ size n s 0 := by
      unfold size
      rw [Nat.sub_zero]
      exact hmono (Nat.sub_le _ _)
    -- Project 11 · P.M41983 · lines 167–179
    have hgood : Outside D.cost (2 * s.epsilon n a) (fun p =>
        dist (D.evaluate p (ρ • B.center))
          (D.embed p (ρ • B.localCenter p)) ≤
            (ρ : ℝ) * s.tau n a ∧
        R.upperSource p j ∧ R.lowerSource p j) := by
      refine (Outside.combine D.cost_nonneg B.good B.period).mono
        (by nlinarith) ?_
      rintro p ⟨⟨hd, hab⟩, hper⟩
      obtain ⟨hup, hlo⟩ :=
        R.compare p i x hx hsep hsize hlast hnJ hab hper
      rw [hij] at hup hlo
      refine ⟨?_, hup, hlo⟩
      rw [D.evaluate_smul, D.embed_smul, D.radial_dist]
      exact mul_le_mul_of_nonneg_left hd ρ.property
    -- Project 11 · P.M41983 · lines 180–184
    obtain ⟨hdefect, hlifts⟩ :=
      R.lift i x j y hj hfirst (D.rational_smul B.rational ρ)
        hR (hB.trans hlJ) hsrc hy
        (hgood.mono le_rfl fun _ h => ⟨h.1, h.2.1⟩)
    have hlocalBudget :
        2 * s.epsilon n a + (2 * s.epsilon n a + 3 * s.lam⁻¹) ≤
          9 * (1 : ℝ) * s.epsilon n a := by nlinarith
    have hliftBudget :
        2 * s.epsilon n a + 2 * s.lam⁻¹ ≤
          9 * (1 : ℝ) * s.epsilon n a := by nlinarith
    -- Project 11 · P.M41983 · lines 185–196
    refine ⟨y, fun p => (hy p).1,
      (Outside.combine D.cost_nonneg hgood hdefect).mono
        hlocalBudget ?_, ?_⟩
    · rintro p ⟨⟨_, hup, hlo⟩, hzero⟩
      have lower := R.lower p i x j (y p) hj (hsrc p) (hy p).2 hlo
      have upper := R.upper p i x j (y p) hj (hsrc p) (hy p).2 hup
      refine ⟨?_, ?_, ?_⟩
      · intro e e' h
        simpa only [one_mul] using (lower e e' h).trans hloBound
      · intro e e' h
        change dist (y p e) (s.radial • D.shifted p j j e') ≤
          1 * √(s.t * s.epsilon n a) * s.lam
        rw [R.high_at_shift p j e e' h]
        simpa only [one_mul] using (upper e e' h).trans hupBound
      · intro e h
        simpa only [one_mul] using (hzero e h).trans hdefectBound
    · intro V hV hheightV
      obtain ⟨u, hu, hclose⟩ := hlifts V hV hheightV
      refine ⟨u, D.rational_mono hu (by simpa only [mul_one] using hradius) ?_,
        hclose.mono hliftBudget ?_⟩
      · simpa only [mul_one] using hheight
      · intro p hp e heV
        simpa only [one_mul] using (hp e heV).trans hliftBound

/-! ## Successor numerical estimates -/

-- Project 11 · P.M56764 · lines 11–13
private theorem zero_shift_eq (D : Geometry P E Γ X)
    (p : P) (j : ℕ) :
    D.shifted p 0 j = D.high p j := by
  simp only [Geometry.shifted, dite_eq_left, ite_eq_left]

-- Project 11 · P.M56764 · lines 15–16
private theorem logarithmic_loss_nonneg {η : ℝ}
    (h₀ : 0 ≤ η) (h₁ : η ≤ 3) :
    0 ≤ logarithmicLoss η := by
  unfold logarithmicLoss
  exact Real.log_nonneg ((one_le_div (by linarith)).2 (by linarith))

-- Project 11 · P.M56764 · lines 24–69
private theorem successor_scale_estimates {n a j : ℕ} {s : Scale}
    (h : Admissible n a s) (hj : j ≤ n) :
    1 ≤ s.t ∧ 0 < s.lam ∧ 1 ≤ s.theta a ∧
    0 < s.epsilon n a ∧
    0 < s.accuracy a ∧ s.accuracy a ≤ 1 ∧
    0 ≤ s.theta a ^ j * √(s.t * s.epsilon n a) ∧
    s.theta a ^ j * √(s.t * s.epsilon n a) * 10000 ≤
      s.accuracy a ^ 2 ∧
    s.theta a ^ j * s.epsilon n a ≤
      s.theta a ^ j * √(s.t * s.epsilon n a) ∧
    100 ≤ s.accuracy a * s.lam ∧
    s.theta a ^ j ≤ s.lam ∧ 3 ≤ s.lam := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have ht100 : 100 ≤ s.t := by nlinarith [h.large]
  have ht : 1 ≤ s.t := by linarith
  have ht0 : 0 < s.t := by linarith
  have hΘ : 1 ≤ s.theta a := by
    unfold Scale.theta
    exact one_le_pow₀ ht
  have hΘ0 : 0 < s.theta a := by linarith
  have hinv : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht
  have he : 0 < s.epsilon n a := by
    unfold Scale.epsilon Scale.accuracy
    positivity
  have he1 : s.epsilon n a ≤ 1 := by
    unfold Scale.epsilon Scale.accuracy
    exact pow_le_one₀ (by positivity) hinv
  have hsq : s.epsilon n a ≤ √(s.t * s.epsilon n a) := by
    apply Real.le_sqrt_of_sq_le
    calc
      s.epsilon n a ^ 2 = s.epsilon n a * s.epsilon n a := by ring
      _ ≤ s.t * s.epsilon n a :=
        mul_le_mul_of_nonneg_right (he1.trans ht) he.le
  have hpow : s.theta a ^ j ≤ s.theta a ^ n :=
    pow_le_pow_right₀ hΘ hj
  have hX : 0 ≤ s.theta a ^ j * √(s.t * s.epsilon n a) := by positivity
  have hunit :
      s.theta a ^ j * √(s.t * s.epsilon n a) * s.theta a ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_right hpow
      (Real.sqrt_nonneg (s.t * s.epsilon n a))
    calc
      s.theta a ^ j * √(s.t * s.epsilon n a) * s.theta a ≤
          s.theta a ^ n * √(s.t * s.epsilon n a) * s.theta a :=
        mul_le_mul_of_nonneg_right hm hΘ0.le
      _ = s.theta a ^ (n + 1) * √(s.t * s.epsilon n a) := by
        rw [pow_succ]; ring
      _ = 1 := h.normalization
  have hδ : 0 < s.accuracy a := by
    unfold Scale.accuracy
    positivity
  have hδ1 : s.accuracy a ≤ 1 := by
    unfold Scale.accuracy
    exact pow_le_one₀ (by positivity) hinv
  have hinverse : s.t ^ a * s.accuracy a = 1 := by
    unfold Scale.accuracy
    rw [← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow]
  have hid : s.theta a * s.accuracy a ^ 2 = s.t ^ 2 := by
    calc
      s.theta a * s.accuracy a ^ 2 =
          s.t ^ 2 * (s.t ^ a * s.accuracy a) ^ 2 := by
        unfold Scale.theta
        rw [pow_add, Nat.mul_comm 2 a, pow_mul]
        ring
      _ = s.t ^ 2 := by rw [hinverse]; ring
  have hXE :
      s.theta a ^ j * √(s.t * s.epsilon n a) * 10000 ≤
        s.accuracy a ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hunit (sq_nonneg (s.accuracy a))
    have htemp :
        s.theta a ^ j * √(s.t * s.epsilon n a) * s.t ^ 2 ≤
          s.accuracy a ^ 2 := by
      calc
        s.theta a ^ j * √(s.t * s.epsilon n a) * s.t ^ 2 =
            (s.theta a ^ j * √(s.t * s.epsilon n a) * s.theta a) *
              s.accuracy a ^ 2 := by
          rw [mul_assoc
            (s.theta a ^ j * √(s.t * s.epsilon n a))
            (s.theta a) (s.accuracy a ^ 2), hid]
        _ ≤ 1 * s.accuracy a ^ 2 := hm
        _ = s.accuracy a ^ 2 := one_mul _
    have ht2 : 10000 ≤ s.t ^ 2 := by nlinarith
    exact (mul_le_mul_of_nonneg_left ht2 hX).trans htemp
  have hscaled := mul_le_mul_of_nonneg_left hsq
    (show 0 ≤ s.theta a ^ j by positivity)
  have hexp : a + 1 ≤ s.exponentLimit := by
    have hmul := Nat.le_mul_of_pos_right (12 * a + 12)
      (show 0 < n + 1 by omega)
    have hexponent := h.exponent
    omega
  have hlam := h.scalePower (a + 1) hexp
  rw [pow_succ] at hlam
  have hδlam : 100 ≤ s.accuracy a * s.lam := by
    calc
      100 ≤ s.t := ht100
      _ = (s.t ^ a * s.accuracy a) * s.t := by
        rw [hinverse, one_mul]
      _ = s.accuracy a * (s.t ^ a * s.t) := by ring
      _ ≤ s.accuracy a * s.lam :=
        mul_le_mul_of_nonneg_left hlam hδ.le
  have hlam3 : 3 ≤ s.lam := by
    have hp := h.scalePower 1 (by omega)
    rw [pow_one] at hp
    linarith
  have hΘlam : s.theta a ^ j ≤ s.lam := by
    unfold Scale.theta
    rw [← pow_mul]
    apply h.scalePower
    have hm := Nat.mul_le_mul (show 2 * a + 2 ≤ 12 * a + 12 by omega)
      (show j ≤ n + 1 by omega)
    exact hm.trans h.exponent
  exact ⟨ht, by linarith, hΘ, he, hδ, hδ1, hX, hXE,
    hscaled, hδlam, hΘlam, hlam3⟩

-- Project 11 · P.M56764 · lines 76–93
private theorem successor_loss_estimates {n a j : ℕ} {s : Scale}
    (h : Admissible n a s) (hj : j ≤ n)
    (ht : 1 ≤ s.t) (hloss : 0 ≤ logarithmicLoss s.enlargedEta) :
    (j : ℝ) * logarithmicLoss s.enlargedEta ≤ 1 ∧
    (j : ℝ) * s.eta ≤ 1 ∧
    (j : ℝ) * (logarithmicLoss s.enlargedEta - logarithmicLoss s.eta) ≤
      s.accuracy a ^ 2 / 4 := by
  have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have ht0 : 0 < s.t := by linarith
  have hnt : (n : ℝ) + 1 ≤ s.t := by nlinarith [h.large]
  have hη : 0 ≤ s.eta := by
    unfold Scale.eta Scale.accuracy
    positivity
  have heta : (j : ℝ) * s.eta ≤ 1 := by
    calc
      (j : ℝ) * s.eta ≤ s.t * s.eta :=
        mul_le_mul_of_nonneg_right (by linarith) hη
      _ = s.t⁻¹ := by
        unfold Scale.eta Scale.accuracy
        rw [sq, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul]
      _ ≤ 1 := inv_le_one_of_one_le₀ ht
  refine ⟨(mul_le_mul_of_nonneg_right hj' hloss).trans h.lossBound,
    heta, ?_⟩
  rcases le_total 0
      (logarithmicLoss s.enlargedEta - logarithmicLoss s.eta) with hd | hd
  · exact (mul_le_mul_of_nonneg_right hj' hd).trans h.lossDifference
  · have hn := mul_nonpos_of_nonneg_of_nonpos hj0 hd
    nlinarith [sq_nonneg (s.accuracy a)]

-- Project 11 · P.M56764 · lines 94–114
private theorem successor_distance_estimates
    {D X Y δ l Δ : ℝ}
    (hD : 0 ≤ D) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hl : 0 < l)
    (hsmall : X * 10000 ≤ δ ^ 2) (hYX : Y ≤ X)
    (hdiff : Δ ≤ δ ^ 2 / 4)
    (hcomparison :
      D ^ 2 ≤ l ^ 2 * Δ +
        (X * l + 2 * (Y * l)) * (4 * l + (X * l + 2 * (Y * l)))) :
    D ≤ 3 / 5 * δ * l := by
  have hν : X * l + 2 * (Y * l) ≤ 3 * X * l := by
    nlinarith [mul_le_mul_of_nonneg_right hYX hl.le]
  have hX1 : X ≤ 1 := by
    nlinarith [pow_le_one₀ (n := 2) hδ.le hδ1]
  have hprod :
      (X * l + 2 * (Y * l)) * (4 * l + (X * l + 2 * (Y * l))) ≤
        3 * X * l * (4 * l + 3 * X * l) :=
    mul_le_mul hν (by linarith) (by positivity) (by positivity)
  have hquadratic :
      3 * X * l * (4 * l + 3 * X * l) ≤
        l ^ 2 * (21 / 10000 * δ ^ 2) := by
    calc
      3 * X * l * (4 * l + 3 * X * l) =
          l ^ 2 * (12 * X + 9 * X ^ 2) := by ring
      _ ≤ l ^ 2 * (21 * X) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg l)
        nlinarith [mul_le_mul_of_nonneg_left hX1 hX]
      _ ≤ l ^ 2 * (21 / 10000 * δ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg l)
        nlinarith
  have hdiff' := mul_le_mul_of_nonneg_left hdiff (sq_nonneg l)
  have hbound : D ^ 2 ≤ (3 / 5 * δ * l) ^ 2 := by
    calc
      D ^ 2 ≤ l ^ 2 * (δ ^ 2 / 4) +
          l ^ 2 * (21 / 10000 * δ ^ 2) :=
        hcomparison.trans (add_le_add hdiff' (hprod.trans hquadratic))
      _ ≤ (3 / 5 * δ * l) ^ 2 := by
        nlinarith [sq_nonneg (δ * l)]
  exact (pow_le_pow_iff_left₀ hD (by positivity) two_ne_zero).mp hbound

-- Project 11 · P.M56764 · lines 129–138
private theorem successor_budget_estimates {F ε X δ l : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hl : 0 < l)
    (hsmall : X * 10000 ≤ δ ^ 2)
    (hscaled : F * ε ≤ X) (hlarge : 100 ≤ δ * l)
    (haccuracy : 100 * δ ≤ 1) :
    9 * F * ε + 9 * F * ε ≤ δ / 100 ∧
    F * ε + 3 / 5 * δ ≤ 61 / 100 * δ ∧
    9 * F * ε + 9 * F * ε ≤ δ ∧
    F * ε + 3 / 5 * δ + l⁻¹ ≤ δ ∧
    δ ≤ 1 / 100 := by
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  have hinv : 100 * l⁻¹ ≤ δ := by
    apply le_of_mul_le_mul_right _ hl
    rw [mul_assoc, inv_mul_cancel₀ hl.ne', mul_one]
    exact hlarge
  have hcost : 9 * F * ε + 9 * F * ε ≤ δ / 100 := by nlinarith
  have herr : F * ε + 3 / 5 * δ ≤ 61 / 100 * δ := by nlinarith
  exact ⟨hcost, herr, by nlinarith, by nlinarith, by nlinarith⟩

-- Project 11 · P.M56764 · lines 139–143
private theorem successor_height_estimates {l F : ℝ}
    (hl : 0 < l) (hl3 : 3 ≤ l) (hF : F ≤ l) :
    l⁻¹ * (3 * F * l ^ 255) ≤ l ^ 256 := by
  have hp : 0 ≤ l ^ 255 := by positivity
  calc
    l⁻¹ * (3 * F * l ^ 255) ≤ l⁻¹ * (3 * l * l ^ 255) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by nlinarith) hp
    _ = 3 * l ^ 255 := by
      rw [← div_eq_inv_mul]
      apply (div_eq_iff hl.ne').2
      ring
    _ ≤ l * l ^ 255 := mul_le_mul_of_nonneg_right hl3 hp
    _ = l ^ 256 := by ring

/-! ## Successor comparison and lift refinement -/

/-- The local squared-distance inequality and the rational refinement step. -/
structure SuccessorRules (D : Geometry P E Γ X)
    (n a : ℕ) (s : Scale) where
  regular : ∀ (V : Set E) (j : ℕ), j ≤ n →
    D.admissibleSet V → D.HeightBound V (D.targetExponent j) →
    ∀ p e, e ∈ V → D.regular p e
  compare : ∀ (p : P) (j : ℕ) (f : E → X), j ≤ n →
    (j : ℝ) * logarithmicLoss s.enlargedEta ≤ 1 →
    (j : ℝ) * s.eta ≤ 1 →
    D.Equivariant p f →
    D.Close p (s.theta a ^ j * √(s.t * s.epsilon n a) * s.lam)
      (fun e => s.radial • D.low p j e) f →
    D.Close p (s.theta a ^ j * √(s.t * s.epsilon n a) * s.lam)
      f (fun e => s.radial • D.high p j e) →
    (∀ e, D.regular p e →
      D.defect p (f e) ≤ 2 * (s.theta a ^ j * s.epsilon n a * s.lam)) →
    ∀ e, D.regular p e →
      dist (f e) (s.radial • D.low p j e) ^ 2 ≤
        (s.radial : ℝ) ^ 2 *
          ((j : ℝ) * (logarithmicLoss s.enlargedEta - logarithmicLoss s.eta)) +
        (s.theta a ^ j * √(s.t * s.epsilon n a) * s.lam +
          2 * (s.theta a ^ j * s.epsilon n a * s.lam)) *
        (4 * s.lam +
          (s.theta a ^ j * √(s.t * s.epsilon n a) * s.lam +
            2 * (s.theta a ^ j * s.epsilon n a * s.lam)))
  target_conditions : ∀ j, j ≤ n → D.Refinable (fun p => D.target p j)
  -- P.M50577:94–98 with c = 1, specialized to this scale. The first
  -- rational bound becomes t + 1. The height bound H and cost b persist.
  refineLift : ∀ (V : Set E) (y : P → E → X) (u : X) (b r R H : ℝ),
    D.Refinable y → D.admissibleSet V → b < 1 → r ≤ 1 / 2 →
    D.rational R H u → Outside D.cost b (D.LiftClose r u y V) →
    ∃ G : X, D.rational (s.t + 1) H G ∧
      Outside D.cost b (D.LiftClose (r + s.lam⁻¹) G y V)

-- Project 11 · P.M56764 · lines 18–143
open Classical in
/-- Recover a rational lift from the completed column at index `j`. -/
theorem successor_column {n a : ℕ} {s : Scale}
    (D : Geometry P E Γ X) (hadm : Admissible n a s)
    (R : SuccessorRules D n a s)
    (j : ℕ) (hj : j ≤ n)
    (round : D.Round s n a j (j - j) (s.theta a ^ j))
    (V : Set E) (hV : D.admissibleSet V)
    (hheight : D.HeightBound V (D.targetExponent j)) :
    D.SelectedLift s a j V := by
  -- Project 11 · P.M56764 · lines 21–32
  obtain ⟨y, heqv, hcolumn, hlifts⟩ := round
  have hheight' : D.HeightBound V (D.liftExponent j) := by
    intro e he
    exact (hheight e he).trans
      (Nat.pow_le_pow_right D.base_pos (D.exponent_mono j))
  obtain ⟨u, hu, hlift⟩ := hlifts V hV hheight'
  -- Project 11 · P.M56764 · lines 33–69
  obtain ⟨ht, hl, hΘ, he, hδ, hδ1, hX, hsmall, hscaled,
    hlarge, hΘlam, hl3⟩ := successor_scale_estimates hadm hj
  have ht0 : 0 < s.t := by linarith
  have hΘ0 : 0 < s.theta a := by linarith
  have hr : (s.radial : ℝ) = s.lam :=
    Real.coe_toNNReal _ hl.le
  have hη0 : 0 ≤ s.eta := by
    unfold Scale.eta Scale.accuracy
    positivity
  have hη1 : s.eta ≤ 1 := by
    unfold Scale.eta Scale.accuracy
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  have hden : (1 : ℝ) ≤ s.denominator := by
    exact_mod_cast hadm.denominator
  have hden0 : (0 : ℝ) < s.denominator := by linarith
  have hfrac : (2 : ℝ) / s.denominator ≤ 2 :=
    div_le_self (by norm_num) hden
  have henlarged0 : 0 ≤ s.enlargedEta := by
    unfold Scale.enlargedEta
    exact add_nonneg hη0 (by positivity)
  have henlarged3 : s.enlargedEta ≤ 3 := by
    unfold Scale.enlargedEta
    linarith
  -- Project 11 · P.M56764 · lines 70–93
  have hloss := logarithmic_loss_nonneg henlarged0 henlarged3
  obtain ⟨hlossj, hηj, hdiff⟩ :=
    successor_loss_estimates hadm hj ht hloss
  have hkey : ∀ p,
      D.LocalColumn s n a j (j - j) (s.theta a ^ j) y p →
      ∀ e, D.regular p e →
        dist (y p e) (s.radial • D.low p j e) ≤
          3 / 5 * s.accuracy a * s.lam := by
    rintro p ⟨hlo, hup, hν⟩ e he'
    have hup' :
        D.Close p (s.theta a ^ j * √(s.t * s.epsilon n a) * s.lam)
          (y p) (fun e => s.radial • D.high p j e) := by
      simpa only [Nat.sub_self, zero_shift_eq D p j] using hup
    have hcomparison :=
      R.compare p j (y p) hj hlossj hηj (heqv p) hlo hup' hν e he'
    rw [hr] at hcomparison
    -- Project 11 · P.M56764 · lines 94–114
    exact successor_distance_estimates dist_nonneg hX
      (show 0 ≤ s.theta a ^ j * s.epsilon n a by positivity)
      hδ hδ1 hl hsmall hscaled hdiff hcomparison
  -- Project 11 · P.M56764 · lines 115–128
  have hr0 : s.radial ≠ 0 := by
    intro hz
    rw [hz, NNReal.coe_zero] at hr
    linarith
  have hscaledLift :
      Outside D.cost
        (9 * s.theta a ^ j * s.epsilon n a +
          9 * s.theta a ^ j * s.epsilon n a)
        (D.LiftClose
          (s.theta a ^ j * s.epsilon n a + 3 / 5 * s.accuracy a)
          (s.radial⁻¹ • u) (fun p => D.target p j) V) := by
    refine (Outside.combine D.cost_nonneg hlift hcolumn).mono le_rfl ?_
    rintro p ⟨hp₁, hp₂⟩ e heV
    have hreg := R.regular V j hj hV hheight p e heV
    have hnear := hkey p hp₂ e hreg
    have hembed :
        dist (D.embed p (y p e))
          (s.radial • D.embed p (D.low p j e)) ≤
          3 / 5 * s.accuracy a * s.lam := by
      rw [← D.embed_smul, D.embed_dist]
      exact hnear
    have htriangle :
        dist (D.evaluate p u) (s.radial • D.embed p (D.low p j e)) ≤
          s.theta a ^ j * s.epsilon n a * s.lam +
            3 / 5 * s.accuracy a * s.lam :=
      (dist_triangle _ (D.embed p (y p e)) _).trans
        (add_le_add (hp₁ e heV) hembed)
    have hradial := D.radial_dist s.radial
      (s.radial⁻¹ • D.evaluate p u) (D.embed p (D.low p j e))
    rw [smul_smul, mul_inv_cancel₀ hr0, one_smul, hr] at hradial
    change dist (D.evaluate p (s.radial⁻¹ • u))
      (D.embed p (D.target p j e)) ≤
        s.theta a ^ j * s.epsilon n a + 3 / 5 * s.accuracy a
    rw [D.link, D.evaluate_smul]
    apply le_of_mul_le_mul_left _ hl
    calc
      s.lam * dist (s.radial⁻¹ • D.evaluate p u)
          (D.embed p (D.low p j e)) =
          dist (D.evaluate p u)
            (s.radial • D.embed p (D.low p j e)) := hradial.symm
      _ ≤ s.theta a ^ j * s.epsilon n a * s.lam +
          3 / 5 * s.accuracy a * s.lam := htriangle
      _ = s.lam *
          (s.theta a ^ j * s.epsilon n a + 3 / 5 * s.accuracy a) := by
        ring
  -- Project 11 · P.M56764 · lines 129–138
  obtain ⟨hcost, herr, hfinalCost, hfinalError, haccuracy⟩ :=
    successor_budget_estimates hδ hδ1 hl hsmall hscaled hlarge
      hadm.accuracyBound
  -- Dividing by the radial scale acts on both rational bounds.
  -- It does not by itself give the target t + 1.
  have hu' := D.rational_smul hu s.radial⁻¹
  obtain ⟨G, hG, hclose⟩ :=
    R.refineLift V (fun p => D.target p j) (s.radial⁻¹ • u)
      (9 * s.theta a ^ j * s.epsilon n a +
        9 * s.theta a ^ j * s.epsilon n a)
      (s.theta a ^ j * s.epsilon n a + 3 / 5 * s.accuracy a)
      _ _ (R.target_conditions j hj) hV
      (by linarith only [hcost, haccuracy]) (by linarith only [herr, haccuracy])
      hu' hscaledLift
  have hfinalHeight := successor_height_estimates hl hl3 hΘlam
  refine ⟨G, D.rational_mono hG le_rfl ?_,
    hclose.mono hfinalCost ?_⟩
  · rw [NNReal.coe_inv, hr]
    exact hfinalHeight
  · intro p hp e heV
    exact (hp e heV).trans hfinalError

end RationalAbcReading.Lifts.ColumnInduction
