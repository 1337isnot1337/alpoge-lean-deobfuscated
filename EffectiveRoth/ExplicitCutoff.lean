import EffectiveRoth.Basic
import EffectiveRoth.WitnessParameters
import EffectiveRoth.WitnessSpecs
import EffectiveRoth.EliminationBridge
import EffectiveRoth.Exponents
import RationalAbc.Growth
import RationalAbc.Height
import RationalAbc.PrimeSelection
import RationalAbc.WeightedPoint.Vanishing

/-!
# Explicit cutoffs and binary-form-to-Roth assembly

Reading edition of project 11:
- `P.M05058` (lines 23–24, 28), `P.M10391` (lines 36–87), `P.M74725` (lines 10–20):
  witness level, scaled cutoffs, and nonvanishing witness predicates
- `P.M02176` (lines 12–46, 62–68): witness level bounds, binary-form exponent shifts,
  monotonicity, and assembly from prime selection and witness existence
- `P.M00090` (lines 6–142): explicit exponential bounds on the witness level,
  uniform prime selection cutoff `heightEnvelope explicitGrowth 3 2`, and the
  public Roth cutoff `2 ^ (2 ^ 64 * (t + 1) ^ 6 * (Nat.log 2 (d * (t + 1)) + 2) ^ 5)`
-/

open MvPolynomial
open RationalAbcReading
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Certificates
open RationalAbcReading.WeightedPoint

noncomputable section

namespace EffectiveRothReading

-- Project 11 · P.M10391 · lines 75–77
/-- Family of binary form bounds parameterized by an arbitrary admissibility predicate `adm`. -/
def BinaryFormFamilyBoundFor (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsSquarefreeForm d F →
      BinaryFormBound d κ (1 / ((t : ℝ) + 1)) (C n d t) F

-- Project 11 · P.M05058 · lines 23–24, 28
/-- Polynomial relation `X₂ - Φ(X₀, X₁)` in three variables. -/
def relationForm (Φ : MvPolynomial (Fin 2) ℤ) : Unit → MvPolynomial (Fin 3) ℤ :=
  fun _ => X 2 - rename (Fin.castSucc : Fin 2 → Fin 3) Φ

/-- Evaluation triple `(x, y, Φ(x, y))` in `Fin 3 → ℤ`. -/
def evalTriple (Φ : MvPolynomial (Fin 2) ℤ) (x y : ℤ) : Fin 3 → ℤ :=
  ![x, y, evalForm Φ x y]

-- Project 11 · P.M10391 · lines 36–66
/-- Linear forms used across the two stages of the nonvanishing witness. -/
def shearFactorForm : ℕ → Fin 2 → MvPolynomial (Fin 3) ℤ
  | 0 => ![X 1, 1]
  | _ + 1 => ![X 0, X 1]

/-- Exponents applied to `shearFactorForm` at each stage. -/
def shearFactorExp (K g : ℕ) : ℕ → Fin 2 → ℕ
  | 0 => ![K, 0]
  | _ + 1 => ![g, g]

/-- Two-stage weight threshold selector. -/
def stageWeightPair (γ₀ γ₁ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | _ + 1 => γ₁

/-- Witness existence predicate for squarefree binary forms with `F(1, 0) ≠ 0`. -/
def WitnessExistsProp (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, IsSquarefreeForm d F → evalForm F 1 0 ≠ 0 →
    ∃ D : ℤ, D ≠ 0 ∧ integerLogHeight D ≤ k * (1 + Real.log (formNorm F)) ∧
    ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → evalForm F x y ≠ 0 →
    ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * D →
    ∀ (lam s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ lam → 0 ≤ s →
      0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam →
      0 ≤ τ 1 → τ 1 ≤ (1 + s) * lam →
      0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
      NonvanishingWitnessAt p n k K h F x y τ
        (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))

/-- Arithmetic side conditions relating the auxiliary witness parameters. -/
def ParamConditionProp (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  1 ≤ t₀ ∧ 1 ≤ h ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧
    0 ≤ κ ∧ κ * ((t₀ : ℝ) - 1) ≤ K + e + 1 ∧
    (e : ℝ) + 1 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1)

-- Project 11 · P.M74725 · lines 17–20
/-- Parameter selection supplying `ParamConditionProp` and `WitnessExistsProp` at level `k n d t`. -/
def WitnessParamsExist (k : ℕ → ℕ → ℕ → ℕ) (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, ParamConditionProp n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      WitnessExistsProp n d (k n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

-- Project 11 · P.M10391 · lines 84–87
/-- Deriving `PositiveInputBound` at `scaledCutoff J₀ Q k` from a witness and prime selection. -/
def PositiveBoundFromSelection : Prop :=
  ∀ (n d k K h e t₀ J₀ Q : ℕ) (κ : ℝ), 3 ≤ d →
    ParamConditionProp n d k K h e t₀ κ → WitnessExistsProp n d k K h e t₀ κ →
    PrimeSelection terminalVanishing (Fin 3) Unit (Fin 2) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, IsSquarefreeForm d F → evalForm F 1 0 ≠ 0 →
      PositiveInputBound d κ (scaledCutoff J₀ Q k) F

-- Project 11 · P.M02176 · lines 12–18
/-- Basic lower bounds on `witnessLevel n d t`. -/
theorem witnessLevel_bounds (n d t : ℕ) :
    n ≤ witnessLevel n d t ∧ 3 ≤ witnessLevel n d t ∧ 4 * (d + 2) ≤ witnessLevel n d t := by
  unfold witnessLevel paramH
  generalize elimBound (2 * (n - 1)) (paramE n d t) = a
  generalize paramK n d t = b
  generalize paramE n d t = c
  omega

-- Project 11 · P.M02176 · lines 20–26
/-- Moves the slack parameter `β` into `κ` inside `BinaryFormBound`. -/
theorem binary_form_bound_shift {d : ℕ} {κ β C : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    (h : BinaryFormBound d (κ + β) 0 C F) : BinaryFormBound d κ β C F := by
  intro x y hxy hm hH
  have e : (d : ℝ) - κ - β = d - (κ + β) - 0 := by ring
  rw [e]
  exact h x y hxy hm hH

-- Project 11 · P.M02079 · lines 12–22
private theorem log_formNorm_nonneg (F : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (formNorm F) := by
  rcases eq_or_ne F 0 with rfl | hF
  · simp [formNorm]
  · exact Real.log_nonneg (one_le_formNorm hF)

-- Project 11 · P.M02176 · lines 28–35
/-- Monotonicity of `BinaryFormBound` in the error parameter `β` when `0 ≤ C`. -/
theorem binary_form_bound_mono {d : ℕ} {κ β β' C : ℝ} {F : MvPolynomial (Fin 2) ℤ}
    (hC : 0 ≤ C) (hβ : β' ≤ β) (h : BinaryFormBound d κ β' C F) :
    BinaryFormBound d κ β C F := by
  intro x y hxy hm hH
  have hL := log_formNorm_nonneg F
  have h0 : 0 ≤ Real.log (maxCoord x y) := le_trans (mul_nonneg hC (by linarith)) hH
  have h1 := h x y hxy hm hH
  nlinarith [mul_nonneg (sub_nonneg.2 hβ) h0]

-- Project 11 · P.M02176 · lines 37–46
/-- Assembles a `BinaryFormFamilyBoundFor` from prime selection, witness parameter selection,
the positive-input bound, and shear extension. -/
theorem binary_form_family_of_selection_and_witness {adm : ℕ → ℕ → ℝ → Prop} {J₀ Q : ℕ → ℕ → ℕ}
    (hC : ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d →
      PrimeSelection terminalVanishing (Fin 3) Unit (Fin 2) n 2 (witnessLevel n d t)
        (J₀ n (witnessLevel n d t)) (Q n (witnessLevel n d t)))
    (hP : WitnessParamsExist witnessLevel adm) (hL : PositiveBoundFromSelection)
    (hS : ShearExtension) :
    BinaryFormFamilyBoundFor adm fun n d t =>
      shearCutoff (scaledCutoff (J₀ n (witnessLevel n d t)) (Q n (witnessLevel n d t))
        (witnessLevel n d t)) d := by
  intro n d t hn hd κ hκ hβ F hF
  obtain ⟨K, h, e, t₀, hG, hN⟩ := hP n d t hn hd κ hκ hβ
  exact binary_form_bound_shift (hS d _ _ hd
    (fun F' hF' ha => hL n d _ K h e t₀ _ _ _ hd hG hN (hC n d t hn hd) F' hF' ha) F hF)

-- Project 11 · P.M02176 · lines 62–68
/-- Converts a quantitative `RothBoundFamily C` into `QualitativeRoth`. -/
theorem qualitativeRoth_of_family {C : ℕ → ℕ → ℕ} (h : RothBoundFamily C) : QualitativeRoth := by
  intro d hd ε hε _
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  refine ⟨C d t, fun f hf hirr α hα x y hy hY => ?_⟩
  have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))
    (h d t hd f hf hirr α hα x y hy hY)

-- Project 11 · P.M00090 · lines 101–102
/-- Uniform prime selection cutoff `heightEnvelope explicitGrowth 3 2`. -/
abbrev uniformCutoff : ℕ → ℕ → ℕ := heightEnvelope explicitGrowth 3 2

-- Project 11 · P.M00090 · lines 6–23
section BinaryPowers
variable {x y a b : ℕ}
private theorem mul_le_two_pow (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add 2 a b).symm
private theorem pow_le_two_pow (h : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) :=
  (Nat.pow_le_pow_left h k).trans_eq (pow_mul 2 a k).symm
private theorem raise_exponent (h : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  h.trans (Nat.pow_le_pow_right two_pos hab)
private theorem add_le_two_pow (h : x ≤ 2 ^ a) (h' : y ≤ 2 ^ b) (hab : b ≤ a) :
    x + y ≤ 2 ^ (a + 1) := by
  have := raise_exponent h' hab
  rw [pow_succ]
  omega
private theorem succ_le_two_pow (h : x ≤ 2 ^ a) : x + 1 ≤ 2 ^ (a + 1) :=
  add_le_two_pow h (b := 0) le_rfl (Nat.zero_le a)
end BinaryPowers

private theorem id_le_two_pow (x : ℕ) : x ≤ 2 ^ x := Nat.lt_two_pow_self.le

-- Project 11 · P.M00090 · lines 25–73
/-- Explicit exponential upper bound on `uniformCutoff n k = heightEnvelope explicitGrowth 3 2 n k`. -/
theorem uniformCutoff_le_two_pow {n k P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n)
    (hnPow : n ≤ 2 ^ (5 * P)) (hk : k ≤ 2 ^ (45 * (P * n))) :
    uniformCutoff n k ≤ 2 ^ (2 ^ 51 * (P ^ 2 * n ^ 2 * n)) := by
  simp only [uniformCutoff, heightEnvelope, squareEnvelope, amplifiedGrowth, scaledGrowth,
    amplificationFactor]
  rw [show (2 * 2 + 3) * ((4 * 2 + 2) * 3) = 210 from rfl]
  have u : 26 * P ≤ P * n := by nlinarith
  have v : 3 * (P * n * n) ≤ P ^ 2 * n ^ 2 := by nlinarith [Nat.zero_le (P * n * n)]
  have v' : P * n ≤ P * n * n := Nat.le_mul_of_pos_right _ (by omega)
  have hk8 := pow_le_two_pow hk 8
  have hX : 2 * (1000 * k ^ 8) + 2 ≤ 2 ^ (361 * (P * n)) :=
    raise_exponent
      (add_le_two_pow (mul_le_two_pow (show 2 ≤ 2 ^ 1 by norm_num)
        (mul_le_two_pow (show 1000 ≤ 2 ^ 10 by norm_num) hk8))
        (show 2 ≤ 2 ^ 1 by norm_num) (by omega))
      (by omega)
  have hR : (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) ≤
      2 ^ (1668542 * (P * n * n)) :=
    raise_exponent (pow_le_two_pow hX _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4622 * n by omega)).trans_eq (by ring))
  have hE : inputScale 2 (1000 * k ^ 8) ≤ 2 ^ (7220 * (P * n)) :=
    raise_exponent (pow_le_two_pow hX _) (by omega)
  have hD : auxiliaryHeight 210 n (inputScale 2 (1000 * k ^ 8)) ≤
      2 ^ (2130000 * (P ^ 2 * n ^ 2)) := by
    have hb := mul_le_two_pow (show 210 ≤ 2 ^ 8 by norm_num) hnPow
    have hd : logRadius (210 * n) ^ 2 ≤ 78 * P :=
      (logRadius_sq_le (mul_le_two_pow (show 6 ≤ 2 ^ 3 by norm_num) hb)).trans (by omega)
    have hl : Nat.log 2 n + 2 ≤ 6 * P := by
      have := (Nat.log_mono_right (b := 2) hnPow).trans_eq (Nat.log_pow one_lt_two _)
      omega
    have h₁ : 210 * (Nat.log 2 n + 2) * n ^ 2 * logRadius (210 * n) ^ 2 ≤
        98280 * (P ^ 2 * n ^ 2) :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)) hd).trans_eq (by ring)
    have h₂ := raise_exponent (b := 28890 * (P * n))
      (mul_le_two_pow (mul_le_two_pow (mul_le_two_pow (mul_le_two_pow
        (show 128 ≤ 2 ^ 7 by norm_num) (pow_le_two_pow hnPow 3))
        (hd.trans (id_le_two_pow _))) (pow_le_two_pow hb 4)) (pow_le_two_pow hE 4))
      (by omega)
    have h₃ : 28890 * (P * n) * (210 * n) = 6066900 * (P * n * n) := by ring
    exact raise_exponent
      (mul_le_two_pow (mul_le_two_pow (show 4 ≤ 2 ^ 2 by norm_num)
        (Nat.pow_le_pow_right two_pos h₁)) (pow_le_two_pow h₂ _))
      (by omega)
  generalize (2 * (1000 * k ^ 8) + 2) ^ ((4 * 2 + 14) * (210 * n) + 10 * (2 + 2)) = R at hR ⊢
  generalize auxiliaryHeight 210 n (inputScale 2 (1000 * k ^ 8)) = D at hD ⊢
  have hN2 : n ^ 2 ≤ P ^ 2 * n ^ 2 := Nat.le_mul_of_pos_left _ (by positivity)
  generalize P ^ 2 * n ^ 2 = W at *
  have hQ := raise_exponent (b := 2 ^ 32 * W)
    (mul_le_two_pow (pow_le_two_pow (mul_le_two_pow (show 100 ≤ 2 ^ 7 by norm_num)
      (pow_le_two_pow (mul_le_two_pow (succ_le_two_pow hR) (pow_le_two_pow hD 2)) 3)) 200)
      (pow_le_two_pow (show 3 ≤ 2 ^ 2 by norm_num) (100 * n ^ 2)))
    (by omega)
  have hK : growthParameter n * 530 ≤ 2 ^ 17 * n := by
    unfold growthParameter orderCutoff
    omega
  have hL : explicitGrowth n ((R + 1) * D ^ 2) ≤ 2 ^ (2 ^ 49 * (W * n)) :=
    raise_exponent (pow_le_two_pow hQ _) ((Nat.mul_le_mul_left _ hK).trans_eq (by ring))
  have hW : W ≤ W * n := Nat.le_mul_of_pos_right W (by omega)
  exact raise_exponent
    (pow_le_two_pow (mul_le_two_pow (mul_le_two_pow (show 10 ^ 4 ≤ 2 ^ 14 by norm_num) hk8)
      (succ_le_two_pow (mul_le_two_pow (succ_le_two_pow hL) hR))) 2)
    (by omega)

-- Project 11 · P.M00090 · lines 75–96
/-- Explicit exponential upper bound on `witnessLevel n d (paramT t)`. -/
theorem witnessLevel_le_two_pow {n d t P : ℕ} (hP : 3 ≤ P) (hn : 26 ≤ n)
    (hnPow : n ≤ 2 ^ (5 * P)) (hd : d ≤ 2 ^ P) (hdt : d * (t + 1) ≤ 2 ^ P) :
    witnessLevel n d (paramT t) ≤ 2 ^ (45 * (P * n)) := by
  have u : 26 * P ≤ P * n := by nlinarith
  have he : paramE n d (paramT t) ≤ 2 ^ (9 + 5 * P + P + P) :=
    (show paramE n d (paramT t) = 384 * n * d * (d * (t + 1)) by
      unfold paramE paramT; ring).trans_le
      (mul_le_two_pow (mul_le_two_pow (mul_le_two_pow (show 384 ≤ 2 ^ 9 by norm_num) hnPow) hd) hdt)
  have hn4 := mul_le_two_pow (show 4 ≤ 2 ^ 2 by norm_num) hnPow
  have hE : elimBound (2 * (n - 1)) (paramE n d (paramT t)) ≤ 2 ^ (44 * (P * n)) :=
    raise_exponent (pow_le_two_pow (raise_exponent (b := 11 * P)
      ((show _ ≤ _ + 4 * n by omega).trans (add_le_two_pow he hn4 (by omega))) (by omega)) _)
      ((Nat.mul_le_mul_left _ (show _ ≤ 4 * n by omega)).trans_eq (by ring))
  have hK : paramK n d (paramT t) ≤ 2 ^ (44 * (P * n)) :=
    raise_exponent (mul_le_two_pow (mul_le_two_pow ((Nat.sub_le d 1).trans hd)
      ((show n + 2 ≤ 4 * n by omega).trans hn4)) (succ_le_two_pow he)) (by omega)
  have h₁ := raise_exponent (b := 44 * (P * n)) hn4 (by omega)
  have h₂ := raise_exponent (b := 44 * (P * n)) he (by omega)
  have h₃ := raise_exponent (b := 44 * (P * n))
    (mul_le_two_pow (show 8 ≤ 2 ^ 3 by norm_num) (succ_le_two_pow (succ_le_two_pow hd)))
    (by omega)
  refine raise_exponent (a := 44 * (P * n) + 5) ?_ (by omega)
  unfold witnessLevel paramH
  rw [pow_add]
  omega

-- Project 11 · P.M00090 · lines 98–142
/-- The assembled Roth cutoff is bounded above by `publicRothCutoff d t` for all `d ≥ 2` and `t`. -/
theorem rothCutoff_le_publicRothCutoff (d t : ℕ) (hd : 2 ≤ d) :
    rothCutoff (fun m e s =>
      shearCutoff (scaledCutoff (uniformCutoff m (witnessLevel m e s))
        (uniformCutoff m (witnessLevel m e s)) (witnessLevel m e s)) e) d t ≤
      publicRothCutoff d t := by
  have hdt := (Nat.lt_pow_succ_log_self one_lt_two (d * (t + 1))).le
  have d₁ : d ≤ d * (t + 1) := Nat.le_mul_of_pos_right d t.succ_pos
  have t₁ : t + 1 ≤ d * (t + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have l₁ : 1 ≤ Nat.log 2 d := Nat.log_pos one_lt_two hd
  have l₂ : Nat.log 2 d ≤ Nat.log 2 (d * (t + 1)) := Nat.log_mono_right d₁
  have sq : 1 ≤ (t + 1) ^ 2 := Nat.one_le_pow _ _ t.succ_pos
  obtain ⟨P, hP_eq⟩ : ∃ P, P = Nat.log 2 (d * (t + 1)) + 2 := ⟨_, rfl⟩
  have hP : 3 ≤ P := by omega
  replace hdt : d * (t + 1) ≤ 2 ^ P := raise_exponent hdt (by omega)
  have n₁ : 26 ≤ paramN d t := by unfold paramN; nlinarith
  have n₂ : paramN d t ≤ 12 * P * (t + 1) ^ 2 := by unfold paramN; nlinarith
  have hnPow : paramN d t ≤ 2 ^ (5 * P) :=
    raise_exponent (n₂.trans (mul_le_two_pow
      (mul_le_two_pow (show 12 ≤ 2 ^ 4 by norm_num) (id_le_two_pow P))
      (pow_le_two_pow (t₁.trans hdt) 2))) (by omega)
  have hk := witnessLevel_le_two_pow hP n₁ hnPow (d₁.trans hdt) hdt
  have hB := uniformCutoff_le_two_pow hP n₁ hnPow hk
  have top : P ^ 2 * paramN d t ^ 2 * paramN d t ≤ 1728 * ((t + 1) ^ 6 * P ^ 5) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left n₂ 2)) n₂).trans_eq (by ring)
  have low : P * paramN d t ≤ P ^ 2 * paramN d t ^ 2 * paramN d t :=
    Nat.mul_le_mul_right _ ((Nat.le_self_pow two_ne_zero P).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))
  have u : 26 * P ≤ P * paramN d t := by nlinarith
  have hd4 : d + 4 ≤ 2 ^ (P + 1) :=
    add_le_two_pow (d₁.trans hdt) (show 4 ≤ 2 ^ 2 by norm_num) (by omega)
  have d₂ : d + 2 ≤ 2 ^ (P + 1) := by omega
  rw [publicRothCutoff, ← hP_eq, mul_assoc]
  exact raise_exponent
    (mul_le_two_pow hd4 (add_le_two_pow
      (mul_le_two_pow (succ_le_two_pow (mul_le_two_pow
        (succ_le_two_pow (add_le_two_pow hB hB le_rfl))
        (pow_le_two_pow (succ_le_two_pow hk) 2)))
        (pow_le_two_pow d₂ 2))
      (mul_le_two_pow (mul_le_two_pow (show 8 ≤ 2 ^ 3 by norm_num) d₂) (t₁.trans hdt))
      (by omega)))
    (by omega)

-- Project 11 · P.M00090 · lines 98–142
/-- Assembles `RothBoundFamily publicRothCutoff` from uniform prime selection for
`heightEnvelope explicitGrowth`, witness parameter selection, positive-input transfer,
and shear extension. -/
theorem rothBoundFamily_public
    (hU : UniformFiniteBound (PrimeSelection terminalVanishing) (heightEnvelope explicitGrowth))
    (hP : WitnessParamsExist witnessLevel SimpleAdmissible)
    (hL : PositiveBoundFromSelection) (hS : ShearExtension) :
    RothBoundFamily publicRothCutoff := by
  intro d t hd f hfd hirr α hα x y hy hC
  refine roth_family_of_binary_form_family _
    (binary_form_family_of_selection_and_witness (J₀ := uniformCutoff) (Q := uniformCutoff)
      (fun n d t hn _ => hU (Fin 3) Unit (Fin 2) n 2 3 _ (by simp) (by simp) (by simp)
        (by norm_num) (witnessLevel_bounds n d t).2.1 (by omega)
        (witnessLevel_bounds n d t).1 (by have := (witnessLevel_bounds n d t).2.1; omega))
      hP hL hS)
    d t hd f hfd hirr α hα x y hy
    (le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 (rothCutoff_le_publicRothCutoff d t hd)) ?_) hC)
  have : polyNorm f = ((∑ i ∈ f.support, |f.coeff i| : ℤ) : ℝ) := by simp [polyNorm]
  rw [this]
  exact add_nonneg zero_le_one (Real.log_intCast_nonneg _)

end EffectiveRothReading
