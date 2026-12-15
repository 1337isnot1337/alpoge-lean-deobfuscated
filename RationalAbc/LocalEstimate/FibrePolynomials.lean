import RationalAbc.LocalEstimate.BinomialShifts
import RationalAbc.LocalEstimate.TripleColumns

/-!
# An interpolating vector built one weight at a time

P.M16723:16–66, 117–165 and 190–197. On the summand of weight H
use (X − 1)^m X^(R−H) if |H| ≤ R, and zero otherwise. Two degree
estimates control the coefficient flags at zero and infinity.
Taylor expansion at one gives the binomial diagonal. Pascal's rule
transfers the assumed lowering bounds from offset −1 to offset R.

At a nonzero parameter t the common scalar is (t − 1)^m t^R.
After factoring it out we get the diagonal with entry t^(−H) on
the entire window. The equality for vectors requires the projection
onto that window to fix the input.
-/

noncomputable section
open Polynomial RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.Fibre
open WeightWindow JetSteps

variable {K : Type} [Field K] {M : ValuedSpace.{0} K} (G : IntegerResolution M)

theorem diagonal_sum {J : Type} (s : Finset J) (a : J → K) (c : J → ℤ → K) :
    G.diagonal (fun H => ∑ j ∈ s, a j * c j H) = ∑ j ∈ s, a j • G.diagonal (c j) := G.ext_columns fun i => by
  simp only [G.diagonal_mul, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]

theorem diagonal_zero : G.diagonal (fun _ => 0) = 0 := G.ext_columns fun i => by rw [G.diagonal_mul, zero_smul, zero_mul]

theorem image_diagonal_le {c : ℤ → K} {s : Set ℤ} (h : ∀ H ∉ s, c H = 0) : operatorImage (G.diagonal c) ≤ operatorImage (G.projectOnto s) := by
  rw [operatorImage_le_iff_mul (G.projectOnto_idempotent s), IntegerResolution.projectOnto, ← G.diagonal_map_mul]
  congr 1
  funext H
  by_cases hH : H ∈ s
  · simp [hH]
  · simp [h H hH]

theorem diagonal_high {c : ℤ → K} {i : ℤ} (h : ∀ H < i, c H = 0) (v : M.W) : (G.diagonal c).1 v ∈ slotSubspace (G.atLeast i) := by
  rw [G.atLeast_eq_image]
  exact image_diagonal_le G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem diagonal_low {c : ℤ → K} {i : ℤ} (h : ∀ H ≥ i, c H = 0) (v : M.W) : (G.diagonal c).1 v ∈ slotSubspace (G.below i) := by
  rw [G.below_eq_image]
  exact image_diagonal_le G (fun H hH => h H (by simpa using hH)) ⟨fun _ => v, trivial, rfl⟩

theorem diagonal_agree {s : Set ℤ} {v : M.W} (fixed : (G.projectOnto s).1 v = v) {c c' : ℤ → K} (h : ∀ H ∈ s, c H = c' H) :
    (G.diagonal c).1 v = (G.diagonal c').1 v := by
  have : G.diagonal c * G.projectOnto s = G.diagonal c' * G.projectOnto s := by
    rw [IntegerResolution.projectOnto, ← G.diagonal_map_mul, ← G.diagonal_map_mul]
    congr 1
    funext H
    by_cases hH : H ∈ s
    · simp [hH, h H hH]
    · simp [hH]
  have := LinearMap.congr_fun (congrArg Subtype.val this) v
  change (G.diagonal c).1 ((G.projectOnto s).1 v) = (G.diagonal c').1 ((G.projectOnto s).1 v) at this
  rwa [fixed] at this

theorem chooseWeight_succ_right (b : ℤ) (n : ℕ) :
    chooseWeight K (-1) (b + 1) (n + 1) = chooseWeight K (-1) b n + chooseWeight K (-1) b (n + 1) := by
  funext i
  simp only [chooseWeight, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]

theorem shifts_at_radius {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (h : ∀ n, ShiftsFlag P n (G.diagonal (chooseWeight K (-1) (-1) n))) (R n : ℕ) : ShiftsFlag P n (G.diagonal (chooseWeight K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact shifts_negative G anti h n
  | succ R ih =>
    cases n with
    | zero => rw [chooseWeight_zero, G.diagonal_one]; exact ShiftsFlag.one
    | succ n =>
      rw [Nat.cast_succ, chooseWeight_succ_right, G.diagonal_map_add]
      exact ((ih n).mono anti n.le_succ).add (ih (n + 1))

def weightPolynomial (K : Type) [Field K] (R m : ℕ) (H : ℤ) : K[X] :=
  if H ∈ Set.Icc (-R : ℤ) R then (X - C 1) ^ m * X ^ (R - H).toNat else 0

variable {R m : ℕ} {H : ℤ}

theorem weightPolynomial_eq (h : H ∈ Set.Icc (-R : ℤ) R) : weightPolynomial K R m H = (X - C 1) ^ m * X ^ (R - H).toNat := ite_eq_left h

theorem coeff_zero_low {i : ℕ} (h : H < R - i) : (weightPolynomial K R m H).coeff i = 0 := by
  rw [weightPolynomial]
  split_ifs with hH
  · rw [coeff_mul_X_pow', ite_eq_right (by omega)]
  · rfl

theorem coeff_zero_high {i : ℕ} (h : (R + m : ℤ) - i < H) : (weightPolynomial K R m H).coeff i = 0 := by
  rw [weightPolynomial]
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    rw [natDegree_pow, natDegree_X_sub_C, natDegree_X_pow]
    have := hH.2
    omega
  · rfl

theorem degree_weightPolynomial : (weightPolynomial K R m H).degree < (2 * R + m + 1 : ℕ) := by
  refine (degree_lt_iff_coeff_zero _ _).2 fun i hi => ?_
  by_cases hH : H ∈ Set.Icc (-R : ℤ) R
  · exact coeff_zero_high (by have := hH.1; omega)
  · rw [weightPolynomial, ite_eq_right hH, coeff_zero]

theorem weightPolynomial_taylor (h : H ∈ Set.Icc (-R : ℤ) R) (j : ℕ) : (taylor 1 (weightPolynomial K R m H)).coeff j =
    if m ≤ j then chooseWeight K (-1) R (j - m) H else 0 := by
  rw [weightPolynomial_eq h, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right, taylor_X_pow,
    coeff_X_pow_mul', C_1, coeff_X_add_one_pow, chooseWeight,
    show -1 * H + R = ((R - H).toNat : ℕ) by have := h.2; omega, Ring.choose_natCast, Int.cast_natCast]

theorem weightPolynomial_eval (h : H ∈ Set.Icc (-R : ℤ) R) {t : K} (ht : t ≠ 0) :
    (weightPolynomial K R m H).eval t = (t - 1) ^ m * t ^ R * t⁻¹ ^ H := by
  rw [weightPolynomial_eq h, eval_mul, eval_pow, eval_pow, eval_sub, eval_X, eval_C, mul_assoc, ← zpow_natCast t (R - H).toNat,
    Int.toNat_of_nonneg (by have := h.2; omega), zpow_sub₀ ht, zpow_natCast, inv_zpow, div_eq_mul_inv]

variable (R m) in
def fibreCoefficients (v : M.W) (i : Fin (2 * R + m + 1)) : M.W := (G.diagonal fun H => (weightPolynomial K R m H).coeff i).1 v

private theorem linear_column {e : ℕ} (T : K[X] →ₗ[K] K[X]) {g : K[X]}
    (low : g.degree < (e : WithBot ℕ)) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * g.coeff i = (T g).coeff r := by
  conv_rhs =>
    rw [← g.sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) low, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, mul_comm]

theorem map_fibreCoefficients (v : M.W) (T : K[X] →ₗ[K] K[X]) (r : ℕ) :
    ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r • fibreCoefficients G R m v i =
      (G.diagonal fun H => (T (weightPolynomial K R m H)).coeff r).1 v := by
  simp only [← linear_column T degree_weightPolynomial r]
  rw [diagonal_sum]
  simp [fibreCoefficients]

variable {v : M.W}

theorem eval_fibreCoefficients (fixed : (G.projectOnto (Set.Icc (-R : ℤ) R)).1 v = v) {t : K} (ht : t ≠ 0) :
    matrixAction M.W (evaluation (t, 1) _) (fibreCoefficients G R m v) () = ((t - 1) ^ m * t ^ R) • (G.diagonal fun H => t⁻¹ ^ H).1 v := by
  have := map_fibreCoefficients G (R := R) (m := m) v (taylor t) 0
  simp only [taylor_coeff_zero, eval_pow, eval_X] at this
  simp only [matrixAction_apply, evaluation, one_pow, mul_one]
  rw [this, diagonal_agree G fixed (c' := ((t - 1) ^ m * t ^ R) • fun H => t⁻¹ ^ H) fun H hH => weightPolynomial_eval hH ht,
    G.diagonal_map_smul]
  rfl

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.Fibre
end
