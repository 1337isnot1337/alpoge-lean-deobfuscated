import RationalAbc.LocalEstimate.CongruencePath

/-!
# Choosing a cut by summing local losses

Reading of project 11, P.M80180 and P.M04019:47–81,176–203.
Only levels in (-R,R] can have nonzero cost. A local loss at each
of its 2R levels bounds that contribution. Interchange the prime and
level sums, then choose a cut no worse than the average on any window.

The local comparison and the bound on the total losses are inputs here.
The result has the type of the `select` field in `Congruence.Path`.
-/

noncomputable section
open scoped NNReal ENNReal Real
namespace RationalAbcReading.LocalGeometry
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection
open LinearSystems.ValuedLattice
namespace PrimeCosts
namespace Congruence

variable {A : PrimeArithmetic} {U : UnitModel A} {k R : ℕ}
  {F : ℕ → A.Global} {n : ℕ} {S : SizeWitness A.arithmetic n} {J t : ℝ} {Q b C : ℕ}

/-- P.M80180:16–23,42–50. The loss at index j records the evaluation
defect for words of length j+1. The last inequality is the realisation
of P.M66005:42–102 at the integer parameter −n, after replacing
the valuation of u by its factorization exponent. -/
structure LocalLoss (U : UnitModel A) (k R : ℕ) (F : ℕ → A.Global) where
  anti : ∀ i, Antitone (U.step (F i))
  low : ∀ i, U.step (F i) (-(R : ℝ)) = ⊤
  high : U.step (F 0) (R + 1) = ⊥
  loss : ℕ → Nat.Primes → ℝ≥0∞
  finite : ∀ j p, loss j p ≠ ⊤
  local_le : ∀ (i u G : ℕ), 0 < i → u ∣ i → ∀ (p : Nat.Primes) (j : ℕ),
    U.P.shifted p (G * (u.factorization p : ℝ)) (U.step (F 0) ((R : ℝ) - j))
      (U.step (F i) ((R : ℝ) - j - G * k)) ≤ loss j p

namespace LocalLoss
variable (D : LocalLoss U k R F)

-- P.M88585:87.
def total (p : Nat.Primes) : ℝ := ∑ j ∈ Finset.range (2 * R), (D.loss j p).toReal

private theorem vanishes (P : Places) (p : Nat.Primes) {φ : ℝ} (hφ : 0 ≤ φ)
    {X Y : P.space} (h : X ≤ Y) : P.localCost p φ X Y = 0 := by
  have le := P.scaled_le p hφ X Y
  rw [relative_zero h, mul_zero] at le
  exact le.antisymm ENNReal.toReal_nonneg

-- P.M80180:9–59. Below the interval both cuts are top. Above it
-- the first is bottom, which suffices for a directed cost.
theorem sum_le {i u : ℕ} (hi : 0 < i) (hu : u ∣ i) (G : ℕ) (p : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, U.P.localCost p ((G : ℝ) * u.factorization p) (U.step (F 0) a)
      (U.step (F i) ((a : ℝ) - G * k)) ≤ D.total p := by
  let f : ℤ → ℝ := fun a => U.P.localCost p ((G : ℝ) * u.factorization p) (U.step (F 0) a)
    (U.step (F i) ((a : ℝ) - G * k))
  let I := (Finset.range (2 * R)).image fun j : ℕ => (R : ℤ) - j
  have out : ∀ a ∉ I, f a = 0 := by
    intro a ha
    apply vanishes U.P p (φ := (G : ℝ) * u.factorization p) (by positivity)
    rcases le_or_gt a (-(R : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(R : ℝ) := by exact_mod_cast h
      have shift : (0 : ℝ) ≤ G * k := by positivity
      exact (le_top.trans (D.low i).ge).trans (D.anti i (by linarith))
    · have hR : (R : ℤ) < a := by
        by_contra h'
        exact ha (Finset.mem_image.2 ⟨(R - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
      have hc : (R : ℝ) + 1 ≤ a := by exact_mod_cast hR
      exact ((D.anti 0 hc).trans_eq D.high).trans bot_le
  have step : ∀ j ∈ Finset.range (2 * R), f ((R : ℤ) - j) ≤ (D.loss j p).toReal := by
    intro j _
    unfold f
    push_cast
    exact ENNReal.toReal_mono (D.finite j p) (D.local_le i u G hi hu p j)
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          out a fun ha' => hna (Finset.mem_inter.2 ⟨ha, ha'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ =>
          ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * R), f ((R : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ D.total p := Finset.sum_le_sum step

-- P.M80180:61–83. The weighted total need only hold for finite prime sets.
theorem choose {budget : ℝ} (all : ∀ s : Finset Nat.Primes,
    ∑ p ∈ s, D.total p * Real.log p ≤ budget)
    (i u G m : ℕ) (a₀ : ℤ) (hi : 0 < i) (hu : u ∣ i) (hm : 0 < m) :
    ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + m ∧
      (m : ℝ) * cost U.P u G (U.step (F 0) c) (U.step (F i) ((c : ℝ) - G * k)) ≤ budget := by
  let f : ℤ → ℝ := fun a => cost U.P u G (U.step (F 0) a) (U.step (F i) ((a : ℝ) - G * k))
  have sum : ∑ a ∈ Finset.Ioc a₀ (a₀ + m), f a ≤ budget := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + m), f a
        = ∑ p ∈ primeSupport u, Real.log p * ∑ a ∈ Finset.Ioc a₀ (a₀ + m),
          U.P.localCost p ((G : ℝ) * u.factorization p) (U.step (F 0) a)
            (U.step (F i) ((a : ℝ) - G * k)) := by
          simp only [f, cost, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ p ∈ primeSupport u, D.total p * Real.log p :=
          Finset.sum_le_sum fun p _ => by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (D.sum_le hi hu G p _) (Real.log_natCast_nonneg _)
      _ ≤ budget := all _
  obtain ⟨a, ha, le⟩ := Finset.exists_le_of_sum_le (s := Finset.Ioc a₀ (a₀ + m))
    ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩ (f := fun a => (m : ℝ) * f a)
    (g := fun _ => budget) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      simpa using mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg m))
  exact ⟨a, (Finset.mem_Ioc.1 ha).1, (Finset.mem_Ioc.1 ha).2, le⟩

end LocalLoss

-- P.M04019:47–81. The case X = 0 avoids taking logarithms of zero in the estimates.
private theorem tail_bound {J t : ℝ} {k X : ℕ} (ht : 186 ≤ t) (kpos : 1 ≤ k) (hk : (k : ℝ) ≤ t)
    (hX : (X : ℝ) ≤ J ^ (1 / 10 : ℝ)) (powers : t ^ 30 ≤ J ^ (1 / 10 : ℝ))
    (exp_bound : Real.exp (-t) ≤ J⁻¹) (large : 1 ≤ J) : 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ J := by
  have positive : 0 < J := by linarith
  set w := J ^ (1 / 10 : ℝ) with hw
  have power : J = w ^ 10 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul positive.le]
    norm_num
  have tone : 1 ≤ t := by linarith
  have small : t ^ 2 ≤ w := (pow_le_pow_right₀ tone (by norm_num)).trans powers
  have hw1 : 1 ≤ w := (one_le_pow₀ tone).trans small
  have logJ : Real.log J ≤ t := by
    rw [Real.log_le_iff_le_exp positive]
    rw [Real.exp_neg] at exp_bound
    exact (inv_le_inv₀ (Real.exp_pos t) positive).1 exp_bound
  rcases Nat.eq_zero_or_pos X with rfl | Xpos
  · simpa using positive.le
  have kone : (1 : ℝ) ≤ k := by exact_mod_cast kpos
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast Xpos
  have product : 2 * (k : ℝ) * X ≤ w ^ 10 := by
    have a2 : 2 * (k : ℝ) * X ≤ t * t * w := mul_le_mul (by nlinarith) hX (by positivity)
      (by positivity)
    have square : w ^ 2 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
    nlinarith
  have log_bound : Real.log (2 * k * X) ≤ t :=
    (Real.log_le_log (by positivity) (power ▸ product)).trans logJ
  have log_nonneg : 0 ≤ Real.log (2 * k * X) := Real.log_nonneg (by nlinarith)
  have square_le : (X : ℝ) ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hX 2
  have cube_le : w ^ 3 ≤ w ^ 10 := pow_le_pow_right₀ hw1 (by norm_num)
  calc 186 * (X : ℝ) ^ 2 * Real.log (2 * k * X) ≤ t * w ^ 2 * t :=
        mul_le_mul (mul_le_mul ht square_le (by positivity) (by linarith)) log_bound log_nonneg (by positivity)
    _ = t ^ 2 * w ^ 2 := by ring
    _ ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right small (sq_nonneg w)
    _ = w ^ 3 := by ring
    _ ≤ J := power ▸ cube_le

-- P.M14276:144–158 and P.M04019:192–203 at the actual node count and radius.
theorem tail_at_size (pre : Preconditions S b C J t Q) (hk : k = Q ^ 122)
    (radius : R = k * ⌊t ^ (b + 16)⌋₊) :
    186 * (R : ℝ) ^ 2 * Real.log (2 * k * R) ≤ J := by
  have hQ : (100 : ℝ) ≤ Q := by exact_mod_cast pre.large
  have one : (1 : ℝ) ≤ Q := by linarith
  have kpos : 1 ≤ k := by rw [hk]; exact one_le_pow₀ (by have := pre.large; omega)
  have kle : (k : ℝ) ≤ t := by
    rw [hk, Nat.cast_pow]
    exact (pow_le_pow_right₀ one (by norm_num)).trans pre.power
  have ht : 186 ≤ t := by
    have low : (Q : ℝ) ^ 2 ≤ t := (pow_le_pow_right₀ one (by norm_num)).trans pre.power
    nlinarith
  have tone : 1 ≤ t := by linarith
  have jpos : 0 < J := by linarith [pre.scale.J_large]
  have root : (J ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = J := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul jpos.le]
    norm_num
  have high : t ^ (b + 30) ≤ J ^ (1 / 10 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
    rw [root, ← pow_mul, Nat.mul_comm]
    exact pre.scale.short_power_le
  have rle : (R : ℝ) ≤ J ^ (1 / 10 : ℝ) := by
    rw [radius, Nat.cast_mul]
    refine (mul_le_mul kle (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by linarith)).trans ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ tone (by omega)).trans high
  refine tail_bound ht kpos kle rle ((pow_le_pow_right₀ tone (by omega)).trans high)
    ?_ (by linarith [pre.scale.J_large])
  rw [Real.exp_neg]
  exact (inv_le_inv₀ (Real.exp_pos t) jpos).2 ((Real.log_le_iff_le_exp jpos).1 pre.scale.log_le)

/-- P.M04019:176–203. The total estimate here is P.M04268:54–91
specialized to equal node degrees and to height k. -/
theorem LocalLoss.select (D : LocalLoss U k R F) (pre : Preconditions S b C J t Q)
    (hk : k = Q ^ 122) (radius : R = k * ⌊t ^ (b + 16)⌋₊) (source : A.Global)
    (budget : ∀ s : Finset Nat.Primes, ∑ p ∈ s, D.total p * Real.log p ≤
      k * A.degree source - A.degree (F 0) + 186 * (R : ℝ) ^ 2 * Real.log (2 * k * R)) :
    ∀ (i u G m : ℕ) (a₀ : ℤ), 0 < i → u ∣ i → 0 < m →
      ∃ c : ℤ, a₀ < c ∧ c ≤ a₀ + m ∧
        (m : ℝ) * cost U.P u G (U.step (F 0) c) (U.step (F i) ((c : ℝ) - G * k)) ≤
          k * A.degree source - A.degree (F 0) + J :=
  D.choose fun s => (budget s).trans (add_le_add le_rfl (tail_at_size pre hk radius))

end Congruence
end PrimeCosts
end RationalAbcReading.LocalGeometry
