/- Reading edition
Proves invariance of cone sums under shifts determined by an independent partition and
bounds the failure of reduction to preserve box addition at most good primes.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.AuxiliaryBounds.L.LayeredDigitSumIdentities
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2)

theorem probability_mono {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := by
  unfold prob
  exact measureReal_mono (fun ω hω => h ω hω) (measure_ne_top _ _)

theorem Setup2.cone_box_partition_shift_eq {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hLeOne9 : ∀ m μ, a m μ ≤ 1)
    (P : Nat.Primes) {Δ : Type} {V : SampleDomain → Δ} (hV : Loc V) {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E)
    (hi : Indep E V) (κ : Δ → ZMod ((P : ℕ) ^ n)) :
    w.cone2 P n a (fun ω => E ω + κ (V ω)) ⊞₂ partitionValue (w.A.res P) V = w.cone2 P n a E ⊞₂ partitionValue (w.A.res P) V := by
  unfold Setup2.cone2
  split_ifs with h7
  · rw [← (w.core P).pushforward_partition_element hV, ← (w.core P).shift_increment_box, ← (w.core P).shift_increment_box]
    congr 1
    have h := Cone.layeredDigitSum_shift_absorbed (w.sys P h7) κ ha (ϱ := 1) (fun μ _ => hLeOne9 0 μ) hE hi
    simpa only [one_smul] using h
  · rfl

theorem Setup2.forMost_reduce_boxAdd_error_le {x x' : w.A.M.F} {R R' B B' e e' δ S K : ℝ} (hx : w.PathApproximation x R B e)
    (hx' : w.PathApproximation x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : PrimeWeights2) :
    ω.ForMostGoodPrimes ((B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ)) fun P =>
      dist (w.A.restrictValue P (x ⊞₂ x')) (w.A.restrictValue P x ⊞₂ w.A.restrictValue P x') ≤ 2 * (e + e' + 4 * δ) + √(8 * S * K) := by
  obtain ⟨y, z, hy, hz, -, -, -, hDistBound⟩ := w.exists_box_sum_approx hx hx' hδ hS hS'
  refine (hDistBound ω K hK).mono ω le_rfl fun P _ hP => ?_
  have h1 : dist (w.A.restrictValue P (x ⊞₂ x')) (w.A.restrictValue P (y ⊞₂ z)) ≤ e + e' + 4 * δ := by
    refine (w.reduceFiltration_dist_le P _ _).trans ((dist_box_eq_of_compatible _ _ _ _).trans ?_)
    rw [dist_comm x y, dist_comm x' z]
    linarith
  have h2 : dist (w.A.restrictValue P (y ⊞₂ z)) (w.A.restrictValue P y ⊞₂ w.A.restrictValue P z) ≤ √(8 * S * K) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hP.1)
  have h3 : dist (w.A.restrictValue P y ⊞₂ w.A.restrictValue P z) (w.A.restrictValue P x ⊞₂ w.A.restrictValue P x') ≤ e + e' + 4 * δ := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    have := w.reduceFiltration_dist_le P y x
    have := w.reduceFiltration_dist_le P z x'
    linarith
  calc _ ≤ _ := dist_triangle4 _ (w.A.restrictValue P (y ⊞₂ z)) (w.A.restrictValue P y ⊞₂ w.A.restrictValue P z) _
    _ ≤ _ := by linarith

theorem ninth_power_ratio_le_one_tenth {X Λ A : ℝ} (hX : 10 ^ 4 ≤ X) (hA : A ≤ 10 ^ 13 * X ^ 9) (hΛ : X ^ 20 ≤ Λ) :
    A / Λ ≤ 1 / 10 := by
  have hXPos : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (pow_pos hXPos 20) hΛ
  have hXPowBound : (10 : ℝ) ^ 14 ≤ X ^ 11 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hX 11)
  rw [div_le_iff₀ hLambdaPos]
  have : 10 * A ≤ X ^ 20 := by
    calc 10 * A ≤ 10 * (10 ^ 13 * X ^ 9) := by linarith
      _ = 10 ^ 14 * X ^ 9 := by ring
      _ ≤ X ^ 11 * X ^ 9 := mul_le_mul_of_nonneg_right hXPowBound (by positivity)
      _ = X ^ 20 := by ring
  linarith

end ZeroEstimates
