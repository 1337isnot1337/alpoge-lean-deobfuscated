/- Reading edition
Proves nonnegativity of Gram pairings between cones and partition elements, extracts
nondegenerate modular approximations from vanishing weights, and lower bounds Gram
pairings of points whose reductions agree at most primes.
-/

module
public import P.AuxiliaryBounds.C.CrossEnergyAndGramComparisons
public import P.AuxiliaryBounds.R.RationalPathApproximationBounds
public import P.ZeroEstimates.S.ScaleAndBinaryEntropyBounds
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry
public import P.AuxiliaryBounds.N.NondegenerateModApproxBasics

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2) {sc : InfiniteDepthScaling}

theorem Setup2.gram_cone_partition_nonneg (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) :
    0 ≤ pairing2 (w.cone2 P n a E) (partitionValue (w.A.res P) Z) := by
  unfold Setup2.cone2
  split_ifs with h
  · rw [← (w.core P).pushforward_partition_element hDataZ, ((w.core P).pushforward_gram_and_norm_from_zero _ _).1]
    exact ZeroEstimates.Cone.gram_layered_digit_sum_nonneg (w.sys P h) ha hE ((partitionElement_fixedByStabilizer hDataZ).fixed_by_finite_coord_stabilizer hDataZ)
  · simp

theorem Setup2.VanishingWeights.exists_nondeg_mod_approx {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a) {X : SampleDomain → ZMod q}
    (hX : Uniform2 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := exists_nondegenerate_mod_approx2 (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hPrimePowLeYPow : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 hPLeY _
  have hHat := J.hat
  have hτ := sc.eps_pos
  rw [div_le_iff₀ hq]
  have hYPowNonneg : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hPrimePowLeYPow
  push_cast at hPrimePowLeYPow ⊢
  nlinarith

theorem Setup2.gram_lower_of_close_reductions {x x' : w.A.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.PathApproximation x R B e)
    (hx' : w.PathApproximation x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : PrimeWeights2) (h : ω.ForMostGoodPrimes ε fun P => dist (w.A.restrictValue P x) (w.A.restrictValue P x') ≤ η)
    (hε : ε + (B + B' + 2000 * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (norm2 x ^ 2 + norm2 x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ pairing2 x x' := by
  have hd := w.dist_le_of_reductions_close hx hx' hδ hS hS' hK ω h hε
  have hsq : dist x x' ^ 2 ≤ (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  show _ ≤ (norm2 x ^ 2 + norm2 x' ^ 2 - dist x x' ^ 2) / 2
  linarith

theorem Setup2.VanishingWeights.forMostGoodPrimes_dist_reduce_le {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a)
    {X : SampleDomain → ZMod q} (hX : Uniform2 X) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) :
    sc.ω.ForMostGoodPrimes sc.e fun P => dist (w.A.restrictValue P (J.Y X)) (w.A.restrictValue P (partitionValue w.A.toEquivariantModel Z)) ≤
      sc.e + √((norm2 (J.Y X) + sc.e) ^ 2 + H Z) := by
  have hN : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
  refine PrimeWeights2.ForMostGoodPrimes.mono _ hN le_rfl ?_
  intro P hP hQ
  obtain ⟨E, hE⟩ := J.exists_nondeg_mod_approx w hX hP
  have h1 := hQ E hE
  rw [reduce_partitionElement P hDataZ]
  have hpos := w.gram_cone_partition_nonneg P J.toBoundedStep hE.exists_uniform_multiplier_of_lifts hDataZ
  have hNormSqEqH : norm2 (partitionValue (w.A.res P) Z) ^ 2 = H Z := normFromZero_partitionElement_sq hDataZ
  have hr : norm2 (w.A.restrictValue P (J.Y X)) = norm2 (J.Y X) := ArithmeticModel.norm_reduce P _
  have hnc : norm2 (w.cone2 P sc.n a E) ≤ norm2 (J.Y X) + sc.e := by
    have hConeDistTri := dist_triangle (w.cone2 P sc.n a E) (w.A.restrictValue P (J.Y X)) 0
    have hDistReducedYLe : dist (w.cone2 P sc.n a E) (w.A.restrictValue P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : norm2 (w.cone2 P sc.n a E) = dist (w.cone2 P sc.n a E) 0 := rfl
    have hr0 : norm2 (w.A.restrictValue P (J.Y X)) = dist (w.A.restrictValue P (J.Y X)) 0 := rfl
    linarith
  have hdc : dist (w.cone2 P sc.n a E) (partitionValue (w.A.res P) Z) ≤ √((norm2 (J.Y X) + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_norm_sq_sub_inner]
    have h0 := normOf_nonneg (w.cone2 P sc.n a E)
    nlinarith
  calc dist (w.A.restrictValue P (J.Y X)) (partitionValue (w.A.res P) Z)
      ≤ dist (w.A.restrictValue P (J.Y X)) (w.cone2 P sc.n a E) + dist (w.cone2 P sc.n a E) (partitionValue (w.A.res P) Z) :=
        dist_triangle _ _ _
    _ ≤ sc.e + √((norm2 (J.Y X) + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end ZeroEstimates
