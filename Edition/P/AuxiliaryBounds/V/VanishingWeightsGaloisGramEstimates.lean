/- Reading edition
Galois twisted versions of Gram estimates for vanishing weights, giving cone pairing
nonnegativity, nondegenerate residue approximations, and Gram lower bounds from reductions
agreeing at most good primes.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.N.NearResiduesCountingFacts
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.V.VanishingWeightsGramEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) {sc : InfiniteDepthScaling}

theorem Setup2.gram_cone_partition_nonneg (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) :
    0 ≤ pairing2 (w.toBase5.cone2 P n a E) (partitionValue (w.A.res P) Z) := by
  exact w.toBase5.gram_cone_partition_nonneg P ha hE hDataZ

theorem Setup2.VanishingWeights.exists_nondeg_mod_approx {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc β q a)
    {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.nearResidues P sc.n sc.τ E (w.galoisIntegerLift β X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := w.exists_nondegenerate_mod_approx2 (J.supported4 hP) (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have hPrimePowLeYPow : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 hPLeY _
  have hHat := J.hat
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  rw [div_le_iff₀ hq]
  have hYPowNonneg : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) hPrimePowLeYPow
  push_cast at hPrimePowLeYPow ⊢
  nlinarith

theorem Setup2.gram_lower_of_close_reductions {x x' : w.W.M.F} {R R' B B' e e' δ S K η ε : ℝ} (hx : w.PathApproximation x R B e)
    (hx' : w.PathApproximation x' R' B' e') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) (hK : 0 < K)
    (ω : PrimeWeights2) (hω : w.Support2 ω) (h : ω.ForMostGoodPrimes ε fun P => dist (w.reduce2 P x) (w.reduce2 P x') ≤ η)
    (hε : ε + (Fintype.card w.D : ℝ) * (B + B' + w.supportedSet * S * (2 * S / δ)) / (K * ω.Λ) < 1) :
    (norm2 x ^ 2 + norm2 x' ^ 2 - (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2) / 2 ≤ pairing2 x x' := by
  have hd := w.dist_le_of_reductions_close hx hx' hδ hS hS' hK ω hω h hε
  have hsq : dist x x' ^ 2 ≤ (η + 2 * (e + e' + 4 * δ) + √(8 * S * K)) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hd 2
  show _ ≤ (norm2 x ^ 2 + norm2 x' ^ 2 - dist x x' ^ 2) / 2
  linarith

theorem Setup2.VanishingWeights.forMostGoodPrimes_dist_reduce_le {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc β q a) {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) :
    sc.ω.ForMostGoodPrimes sc.e fun P => dist (w.reduce2 P (J.Y X)) (w.reduce2 P (partitionValue w.W Z)) ≤
      sc.e + √((norm2 (J.Y X) + sc.e) ^ 2 + H Z) := by
  have hN : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
  refine PrimeWeights2.ForMostGoodPrimes.mono _ hN le_rfl ?_
  intro P hP hQ
  have hSp : P ∈ w.SubFamily := J.supported4 hP
  obtain ⟨E, hE⟩ := J.exists_nondeg_mod_approx w hX hP
  obtain ⟨c, h1, hpos⟩ : ∃ c : (w.A.res P).M.F,
      dist (w.reduce2 P (J.Y X)) c ≤ sc.e ∧ 0 ≤ pairing2 c (partitionValue (w.A.res P) Z) :=
    ⟨w.toBase5.cone2 P sc.n a E, hQ E hE, w.gram_cone_partition_nonneg P J.toBoundedStep hE.exists_uniform_multiplier_of_lifts hDataZ⟩
  rw [w.reduceAt_partitionElement hSp hDataZ]
  have hNormSqEqH : norm2 (partitionValue (w.A.res P) Z) ^ 2 = H Z := normFromZero_partitionElement_sq hDataZ
  have hr : norm2 (w.reduce2 P (J.Y X)) = norm2 (J.Y X) := (w.reduceAt_firstMoment_and_norm hSp (J.Y X)).2
  have hnc : norm2 c ≤ norm2 (J.Y X) + sc.e := by
    have hDistTriangle := dist_triangle c (w.reduce2 P (J.Y X)) 0
    have hDistCLeE : dist c (w.reduce2 P (J.Y X)) ≤ sc.e := by rw [dist_comm]; exact h1
    have hc0 : norm2 c = dist c 0 := rfl
    have hr0 : norm2 (w.reduce2 P (J.Y X)) = dist (w.reduce2 P (J.Y X)) 0 := rfl
    linarith
  have hdc : dist c (partitionValue (w.A.res P) Z) ≤ √((norm2 (J.Y X) + sc.e) ^ 2 + H Z) := by
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_eq_norm_sq_sub_inner]
    have h0 := normOf_nonneg c
    nlinarith
  calc dist (w.reduce2 P (J.Y X)) (partitionValue (w.A.res P) Z)
      ≤ dist (w.reduce2 P (J.Y X)) c + dist c (partitionValue (w.A.res P) Z) := dist_triangle _ _ _
    _ ≤ sc.e + √((norm2 (J.Y X) + sc.e) ^ 2 + H Z) := add_le_add h1 hdc

end ZeroEstimates.Field.Quantitative2
