/- Reading edition
Field version of cone Gram identities, nondegenerate near-residue approximations,
monotonicity in error, scale ratio bounds, and distance control from closeness at most
good primes.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.D.DistanceBoundsFromPrimeReductions
public import P.AuxiliaryBounds.N.NearResiduesCountingFacts
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry
public import P.AuxiliaryBounds.C.ConeGramAndScaleArithmetic

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

theorem Setup2.gram_cone_eq_blockMinGram {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) (P : Nat.Primes)
    (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b)
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    pairing2 (w.toBase5.cone2 P n a E) (w.toBase5.cone2 P n b E) = Cone.blockMinGram P n a b :=
  w.toBase5.gram_cone_eq_blockMinGram P h7 ha hb hE

theorem Setup2.VanishingWeights.exists_nondegenerate_approx2 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)
    {sc : InfiniteDepthScaling} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc β q a)
    {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), w.nearResidues P sc.n (sc.τ / 10) E (w.galoisIntegerLift β X) := by
  have hPs : P ∈ w.SubFamily := J.supported4 hP
  obtain ⟨E, hE⟩ := exists_nondegenerate_mod_approx2 w hPs (n := sc.n) (β := β) hX
  refine ⟨E, hE.mono ?_⟩
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hPPowLeYPow : (P : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) hPLeY _
  have hP0 : (0 : ℝ) ≤ (P : ℝ) ^ sc.n := by positivity
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hb := J.hat
  have hYPowLeCardMul : sc.Y ^ sc.n ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := by
    nlinarith [mul_le_mul_of_nonneg_right hd (hP0.trans hPPowLeYPow)]
  push_cast
  rw [div_le_iff₀ hq]
  nlinarith

theorem Setup2.nearResidues.mono_of_prob_ne {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {P : Nat.Primes}
    {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ} {E : SampleDomain → ZMod ((P : ℕ) ^ n)} {V V' : SampleDomain → 𝓞 L}
    (h : w.nearResidues P n τ E V) (h' : prob (fun o => V o ≠ V' o) ≤ τ') : w.nearResidues P n (τ + τ') E V' := by
  refine ⟨h.1, ?_⟩
  have hsub : {o | E o ≠ w.primePowerReduction P n (V' o)} ⊆ {o | E o ≠ w.primePowerReduction P n (V o)} ∪ {o | V o ≠ V' o} := by
    intro o hA
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hA (by rw [hc.1, hc.2])
  have h2 : prob (fun o => E o ≠ w.primePowerReduction P n (V' o)) ≤
      prob (fun o => E o ≠ w.primePowerReduction P n (V o)) + prob (fun o => V o ≠ V' o) := by
    unfold prob
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith [h.2]

theorem InfiniteDepthScaling.error_ratio_le_quarter {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) (sc : InfiniteDepthScaling)
    (hc : w.supportedSet ≤ sc.T) :
    (Fintype.card w.D : ℝ) * (sc.G + sc.G + w.supportedSet * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) /
      (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) ≤ 1 / 4 := by
  have he := sc.tPowInvPos
  have hG : 100 ≤ sc.G := sc.hundred_le_T.trans sc.threshold_le_half
  have hGPos : 0 < sc.G := by linarith
  have hLambdaPos := sc.ω.lambda_pos2
  have he1 := sc.e_le_one_hundredth
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hParamLeG : w.supportedSet ≤ sc.G := hc.trans sc.threshold_le_half
  have hCardDLeG : (Fintype.card w.D : ℝ) ≤ sc.G := w.card_index_le_scale.trans hParamLeG
  have hc0 : 0 ≤ w.supportedSet := by linarith [w.card_index_le_scale]
  have hr : 10 ^ 4 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ 10 ^ 4 by norm_num)
    linarith
  have hGLeGDivE : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    nlinarith
  have hConstLeGDivEPow : (1920 : ℝ) ≤ (sc.G / sc.e) ^ 15 :=
    calc (1920 : ℝ) ≤ 10 ^ 4 := by norm_num
      _ ≤ sc.G / sc.e := hr
      _ ≤ (sc.G / sc.e) ^ 15 := le_self_pow₀ (by linarith) (by norm_num)
  have hGSqLeGDivESq : sc.G ^ 2 ≤ (sc.G / sc.e) ^ 2 := pow_le_pow_left₀ hGPos.le hGLeGDivE 2
  have heq : (sc.G / sc.e) ^ 15 * (sc.G / sc.e) ^ 2 * sc.G ^ 3 = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := by
    rw [div_pow, div_pow, div_pow]
    field_simp
  have hGPowLeECubeLambda : 1920 * sc.G ^ 5 ≤ sc.e ^ 3 * sc.ω.Λ := by
    calc 1920 * sc.G ^ 5 = 1920 * sc.G ^ 2 * sc.G ^ 3 := by ring
      _ ≤ (sc.G / sc.e) ^ 15 * (sc.G / sc.e) ^ 2 * sc.G ^ 3 := by gcongr
      _ = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := heq
      _ ≤ sc.e ^ 3 * sc.ω.Λ := by gcongr; exact sc.card_le2
  rw [div_le_iff₀ (by positivity)]
  have hGSumEq : sc.G + sc.G + w.supportedSet * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) =
      (2 * sc.G * sc.e + 18 * w.supportedSet * sc.G ^ 2) / sc.e := by
    field_simp
    ring
  have hGSumLe : 2 * sc.G * sc.e + 18 * w.supportedSet * sc.G ^ 2 ≤ 2 * sc.G + 18 * sc.G ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_right hParamLeG (sq_nonneg sc.G)]
  have hN : (Fintype.card w.D : ℝ) * (sc.G + sc.G + w.supportedSet * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) ≤
      20 * sc.G ^ 4 / sc.e := by
    rw [hGSumEq, mul_div_assoc', div_le_div_iff_of_pos_right he]
    have hpos : 0 ≤ 2 * sc.G * sc.e + 18 * w.supportedSet * sc.G ^ 2 := by positivity
    calc (Fintype.card w.D : ℝ) * (2 * sc.G * sc.e + 18 * w.supportedSet * sc.G ^ 2)
        ≤ sc.G * (2 * sc.G + 18 * sc.G ^ 3) := mul_le_mul hCardDLeG hGSumLe hpos hGPos.le
      _ ≤ 20 * sc.G ^ 4 := by nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ sc.G by linarith) (show 2 ≤ 4 by norm_num)]
  have h2 : 20 * sc.G ^ 4 / sc.e ≤ 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) := by
    rw [div_le_iff₀ he]
    have hLambdaProductEq : 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) * sc.e = sc.e ^ 3 * sc.ω.Λ / (96 * sc.G) := by
      field_simp
      ring
    rw [hLambdaProductEq, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem Setup2.dist_le_of_mostPrimes_close {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) (sc : InfiniteDepthScaling)
    {x x' : w.W.M.F} (hx : w.PathApproximation x sc.G sc.G sc.e) (hx' : w.PathApproximation x' sc.G sc.G sc.e) (hω : w.Support2 sc.ω)
    (hc : w.supportedSet ≤ sc.T) {ε η : ℝ} (hε : ε ≤ 1 / 2)
    (h : sc.ω.ForMostGoodPrimes ε fun P => dist (w.reduce2 P x) (w.reduce2 P x') ≤ η) : dist x x' ≤ η + 13 * sc.e := by
  have he := sc.tPowInvPos
  have he1 := sc.e_le_one_hundredth
  have hG : 100 ≤ sc.G := sc.hundred_le_T.trans sc.threshold_le_half
  have hS : sc.G + 2 * sc.e ≤ 3 * sc.G := by linarith
  have hK0 : 0 < sc.e ^ 2 / (24 * sc.G) := by positivity
  have key := w.dist_le_of_reductions_close hx hx' he hS hS hK0 sc.ω hω h
    (by linarith [InfiniteDepthScaling.error_ratio_le_quarter w sc hc])
  have hSqrtEqE : √(8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G))) = sc.e := by
    rw [show 8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [hSqrtEqE] at key
  linarith

end ZeroEstimates.Field.Quantitative2
