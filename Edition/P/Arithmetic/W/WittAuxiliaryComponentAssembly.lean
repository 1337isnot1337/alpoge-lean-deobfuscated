/- Reading edition
Combines nonvanishing, representative, Witt coefficient, and weighted relation results
with numerical estimates to construct auxiliary polynomials modulo sufficiently large
primes.
-/

import P.Arithmetic.W.WittAuxiliaryPolynomialConstruction
import P.Arithmetic.W.WeightedBivariateDivisionBounds
import P.Arithmetic.W.WittIdealWeightedRepresentation
import P.Arithmetic.W.WeightedRelationMembership

noncomputable section
namespace ArithmeticCore.EffectiveDiophantineBounds
open Polynomial AuxiliaryTheory.CoordinateModels.WittPolynomials
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)
open D (hInitialBound3 renameToZerothCoordinates twistedDerivation depthTwo wittConstCoeff boundedPolyCount_bound embedWittCoordinates firstThreeWittCoeffs isWeightedHomogeneous_pow mem_weight_at_most_of_le9)

namespace wittAuxiliaryFromComponentBounds

theorem auxiliary_bounds_le_prime_threshold {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * (combinedStageValue a N + 1 + 2 * N * (degreeBound17 a N + 1)) + 2 * N * (combinedStageValue a N + 1 + degreeBound17 a N) ≤ hCompat8 a N ∧ 30 * a * N ^ 2 ≤ hCompat8 a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [combinedStageValue, baseMultiplicity, degreeBound17, hCompat8, show M + 2 - 1 = M + 1 from rfl]
  constructor <;> ring_nf <;> omega

theorem witt_degree_le_base_multiplicity_mul (p : ℕ) {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    p * (2 * N * (degreeBound17 a N + 1)) ≤ baseMultiplicity a N * (2 * N * wittDen p a N + 2 * N * k1_2 p N) := by
  have hk : p ≤ 8 * N * k1_2 p N := by
    have h1 := Nat.div_add_mod (p + 8 * N - 1) (8 * N)
    have h2 := Nat.mod_lt (p + 8 * N - 1) (show 0 < 8 * N by omega)
    unfold k1_2
    omega
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize k1_2 p (M + 1) = k at hk ⊢
  have h2 : p * (2 * a * M + 1) ≤ baseMultiplicity a (M + 1) * k :=
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (8 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = _ := by unfold baseMultiplicity; ring
  have h3 := Nat.mul_le_mul_left (2 * (M + 1)) h2
  simp only [degreeBound17, wittDen, Nat.add_sub_cancel]
  nlinarith [h3]

end wittAuxiliaryFromComponentBounds

open wittAuxiliaryFromComponentBounds in
theorem witt_auxiliary_from_component_bounds : wittAuxiliaryFromComponentBounds := by
  intro h5 hValBounds h7 hAuxBound hL hGrowth hDSpec hP hF hW a N l p _ hp G m0 ζ hG
  have ha : 1 ≤ a := hG.data.a1
  have hN : 2 ≤ N := hG.data.N2
  have hpLarge : 30 * a * N ^ 2 < p := (auxiliary_bounds_le_prime_threshold ha hN).2.trans_lt hp
  obtain ⟨hEmbedding, hTriangle, hEval, hHouseZero, hHomogRel, hFrob⟩ := hW p (PrimeFieldClosure p) a N G m0 ζ
  replace hHomogRel := hHomogRel ha (by omega)
  obtain ⟨C0, hC0Nonneg, hc0, hc1⟩ := h7 p (PrimeFieldClosure p) a N G hG.shape
  obtain ⟨b, hbSpec⟩ := hAuxBound p (PrimeFieldClosure p) a N l _ C0 hG.data hG.exists_torsion_mul_eval_ne_zero hC0Nonneg
  have hdl := hG.data.R 1 (one_dvd _) (one_dvd _)
  have hdisc : (norm2 (G.map (mapRingHom wittConstCoeff)) (derivative (G.map (mapRingHom wittConstCoeff)))).eval
    (firstThreeWittCoeffs ζ (0, 0) / firstThreeWittCoeffs ζ (2, 0) ^ (2 * N)) ≠ 0 := hG.discEval_ne_zero
  generalize norm2 (G.map (mapRingHom wittConstCoeff)) (derivative (G.map (mapRingHom wittConstCoeff))) = Δ at hbSpec hdl hdisc
  generalize G.map (mapRingHom wittConstCoeff) = hNPos46 at hbSpec hC0Nonneg hc0 hc1
  have hRelZero := hc0 ▸ hHouseZero (hG.rel 0) 0 (by norm_num)
  have hRelOne := hc1 ▸ hHouseZero (hG.rel 0) 1 (by norm_num)
  have hx : firstThreeWittCoeffs ζ (0, 0) ≠ 0 := hG.x0
  have hw : firstThreeWittCoeffs ζ (2, 0) ≠ 0 := hG.w0
  obtain ⟨localData, hMain, hLocalBound, hLocalSpec, hPoint⟩ := hL p (PrimeFieldClosure p) a N hNPos46 b Δ C0 hbSpec hC0Nonneg
  obtain ⟨hat, hg⟩ := hPoint _ hRelZero hw hdisc
  obtain ⟨q, qs, hTransferData, R, R', hComparison, hS, hPairingNeZero⟩ := h5 (PrimeFieldClosure p) p a N _ b _ _ hbSpec hpLarge _ _
    (MvPolynomial.eval (firstThreeWittCoeffs ζ) (lead p (2 * N) 0) / firstThreeWittCoeffs ζ (2, 0) ^ (p * (2 * N + 1))) hat hdisc
  have hRSpec : Condition p a N Δ 0 R R' :=
    ⟨(D.weighted_degree_arithmetic_bounds (PrimeFieldClosure p) a).2.2.1 _ _ _ (by omega) hS.1, (D.weighted_degree_arithmetic_bounds (PrimeFieldClosure p) a).2.2.1 _ _ _ (by omega) hS.2⟩
  obtain ⟨q', hqPrimeData, hqPrimeSpec, ρ, -, hWidthBound, hDistBound, ternaryWeights, hScaleLe, d1, d2, d3⟩ := hValBounds (PrimeFieldClosure p) p a N _ b _ _ hbSpec hpLarge q qs hTransferData R R' hComparison hRSpec
  obtain ⟨hGrowthMain, hGrowthAux, hNeZeroOf⟩ := hGrowth p (PrimeFieldClosure p) a N hNPos46 b Δ C0 hbSpec hC0Nonneg hpLarge q' hqPrimeData hqPrimeSpec ρ R R' hS hWidthBound hDistBound ternaryWeights hScaleLe d1 d2 d3
  have hgNeZero := hNeZeroOf _ hRelZero hRelOne hw hPairingNeZero
  have hg0 : twistedDerivation p (PrimeFieldClosure p) (renameToZerothCoordinates (PrimeFieldClosure p) (weightedHomogenize a N hNPos46)) ≠ 0 := fun h => hg (by rw [h, map_zero])
  obtain ⟨hDExists, α, β, hCombEq, hα, hβ⟩ := hDSpec p (PrimeFieldClosure p) a N (baseMultiplicity a N) (a * N * (N - 1)) (degreeBound17 a N + 1) Δ hbSpec.ne hbSpec.hDegEq7
  have e1 : 2 * N * (a * (N - 1)) + homogenizationWeights a N 1 = 2 * N * (a * N) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [homogenizationWeights, Nat.add_sub_cancel, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  obtain ⟨V, A, standardEnv, termModelEnv, hV, hLift, hPreimageEq, hA, hENonneg, hEBound⟩ := hP p (PrimeFieldClosure p) (homogenizationWeights a N) _ _ _ _ (baseMultiplicity a N) _ _ _ _ _ rfl hg0 localData
    hMain (e1 ▸ hLocalBound) (e1 ▸ hLocalSpec) hGrowthMain hDExists hGrowthAux (witt_degree_le_base_multiplicity_mul p ha hN)
  have e2 : baseMultiplicity a N * (2 * N * wittDen p a N) + 2 * p * (2 * N * (a * (N - 1))) = p * (2 * N * degreeBound17 a N) := by
    unfold degreeBound17 wittDen; ring
  rw [e2] at hV hA hENonneg hEBound
  obtain ⟨u, hu⟩ : ∃ u, baseMultiplicity a N * Δ.natDegree = u + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero (by unfold baseMultiplicity; positivity) (by omega))
  obtain ⟨v, hvEq⟩ : ∃ v, baseMultiplicity a N * (a * N * (N - 1)) = u + 1 + v :=
    Nat.exists_eq_add_of_le (hu ▸ Nat.mul_le_mul_left _ hbSpec.hDegEq7)
  have hStageEq : combinedStageValue a N = u + 1 + v + degreeBound17 a N := by unfold combinedStageValue; rw [hvEq]
  have hDegScaledEq : p * baseMultiplicity a N * (2 * N * Δ.natDegree) = p * (2 * N * (u + 1)) := by rw [← hu]; ring
  rw [hDegScaledEq] at hA hENonneg hEBound
  rw [hvEq, hu, show u + 1 + v + (degreeBound17 a N + 1) - (u + 1) = v + degreeBound17 a N + 1 by omega] at hα
  rw [hvEq] at hβ hCombEq
  rw [show p * (2 * N * (u + 1)) + p * (2 * N * degreeBound17 a N) - p * (2 * N * (degreeBound17 a N + 1)) = p * (2 * N * u) from
    Nat.sub_eq_of_eq_add (by ring)] at hA
  have hAlphaPow := isWeightedHomogeneous_pow hα p
  have hHomog : (α ^ p * A + β ^ p * V).IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) (p * (2 * N * combinedStageValue a N)) := by
    refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
    · convert hAlphaPow.mul hA using 1
      rw [hStageEq]; ring
    · convert (isWeightedHomogeneous_pow hβ p).mul hV using 1
      rw [hStageEq]; ring
  have hXMulEq : MvPolynomial.X (2, 0) ^ (p * (2 * N * (degreeBound17 a N + 1))) * (α ^ p * A + β ^ p * V) =
      V * (MvPolynomial.X (0, 0) ^ p) ^ (combinedStageValue a N + 1) + -(α ^ p * standardEnv) * renameToZerothCoordinates (PrimeFieldClosure p) (weightedHomogenize a N hNPos46) ^ p +
        -(α ^ p * termModelEnv) * wittFirstCoordinatePolynomial p a N hNPos46 C0 := by
    have h := congrArg (· ^ p) hCombEq
    simp only [add_pow_char, mul_pow, ← pow_mul] at h
    rw [mul_comm (baseMultiplicity a N) p, mul_comm (2 * N * (degreeBound17 a N + 1)) p, mul_comm _ p] at h
    rw [← pow_mul, hStageEq, add_assoc (u + 1 + v), h]
    linear_combination (-α ^ p) * hPreimageEq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hHomogDegree : ∀ (e : ℕ) (E : hInitialBound3 (PrimeFieldClosure p)), E.IsWeightedHomogeneous (level2 (homogenizationWeights a N) p) e →
      e ≤ p * (2 * N * (combinedStageValue a N + 1 + degreeBound17 a N)) →
      embedWittCoordinates (PrimeFieldClosure p) E ∈ weightAtMost p depthTwo (PrimeFieldClosure p) 1 ((2 * N * (combinedStageValue a N + 1 + degreeBound17 a N) : ℕ) : ℝ) := by
    intro e E hE he
    refine mem_weight_at_most_of_le9 (hHomogRel e E hE).2 ?_
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have hE : ∀ {E : hInitialBound3 (PrimeFieldClosure p)} {j : ℕ}, E.IsWeightedHomogeneous (level2 (homogenizationWeights a N) p)
      (p * (2 * N * (u + 1)) + p * (2 * N * degreeBound17 a N) - j) →
      embedWittCoordinates (PrimeFieldClosure p) (-(α ^ p * E)) ∈ weightAtMost p depthTwo (PrimeFieldClosure p) 1 ((2 * N * (combinedStageValue a N + 1 + degreeBound17 a N) : ℕ) : ℝ) := by
    intro E j hE
    rw [map_neg]
    refine neg_mem (hHomogDegree _ _ (hAlphaPow.mul hE) ((Nat.add_le_add_left (Nat.sub_le _ _) _).trans (le_of_eq ?_)))
    rw [hStageEq]; ring
  have hHomogLe := hHomogDegree _ _ hHomog (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have heq := congrArg (embedWittCoordinates (PrimeFieldClosure p)) hXMulEq
  rw [← hc0, ← hc1] at heq
  simp only [map_add (embedWittCoordinates (PrimeFieldClosure p)) (_ + _), map_add (embedWittCoordinates (PrimeFieldClosure p)) (V * _), map_mul (embedWittCoordinates (PrimeFieldClosure p)) (-_),
    map_mul (embedWittCoordinates (PrimeFieldClosure p)) V, map_mul (embedWittCoordinates (PrimeFieldClosure p)) (MvPolynomial.X _ ^ _), map_pow] at heq
  rw [hEmbedding 0 (by norm_num), hEmbedding 1 (by norm_num), ← hFrob,
    show embedWittCoordinates (PrimeFieldClosure p) (MvPolynomial.X (2, 0)) = MvPolynomial.X (boundedPolyCount_bound 2 0) by simp [embedWittCoordinates, D.firstThreeIndices]] at heq
  have hk := (auxiliary_bounds_le_prime_threshold ha hN).1
  refine ⟨embedWittCoordinates _ (α ^ p * A + β ^ p * V), mem_weight_at_most_of_le9 hHomogLe (Nat.cast_le.2 (by omega)), ?_,
    hF p (PrimeFieldClosure p) (wittRelationValues p (PrimeFieldClosure p) a N G m0) (wittConstCoeff m0) _ _ _ _ _ _ _ _ hG.m0' hTriangle hHomogLe
      (hHomogDegree _ _ hV (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))) (hE hENonneg) (hE hEBound) heq (by omega) hk, ?_⟩
  · refine mem_weight_at_most_of_le9 (hHomogRel _ _ hHomog).1 (le_of_eq ?_)
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
  · rw [hEval]
    intro h
    have h' := congrArg (MvPolynomial.eval (firstThreeWittCoeffs ζ)) hXMulEq
    rw [map_mul, h, mul_zero] at h'
    simp only [map_add, map_mul, map_pow, hRelZero, hRelOne, MvPolynomial.eval_X, zero_pow (Fact.out : p.Prime).ne_zero,
      mul_zero, add_zero, hLift _ hRelZero] at h'
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hgNeZero)) (pow_ne_zero _ (pow_ne_zero _ hx)) h'.symm

end ArithmeticCore.EffectiveDiophantineBounds
