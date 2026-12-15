/- Reading edition
Compares two approximant families for the same nondegenerate input, showing their
reductions stay close at most good primes and deducing that the outputs lie within six
times the error parameter.
-/

module
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
public import P.ZeroEstimates.N.NondegenerateModularWitnesses
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ApproximantComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem dist_finset_box_sum_le4 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

theorem exists_prime_pow_approximation (w : Setup2) {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc q a) {X : SampleDomain → ZMod q} (hX : Uniform2 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction sc.τ E (lift2 X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := exists_nondegenerate_mod_approx2 (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := by positivity
  have hPPowLeYPow : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 (sc.bounded2 P hP).2 _
  have hHat := J.hat
  have hτ := sc.tauPos
  rw [div_le_iff₀ hq]
  nlinarith

theorem reductions_close_for_most_primes (w : Setup2) {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc q a) {R B e₁ τ₁ ε₁ : ℝ} (K : w.RationalApproximantFamily sc.ω q sc.n a R B e₁ τ₁ ε₁)
    {X : SampleDomain → ZMod q} (hX : Uniform2 X) (hτ : sc.τ ≤ τ₁) :
    sc.ω.ForMostGoodPrimes (sc.e + ε₁) fun P =>
      dist (w.A.restrictValue P (J.Y X)) (w.A.restrictValue P (K.Y X)) ≤ sc.e + e₁ := by
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (J.names X hX) (K.names X hX)) le_rfl ?_
  rintro P hP ⟨h1, h2⟩
  obtain ⟨E, hE⟩ := exists_prime_pow_approximation w J hX hP
  calc dist (w.A.restrictValue P (J.Y X)) (w.A.restrictValue P (K.Y X))
      ≤ dist (w.A.restrictValue P (J.Y X)) (w.cone2 P sc.n a E) + dist (w.A.restrictValue P (K.Y X)) (w.cone2 P sc.n a E) :=
        dist_triangle_right _ _ _
    _ ≤ sc.e + e₁ := add_le_add (h1 E hE) (h2 E (hE.mono hτ))

theorem error_ratio_le_one_tenth {G e e₁ B Λ : ℝ} (hG : 100 ≤ G) (he0 : 0 < e) (he1 : e ≤ 1 / 100)
    (hB : B ≤ G) (he : e ≤ e₁ ^ 2) (hΛ : (G / e) ^ 20 ≤ Λ) :
    (G + B + 2000 * (G + 2) * (2 * (G + 2) / e)) / (e₁ ^ 2 / (8 * (G + 2)) * Λ) ≤ 1 / 10 := by
  set M := G / e with hMDef
  have hM : 10 ^ 4 ≤ M := by rw [hMDef, le_div_iff₀ he0]; nlinarith
  have hGEqME : G = M * e := by rw [hMDef, div_mul_cancel₀ _ he0.ne']
  have hTenPowLeM : (10 : ℝ) ^ 8 ≤ M ^ 17 :=
    le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ M) (by norm_num : 2 ≤ 17))
  have hMNonneg : 0 ≤ M := by linarith
  have key : 64 * 10 ^ 5 * G ^ 3 ≤ e ^ 2 * Λ := by
    have h1 : 64 * 10 ^ 5 * G ^ 3 = (M ^ 3 * e ^ 2) * (64 * 10 ^ 5 * e) := by rw [hGEqME]; ring
    have h2 : (M ^ 3 * e ^ 2) * (64 * 10 ^ 5 * e) ≤ (M ^ 3 * e ^ 2) * M ^ 17 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : (M ^ 3 * e ^ 2) * M ^ 17 = e ^ 2 * M ^ 20 := by ring
    have h4 : e ^ 2 * M ^ 20 ≤ e ^ 2 * Λ := mul_le_mul_of_nonneg_left hΛ (by positivity)
    linarith
  have hG' : 0 < G + 2 := by linarith
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hEOneSqPos : 0 < e₁ ^ 2 := lt_of_lt_of_le he0 he
  have hGAddTwoCubeUpper : (G + 2) ^ 3 ≤ 8 * G ^ 3 := by nlinarith [sq_nonneg G, sq_nonneg (G + 2)]
  have hden : 8 * 10 ^ 5 * (G + 2) ^ 3 ≤ e * (e₁ ^ 2 * Λ) := by
    have : e * e ≤ e * e₁ ^ 2 := mul_le_mul_of_nonneg_left he he0.le
    nlinarith
  have hq : (G + 2) ^ 2 ≤ (G + 2) ^ 2 / e := le_div_self (by positivity) he0 (by linarith)
  have hnum : G + B + 2000 * (G + 2) * (2 * (G + 2) / e) ≤ 10 ^ 4 * ((G + 2) ^ 2 / e) := by
    have h1 : 2000 * (G + 2) * (2 * (G + 2) / e) = 4000 * ((G + 2) ^ 2 / e) := by ring
    nlinarith
  have hpos : 0 < e₁ ^ 2 / (8 * (G + 2)) * Λ := by positivity
  rw [div_le_iff₀ hpos]
  have hr : 10 ^ 4 * ((G + 2) ^ 2 / e) ≤ 1 / 10 * (e₁ ^ 2 / (8 * (G + 2)) * Λ) := by
    have hL : 10 ^ 4 * ((G + 2) ^ 2 / e) = 8 * 10 ^ 5 * (G + 2) ^ 3 / (80 * (G + 2) * e) := by
      first | (field_simp; ring) | field_simp
    have hTenthProductEq : 1 / 10 * (e₁ ^ 2 / (8 * (G + 2)) * Λ) = e * (e₁ ^ 2 * Λ) / (80 * (G + 2) * e) := by
      first | (field_simp; ring) | field_simp
    rw [hL, hTenthProductEq]
    exact div_le_div_of_nonneg_right hden (by positivity)
  linarith

theorem dist_approximants_le_six_mul (w : Setup2) {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc q a) {R B e₁ τ₁ ε₁ : ℝ} (K : w.RationalApproximantFamily sc.ω q sc.n a R B e₁ τ₁ ε₁)
    {X : SampleDomain → ZMod q} (hX : Uniform2 X) (hτ : sc.τ ≤ τ₁) (hR : R ≤ sc.G) (hB : B ≤ sc.G)
    (he₁ : 0 < e₁) (he : sc.e ≤ e₁ ^ 2) (hEOneLeTenth : e₁ ≤ 1 / 10) (hε₁ : ε₁ ≤ 1 / 4) :
    dist (J.Y X) (K.Y X) ≤ 6 * e₁ := by
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hG : 100 ≤ sc.G := hT.trans sc.threshold_le_half
  have he1 : sc.e ≤ 1 / 100 :=
    sc.power_bound.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hK : 0 < e₁ ^ 2 / (8 * (sc.G + 2)) := by positivity
  have hErrorEstimate := error_ratio_le_one_tenth hG he0 he1 hB he sc.lambdaLe
  have hε : sc.e + ε₁ + (sc.G + B + 2000 * (sc.G + 2) * (2 * (sc.G + 2) / sc.e)) /
      (e₁ ^ 2 / (8 * (sc.G + 2)) * sc.ω.Λ) < 1 := by linarith
  have hd := w.dist_le_of_reductions_close (J.approx X hX) (K.approx X hX) he0 (by linarith) (by linarith) hK sc.ω
    (reductions_close_for_most_primes w J K hX hτ) hε
  have hsq : Real.sqrt (8 * (sc.G + 2) * (e₁ ^ 2 / (8 * (sc.G + 2)))) = e₁ := by
    rw [mul_div_cancel₀ _ (by positivity : (8 * (sc.G + 2) : ℝ) ≠ 0)]
    exact Real.sqrt_sq he₁.le
  rw [hsq] at hd
  have : e₁ ^ 2 ≤ e₁ / 10 := by nlinarith
  linarith

end ZetaTheory.ApproximantComparison
