/- Reading edition
Shows nonnegative weighted box sums of rational path approximations remain approximable
with controlled parameters and reduce compatibly at most good primes, then assembles
approximant families and raises their order.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.AuxiliaryBounds.F.FoldedApproximationCombination
public import P.AuxiliaryBounds.D.DecreasingProfileListSums
public import P.PrimeCoordinates.P.PAdicDigitsAndFinitaryLinearActions
public import P.AuxiliaryBounds.M.MonotonicityOfEncodingAndApproximants
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.AuxiliaryBounds.U.UnitIntervalModelEstimates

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

theorem Setup2.weighted_box_sum_path_approx {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.A.M.F) (c : ι → ℝ≥0) (ω : PrimeWeights2) {R₀ B₀ e₀ e₁ S : ℝ} (hx0 : ∀ i ∈ s, (x i).mean2 = 0)
    (hx : ∀ i ∈ s, w.PathApproximation (x i) R₀ B₀ e₀) (hc : ∀ i ∈ s, c i ≤ 1) (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀)
    (hErrorLeOne5 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : 8 * S * N ^ 3 * (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) / e₁ ^ 3 ≤ ω.Λ) :
    w.PathApproximation (coneSum s fun i => c i • x i) (2 * S) (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) (20 * N * e₀) ∧
      ω.ForMostGoodPrimes e₁ fun P => dist (w.A.restrictValue P (coneSum s fun i => c i • x i)) (coneSum s fun i => c i • w.A.restrictValue P (x i)) ≤
        20 * N * e₀ + e₁ := by
  classical
  obtain ⟨K, hKDef⟩ : ∃ K : ℝ, K = e₁ ^ 2 / (8 * S * N ^ 2) := ⟨_, rfl⟩
  set H := (N : ℝ) * B₀ + 2000 * N * S * Real.log (2 * S / e₀) with hHDef
  set m := 2000 * S * Real.log (2 * S / e₀) with hmEq2
  have hNPos7 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNPos : (0 : ℝ) < N := by linarith
  have hSBound : 3 * (N : ℝ) ≤ S := by rw [hS]; nlinarith
  have hS0 : 0 < S := by linarith
  have hE0LeS : e₀ ≤ S := by linarith
  have hR₁ : 0 ≤ R₀ + 2 * e₀ := by linarith
  have hNRLeS : (N : ℝ) * (R₀ + 2 * e₀) ≤ S := by
    rw [hS]; exact mul_le_mul_of_nonneg_left (by linarith) hNPos.le
  have hDenomPos2 : 0 < 8 * S * (N : ℝ) ^ 2 := mul_pos (mul_pos (by norm_num) hS0) (pow_pos hNPos 2)
  have hK : 0 < K := by rw [hKDef]; exact div_pos (pow_pos he₁ 2) hDenomPos2
  have hm0 : 0 ≤ m := mul_nonneg (by linarith) (Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith)))
  have hHNonneg : 0 ≤ H := by rw [hHDef]; nlinarith
  have hex : ∀ i, ∃ y : w.A.M.F, i ∈ s → (w.A.isFiniteBasic y ∧ GridBounded y e₀ (R₀ + 2 * e₀) ∧ w.d.D y ≤ B₀ ∧
      |y.mean2| ≤ 2 * e₀ ∧ dist y (c i • x i) ≤ e₀ + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.exists_grid_approx_of_path (w.pathApproximation_smul (hx i hi) (hc i hi) (by linarith)) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hlen : s.toList.length = s.card := Finset.length_toList s
  have hcard : (s.toList.length : ℝ) ≤ N := by rw [hlen]; exact_mod_cast hs
  have hlen0 : (0 : ℝ) ≤ s.toList.length := Nat.cast_nonneg _
  obtain ⟨hZSpec, hBoundSpec, hTermSpec, hListSpec, hEstSpec, hTailSpec⟩ := w.foldr_combine_approx ω z (fun i => c i • x i) (H := H) (K := K) (m := m)
    (B₀ := B₀) (e₀ := e₀) he₀ hE0LeS hR₁ hNRLeS hK rfl (le_of_eq (by rw [hHDef]; ring)) s.toList
    (by rw [hlen]; exact hs) fun i hi => hz i (Finset.mem_toList.1 hi)
  refine ⟨⟨((s.toList.map z).foldr (· ⊞₂ ·) 0).center2, ?_, ?_⟩, ?_⟩
  · have hr : IsBoundedBy ((s.toList.map z).foldr (· ⊞₂ ·) 0) (s.toList.length * (R₀ + 2 * e₀)) := by
      unfold GridBounded at hBoundSpec
      unfold IsBoundedBy
      exact ⟨hBoundSpec.2.1, hBoundSpec.2.2⟩
    refine (IsRat.center2 w.additionLawsExistIff hZSpec hr).mono ?_ ?_
    · have h1 : (s.toList.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) hNRLeS
      have h2 : (s.toList.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (s.toList.length : ℝ) * (B₀ + m) := hTermSpec
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [hHDef, hmEq2]; ring
  · calc _ ≤ dist ((s.toList.map z).foldr (· ⊞₂ ·) 0).center2 ((s.toList.map z).foldr (· ⊞₂ ·) 0) +
          dist ((s.toList.map z).foldr (· ⊞₂ ·) 0) (coneSum s fun i => c i • x i) := dist_triangle _ _ _
      _ ≤ s.toList.length * (2 * e₀) + s.toList.length * (e₀ + 2 * e₀) := by
          refine add_le_add ?_ hEstSpec
          rw [Branch2.dist_centered_eq_abs_first_moment (mass_sub_eq_one w.A)]
          exact hListSpec
      _ ≤ 20 * N * e₀ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]
  · have hSqrtEq : √(8 * S * K) = e₁ / N := by
      rw [hKDef, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', hNPos.ne']]
      exact Real.sqrt_sq (div_pos he₁ hNPos).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have hLenMulLe : (s.toList.length : ℝ) * (H / (K * ω.Λ)) ≤ e₁ := by
      have hKMulLambdaPos : 0 < K * ω.Λ := mul_pos hK ω.lambda_pos2
      refine le_trans (mul_le_mul_of_nonneg_right hcard (div_nonneg hHNonneg hKMulLambdaPos.le)) ?_
      rw [← mul_div_assoc, div_le_iff₀ hKMulLambdaPos, hKDef,
        show e₁ * (e₁ ^ 2 / (8 * S * N ^ 2) * ω.Λ) = e₁ ^ 3 * ω.Λ / (8 * S * N ^ 2) by ring, le_div_iff₀ hDenomPos2]
      have : (N : ℝ) * H * (8 * S * N ^ 2) = 8 * S * N ^ 3 * H := by ring
      rw [this]
      linarith
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hTailSpec hLenMulLe fun P _ hP => ?_
    have h1 : dist (w.A.restrictValue P (coneSum s fun i => c i • x i)) (w.A.restrictValue P ((s.toList.map z).foldr (· ⊞₂ ·) 0)) ≤
        s.toList.length * (e₀ + 2 * e₀) := by
      refine (w.reduceFiltration_dist_le P _ _).trans ?_
      rw [dist_comm]
      exact hEstSpec
    have h3 : dist ((s.toList.map fun i => w.A.restrictValue P (z i)).foldr (· ⊞₂ ·) 0)
        (coneSum s fun i => c i • w.A.restrictValue P (x i)) ≤ s.toList.length * (e₀ + 2 * e₀) := by
      show dist (coneSum s fun i => w.A.restrictValue P (z i)) _ ≤ _
      refine (dist_finset_box_sum_le_sum_dist s _ _).trans ?_
      calc ∑ i ∈ s, dist (w.A.restrictValue P (z i)) (c i • w.A.restrictValue P (x i)) ≤ ∑ _i ∈ s, (e₀ + 2 * e₀) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [← ArithmeticModel.reduce_smul]
            exact (w.reduceFiltration_dist_le P _ _).trans (hz i hi).2.2.2.2
        _ = s.toList.length * (e₀ + 2 * e₀) := by rw [Finset.sum_const, nsmul_eq_mul, hlen]
    have h4 : (s.toList.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (s.toList.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ hNPos).le
        _ = e₁ := by field_simp
    rw [hSqrtEq] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.A.restrictValue P ((s.toList.map z).foldr (· ⊞₂ ·) 0))
          ((s.toList.map fun i => w.A.restrictValue P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ s.toList.length * (e₀ + 2 * e₀) + s.toList.length * (e₁ / N) + s.toList.length * (e₀ + 2 * e₀) :=
          add_le_add (add_le_add h1 hP) h3
      _ ≤ 20 * N * e₀ + e₁ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]

theorem Setup2.exists_weighted_sum2 {ω : PrimeWeights2} {q n : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N)
    (hN : 1 ≤ N) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {R₀ B₀ e₀ τ ε₀ e₁ S : ℝ}
    (J : ∀ i, w.RationalApproximantFamily ω q n (a i) R₀ B₀ e₀ τ ε₀) (hε₀ : 0 ≤ ε₀) (ha : ∀ i ∈ s, IsDecreasingProfile n (a i)) (hc : ∀ i ∈ s, c i ≤ 1)
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (hErrorLeOne5 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : 8 * S * N ^ 3 * (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) / e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.RationalApproximantFamily ω q n (fun m μ => ∑ i ∈ s, c i * a i m μ) (2 * S)
        (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) (30 * N * e₀ + e₁) τ (N * ε₀ + e₁),
      ∀ X, J'.Y X = coneSum s fun i => c i • (J i).Y X := by
  classical
  have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have hNPos7 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum := fun X (hX : Uniform2 X) => w.weighted_box_sum_path_approx s hs hN (fun i => (J i).Y X) c ω
    (fun i _ => (J i).mean X hX) (fun i _ => (J i).approx X hX) hc hR₀ hB₀ he₀ hErrorLeOne5 he₁ hS hΛ
  refine ⟨{ Y := fun X => coneSum s fun i => c i • (J i).Y X
            eqv := ?_
            mean := fun X hX => w.firstMoment_finsetBoxSum s c _ fun i _ => (J i).mean X hX
            fix := ?_
            approx := fun X hX => (hsum X hX).1.mono (w := w) le_rfl le_rfl (by nlinarith)
            names := ?_ }, fun X => rfl⟩
  · intro g E hE
    show g • coneSum s (fun i => c i • (J i).Y E) = coneSum s fun i => c i • (J i).Y (rename2 g E)
    rw [smul_finset_box_sum]
    exact congrArg (coneSum s) (funext fun i => by rw [smul_comm, (J i).eqv g E hE])
  · intro X hX g hg
    show g • coneSum s (fun i => c i • (J i).Y X) = coneSum s fun i => c i • (J i).Y X
    rw [smul_finset_box_sum]
    exact congrArg (coneSum s) (funext fun i => by rw [smul_comm, (J i).fix X hX g hg])
  · intro X hX
    have hWeightBound := PrimeWeights2.forMostGoodPrimes_finset_conj ω s (fun _ => ε₀)
      (fun i P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ n), IsApproximateReduction τ E (lift2 X) → dist (w.A.restrictValue P ((J i).Y X)) (w.cone2 P n (a i) E) ≤ e₀)
      fun i _ => (J i).names X hX
    refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hWeightBound (hsum X hX).2) ?_ fun P _ hP E hE => ?_
    · rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith
    · obtain ⟨h1, h2⟩ := hP
      show dist (w.A.restrictValue P (coneSum s fun i => c i • (J i).Y X)) (w.cone2 P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E) ≤ _
      rw [w.cone_finset_weighted_sum P s a c ha hE.1]
      have h3 : dist (coneSum s fun i => c i • w.A.restrictValue P ((J i).Y X)) (coneSum s fun i => c i • w.cone2 P n (a i) E) ≤
          s.card * e₀ := by
        refine (dist_finset_box_sum_le_sum_dist s _ _).trans ?_
        calc ∑ i ∈ s, dist (c i • w.A.restrictValue P ((J i).Y X)) (c i • w.cone2 P n (a i) E) ≤ ∑ _i ∈ s, e₀ := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [AuxiliaryTheory.MetricCone.dist_smul_smul]
              have hci : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i hi
              exact (mul_le_of_le_one_left dist_nonneg hci).trans (h1 i hi E hE)
          _ = s.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ _ := dist_triangle _ (coneSum s fun i => c i • w.A.restrictValue P ((J i).Y X)) _
        _ ≤ (20 * N * e₀ + e₁) + s.card * e₀ := add_le_add h2 h3
        _ ≤ 30 * N * e₀ + e₁ := by nlinarith

theorem Setup2.exists_weighted_sum {q : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.RationalApproximantFamily sc.ω q sc.n (a i) G₀ G₀ e₀ sc.τ ε₀) (hε₀ : 0 ≤ ε₀) (ha : ∀ i ∈ s, IsDecreasingProfile sc.n (a i))
    (hsupp : ∀ i ∈ s, ∀ m μ, a i m μ ≠ 0 → 1 < μ ∧ μ < sc.lo) (hc : ∀ i ∈ s, c i ≤ 1)
    (hle : ∀ m μ, ∑ i ∈ s, c i * a i m μ ≤ 1) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ sc.e)
    (he : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀) (hLogRatioLeT : Real.log (G₀ / e₀) ≤ sc.T)
    (hN' : (N : ℝ) ≤ Real.exp sc.T) (hG : 10 ^ 5 * N ^ 2 * sc.T * G₀ ≤ sc.G)
    (hMeasurable2 : 10 * sc.Y ^ sc.n ≤ sc.τ * q) (hq : Real.log q ≤ sc.T) :
    ∃ J' : w.VanishingWeights sc q (fun m μ => ∑ i ∈ s, c i * a i m μ), ∀ X, J'.Y X = coneSum s fun i => c i • (J i).Y X := by
  classical
  have hT := sc.hundred_le_T
  have hTBound2 := sc.threshold_le_half
  have hEPos := sc.tPowInvPos
  have hEOverT := sc.power_bound
  have hLambdaBound := sc.card_le2
  have hNPos7 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hTPos : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := hEOverT.trans (by rw [div_le_one hTPos]; linarith)
  have hErrorLeOne5 : e₀ ≤ 1 := by nlinarith
  have hGPos : 0 < sc.G := by linarith
  have hOneLeNT : (1 : ℝ) ≤ N * sc.T := by nlinarith
  have hNG0LeNSqTG0 : (N : ℝ) * G₀ ≤ N ^ 2 * sc.T * G₀ := by
    have : (N : ℝ) * G₀ * 1 ≤ N * G₀ * (N * sc.T) := mul_le_mul_of_nonneg_left hOneLeNT (by nlinarith)
    nlinarith
  set S := (N : ℝ) * (G₀ + 2) with hSDef7
  have hS0 : 0 < S := by rw [hSDef7]; nlinarith
  have hSBound : S ≤ 3 * N * G₀ := by rw [hSDef7]; nlinarith
  have hLogRatioNonneg : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith))
  have hLogNLeT : Real.log N ≤ sc.T := (Real.log_le_iff_le_exp (by linarith)).2 hN'
  have hLogRatioLeThreeT : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have hRatioLeBound : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
      rw [div_le_iff₀ he₀, mul_assoc, div_mul_cancel₀ _ he₀.ne']
      linarith
    have hpos : 0 < 2 * S / e₀ := div_pos (by linarith) he₀
    have hG0DivE0Pos : 0 < G₀ / e₀ := div_pos (by linarith) he₀
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos hRatioLeBound
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (by positivity) hG0DivE0Pos.ne', Real.log_mul (by norm_num) (by positivity)]
      _ ≤ 5 + sc.T + sc.T := by
          have : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          linarith
      _ ≤ 3 * sc.T := by linarith
  have hmid : 2000 * N * S * Real.log (2 * S / e₀) ≤ 2000 * N * (3 * N * G₀) * (3 * sc.T) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hSBound (by positivity)) hLogRatioLeThreeT hLogRatioNonneg (by nlinarith)
  have hH : (N : ℝ) * G₀ + 2000 * N * S * Real.log (2 * S / e₀) ≤ sc.G := by nlinarith
  have hTwoSLeG : 2 * S ≤ sc.G := by nlinarith
  have hΛ : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ hLambdaBound
    have hN2 : (N : ℝ) ^ 2 ≤ sc.G := by nlinarith
    have hNCubeLeGSq : (N : ℝ) ^ 3 ≤ sc.G ^ 2 := by
      calc (N : ℝ) ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ hNPos7 (by norm_num)
        _ = (N ^ 2) ^ 2 := by ring
        _ ≤ sc.G ^ 2 := pow_le_pow_left₀ (by positivity) hN2 2
    have hSLeG : S ≤ sc.G := by linarith
    have hNumerNonneg : 0 ≤ (N : ℝ) * G₀ + 2000 * N * S * Real.log (2 * S / e₀) := by positivity
    have hnum : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) ≤ 8 * sc.G ^ 4 := by
      calc 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) ≤ 8 * sc.G * sc.G ^ 2 * sc.G := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hSLeG (by norm_num)) hNCubeLeGSq (by positivity)
              (by positivity)) hH hNumerNonneg (by positivity)
        _ = 8 * sc.G ^ 4 := by ring
    have hDenomPos : 0 < (sc.e / 2) ^ 3 := by positivity
    calc 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤
          8 * sc.G ^ 4 / (sc.e / 2) ^ 3 := div_le_div_of_nonneg_right hnum hDenomPos.le
      _ = 64 * (sc.G / sc.e) ^ 3 * sc.G := by field_simp; ring
      _ ≤ 64 * (sc.G / sc.e) ^ 3 * (sc.G / sc.e) :=
          mul_le_mul_of_nonneg_left (le_div_self hGPos.le hEPos he1)
            (mul_nonneg (by norm_num) (pow_nonneg (div_pos hGPos hEPos).le 3))
      _ = 64 * (sc.G / sc.e) ^ 4 := by ring
      _ ≤ (sc.G / sc.e) ^ 16 * (sc.G / sc.e) ^ 4 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_pos hGPos hEPos).le 4)
          have hr : (100 : ℝ) ≤ sc.G / sc.e := by linarith [le_div_self hGPos.le hEPos he1]
          calc (64 : ℝ) ≤ sc.G / sc.e := by linarith
            _ ≤ (sc.G / sc.e) ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
      _ = (sc.G / sc.e) ^ 20 := by ring
  obtain ⟨J', hJ'⟩ := w.exists_weighted_sum2 s hs hN a c J hε₀ ha hc hG₀ (by linarith) he₀ hErrorLeOne5 (half_pos hEPos) hSDef7 hΛ
  obtain ⟨jMono, hJMono⟩ := J'.mono (w := w) (R' := sc.G) (B' := sc.G) (e' := sc.e) (τ' := sc.τ) (ε' := sc.e)
    hTwoSLeG hH (by linarith) le_rfl (by linarith)
  have hSumEqListSum : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨{ toRationalApproximantFamily := jMono, toBoundedStep := ?_, le_one := hle, supp := ?_, hat := hMeasurable2, q_le := hq }, fun X => ?_⟩
  · rw [hSumEqListSum]
    exact bounded_step_list_sum _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)
  · intro m μ h
    obtain ⟨i, hi, hTermNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hsupp i hi m μ (right_ne_zero_of_mul hTermNeZero)
  · show jMono.Y X = _
    rw [hJMono]
    exact hJ' X

theorem Setup2.RationalApproximantFamily.raise_order_of_vanishing {ω : PrimeWeights2} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile 1 a)
    {R B e τ ε : ℝ} (J : w.RationalApproximantFamily ω q 1 a R B e τ ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ J' : w.RationalApproximantFamily ω q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, mean := J.mean, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  refine PrimeWeights2.ForMostGoodPrimes.mono ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
  have hCompNondeg : Uniform2 (reduce2 (P : ℕ) 1 ∘ E) := hE.1.comp (balanced_reduce (p := (P : ℕ)) hn)
  have hCompReduceEq : ∀ ω', E ω' = project2 ((P : ℕ) ^ n) (lift2 X) ω' → (reduce2 (P : ℕ) 1 ∘ E) ω' = project2 ((P : ℕ) ^ 1) (lift2 X) ω' := by
    intro ω' h
    simp only [Function.comp_apply, h, project2, reduce2]
    rw [ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow (P : ℕ) hn)]
  have hpr : prob (fun ω' => (reduce2 (P : ℕ) 1 ∘ E) ω' ≠ project2 ((P : ℕ) ^ 1) (lift2 X) ω') ≤
      prob (fun ω' => E ω' ≠ project2 ((P : ℕ) ^ n) (lift2 X) ω') :=
    MeasureTheory.measureReal_mono (fun ω' h h' => h (hCompReduceEq ω' h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.cone2 P n a E = w.cone2 P 1 a (reduce2 (P : ℕ) 1 ∘ E) := by
    unfold Setup2.cone2
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.layered_digit_sum_truncate (w.sys P h7) ha hn hE.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  exact hP _ ⟨hCompNondeg, hpr.trans hE.2⟩

end ZeroEstimates
