/- Reading edition
Bounds the entropy of quotient digit maps by card times log q, and shows first moments
vanish on box sums. It proves norm subadditivity and bounds the norm of a centered
combination by 10T⁴K.
-/

module
public import P.AuxiliaryBounds.R.RationalPathApproximationBounds
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.AuxiliaryBounds.R.RationalSubspaceRandomSumBound
public import P.AuxiliaryBounds.C.CenteredPartitionsAndIndependentGram

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates.EntropyNormBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem entropy_div_le_card_log {κ : Type} [Fintype κ] [DecidableEq κ] {q : ℕ} [NeZero q] (L : κ → SampleDomain → ZMod q)
    (hL : Uniform2 fun ω k => L k ω) (Ω : κ → ℕ) :
    H (fun ω k => (L k ω).val / Ω k) ≤ Fintype.card κ * Real.log q := by
  have h1 : H (fun ω k => (L k ω).val / Ω k) ≤ H (fun ω k => L k ω) :=
    entropy_le_of_measurable hL.1 (fun ω ω' h => by
      funext k
      have := congrFun h k
      simp only [this])
  refine h1.trans (le_of_eq ?_)
  rw [hL.H]
  simp [Fintype.card_fun, ZMod.card, Real.log_pow]

theorem entropy_blocks_le {σ : Type} [Fintype σ] [DecidableEq σ] {N q : ℕ} [NeZero q] (L : σ × Fin N → SampleDomain → ZMod q)
    (hL : Uniform2 fun ω k => L k ω) (Ω : σ → ℕ) {z : ℝ} (hq : Real.log q ≤ z) :
    H (fun ω (k : σ × Fin N) => (L k ω).val / Ω k.1) ≤ Fintype.card σ * N * z := by
  refine (entropy_div_le_card_log L hL (fun k => Ω k.1)).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left hq (by positivity)

theorem firstMoment_boxSum_add {A : ArithmeticModel} {κ : Type} [Fintype κ] (S : κ → A.M.F) (F : A.M.F) (t : ℝ≥0)
    (hS : ∀ k, (S k).mean2 = 0) (hF : F.mean2 = 0) : (coneSum Finset.univ S ⊞₂ t • F).mean2 = 0 := by
  rw [Filtration2.degree_box, Filtration2.degree_smul, hF, mul_zero, add_zero]
  unfold coneSum
  generalize (Finset.univ : Finset κ).toList = l
  induction l with
  | nil => exact Filtration2.first_moment_eq_zero2
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [Filtration2.degree_box, hS i, ih, add_zero]

theorem pathApprox_scaled_partition (w : Setup2) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) (r : ℝ≥0) {K z T T' N R δ : ℝ}
    {m : ℕ} (hHeightLeKz : H Z ≤ K * z) (hK1 : 1 ≤ K) (hK : K ≤ T * N) (hZNonneg3 : 0 ≤ z) (hzLeT : z ≤ T) (hT : 100 ≤ T)
    (hN1 : 1 ≤ N) (hR1 : 1 ≤ R) (hT' : T' = T ^ 20) (hδ : δ = T'⁻¹) (hr1 : 1 ≤ (r : ℝ))
    (hRadiusBound8 : (r : ℝ) ≤ 2 * T ^ 3) (hm : 2 ≤ m) :
    w.PathApproximation (r • partitionValue w.A.toEquivariantModel Z) ((N * R * T') ^ m) (r * (2000 * (Real.sqrt (K * z) + 2))) δ := by
  have hKZNonneg : 0 ≤ K * z := mul_nonneg (by linarith) hZNonneg3
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (K * z) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 ≤ s := hs ▸ Real.sqrt_nonneg _
  have hsq : s ^ 2 = K * z := hs ▸ Real.sq_sqrt hKZNonneg
  have hM1 : 1 ≤ s + 1 := by linarith
  have hHZLeSAddOneSq : H Z ≤ (s + 1) ^ 2 := by nlinarith
  have hOneLeT17 : 1 ≤ T := by linarith
  have hOneLeTPrime : 1 ≤ T' := by rw [hT']; exact one_le_pow₀ hOneLeT17
  have hDeltaPos : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact inv_le_one_of_one_le₀ hOneLeTPrime
  have hr0 : (0 : ℝ) < r := by linarith
  have hδr : 0 < δ / r := div_pos hDeltaPos hr0
  have hDeltaDivRLeOne : δ / r ≤ 1 := (div_le_one hr0).mpr (hδ1.trans hr1)
  have hA := Setup2.PathApproximation.smul w (pathApprox_partitionElement w hDataZ hM1 hδr hDeltaDivRLeOne hHZLeSAddOneSq) r
  refine Setup2.PathApproximation.mono w hA ?_ ?_ ?_
  · have hz' : K * z ≤ T * N * T := by
      have := mul_le_mul hK hzLeT hZNonneg3 (by positivity)
      linarith
    have hsle : s ≤ K * z + 1 := by nlinarith
    have hM2 : (s + 1) ^ 2 ≤ 4 * T ^ 2 * N := by nlinarith
    have e1 : (r : ℝ) * (10 * (s + 1) ^ 2 / (δ / r)) = 10 * (r : ℝ) ^ 2 * (s + 1) ^ 2 * T' := by
      rw [hδ]; field_simp
    have hHundredSixtyLeTPow : (160 : ℝ) ≤ T ^ 12 := le_trans (by nlinarith : (160 : ℝ) ≤ T ^ 2) (pow_le_pow_right₀ hOneLeT17 (by norm_num))
    have hOneLeNRTPrime : 1 ≤ N * R * T' :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 hR1) hOneLeTPrime
    rw [e1]
    calc 10 * (r : ℝ) ^ 2 * (s + 1) ^ 2 * T' ≤ 10 * (2 * T ^ 3) ^ 2 * (4 * T ^ 2 * N) * T' := by gcongr
      _ = (160 * T ^ 8) * (N * T') := by ring
      _ ≤ (N * T') * (N * T') := by
          have h : 160 * T ^ 8 ≤ N * T' := by
            rw [hT']
            calc 160 * T ^ 8 ≤ T ^ 12 * T ^ 8 := by gcongr
              _ = T ^ 20 := by ring
              _ ≤ N * T ^ 20 := le_mul_of_one_le_left (by positivity) hN1
          exact mul_le_mul_of_nonneg_right h (by positivity)
      _ ≤ (N * R * T') ^ 2 := by
          rw [sq]
          have : N * T' ≤ N * R * T' := by
            have h := mul_le_mul_of_nonneg_left hR1 (by linarith : (0 : ℝ) ≤ N)
            nlinarith
          exact mul_le_mul this this (by positivity) (by positivity)
      _ ≤ (N * R * T') ^ m := pow_le_pow_right₀ hOneLeNRTPrime hm
  · exact le_of_eq (by ring)
  · exact le_of_eq (by field_simp)

theorem norm_midpoint_le_add {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y : X) :
    norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have h := dist_box_eq_of_compatible x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem norm_finsetBoxSum_le {A : ArithmeticModel} {κ : Type} (s : Finset κ) (S : κ → A.M.F) :
    norm2 (coneSum s S) ≤ ∑ k ∈ s, norm2 (S k) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (norm_midpoint_le_add _ _).trans (add_le_add le_rfl ih)

theorem norm_centered_le {A : ArithmeticModel} {κ : Type} [Fintype κ] (S : κ → A.M.F) (F : A.M.F) (r : ℝ≥0) {K z T : ℝ}
    (hS : ∀ k, norm2 (S k) ≤ 2 * Real.sqrt (2 * T)) (hF : norm2 F ^ 2 ≤ K * z) (hcard : (Fintype.card κ : ℝ) = K)
    (hK1 : 1 ≤ K) (hZNonneg3 : 0 ≤ z) (hzLeT : z ≤ T) (hT : 100 ≤ T) (hRadiusBound8 : (r : ℝ) ≤ 2 * T ^ 3)
    (hFirstMomentZero7 : (coneSum Finset.univ S ⊞₂ (2 * r) • F).mean2 = 0) :
    norm2 (coneSum Finset.univ S ⊞₂ (2 * r) • F).center2 ≤ 10 * T ^ 4 * K := by
  rw [center_eq_self_of_firstMoment_zero hFirstMomentZero7]
  have hOneLeT17 : 1 ≤ T := by linarith
  have hsum : ∑ k, norm2 (S k) ≤ K * (2 * Real.sqrt (2 * T)) := by
    calc ∑ k, norm2 (S k) ≤ ∑ _k : κ, 2 * Real.sqrt (2 * T) := Finset.sum_le_sum fun k _ => hS k
      _ = K * (2 * Real.sqrt (2 * T)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hSqrtTwoTLeTwoT : Real.sqrt (2 * T) ≤ 2 * T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hOneLeKT : 1 ≤ K * T := one_le_mul_of_one_le_of_one_le hK1 hOneLeT17
  have hFn : norm2 F ≤ K * T := by
    have h1 : K * z ≤ (K * T) ^ 2 := by
      have : K * z ≤ K * T := mul_le_mul_of_nonneg_left hzLeT (by linarith)
      nlinarith
    exact (pow_le_pow_iff_left₀ (normOf_nonneg _) (by linarith) (by norm_num)).mp (hF.trans h1)
  have hFourLeTCube : (4 : ℝ) ≤ T ^ 3 := le_trans (by linarith) (le_self_pow₀ hOneLeT17 (by norm_num))
  have hFourTLeTFour : 4 * T ≤ T ^ 4 := by
    calc 4 * T ≤ T ^ 3 * T := mul_le_mul_of_nonneg_right hFourLeTCube (by linarith)
      _ = T ^ 4 := by ring
  have hr0 : (0 : ℝ) ≤ r := r.2
  calc norm2 (coneSum Finset.univ S ⊞₂ (2 * r) • F) ≤ norm2 (coneSum Finset.univ S) + norm2 ((2 * r) • F) := norm_midpoint_le_add _ _
    _ = norm2 (coneSum Finset.univ S) + 2 * r * norm2 F := by rw [normOf_smul]; push_cast; ring
    _ ≤ K * (2 * (2 * T)) + 2 * (2 * T ^ 3) * (K * T) := by
        have h1 : norm2 (coneSum Finset.univ S) ≤ K * (2 * (2 * T)) :=
          (norm_finsetBoxSum_le _ _).trans (hsum.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith)))
        have h2 : 2 * (r : ℝ) * norm2 F ≤ 2 * (2 * T ^ 3) * (K * T) :=
          mul_le_mul (by linarith) hFn (normOf_nonneg _) (by positivity)
        linarith
    _ = K * (4 * T) + 4 * T ^ 4 * K := by ring
    _ ≤ K * T ^ 4 + 4 * T ^ 4 * K := by gcongr
    _ ≤ 10 * T ^ 4 * K := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ T by linarith) 4]

end ZeroEstimates.EntropyNormBounds
