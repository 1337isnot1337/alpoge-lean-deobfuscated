/- Reading edition
Bounds the norm of a combined approximant by 2√T times the number of components. It also
proves real inequalities controlling the combined error terms and parameter sizes with a
constant c depending on the structure.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.W.WindowedLiftGramEstimates
public import P.AuxiliaryBounds.P.PlainCombinedApproximantBudget

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem combinedApproximant_norm_le (w : Setup2 L) (sc : InfiniteDepthScaling) (β : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc β (q α) (a α))
    (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (hX : Uniform2 fun ω α => X α ω) :
    norm2 (w.combinedApproximant J X) ≤ 2 * √sc.T * Fintype.card σ := by
  have hz : ∀ l : List σ, (l.map fun _ => (0 : w.W.M.F)).foldr (· ⊞₂ ·) 0 = 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.foldr_cons, ih]; exact zero_box _
  have h0 : coneSum Finset.univ (fun _ : σ => (0 : w.W.M.F)) = 0 := by
    unfold coneSum
    exact hz _
  have hU : ∀ α, Uniform2 (X α) := fun α => ((nondegenerate_family_iff.mp hX).1 α)
  have hlip := dist_finset_box_sum_le_sum_dist Finset.univ (fun α => (J α).Y (X α)) (fun _ => (0 : w.W.M.F))
  rw [h0] at hlip
  have hle : ∀ α ∈ Finset.univ, dist ((J α).Y (X α)) 0 ≤ 2 * √sc.T := fun α _ =>
    Setup2.VanishingWeights.norm_le_of_boundedBy w (J α) (hU α)
  calc norm2 (w.combinedApproximant J X) = dist (coneSum Finset.univ fun α => (J α).Y (X α)) 0 := rfl
    _ ≤ ∑ α, dist ((J α).Y (X α)) 0 := hlip
    _ ≤ ∑ _α : σ, 2 * √sc.T := Finset.sum_le_sum hle
    _ = 2 * √sc.T * Fintype.card σ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem combined_error_terms_le {T N k z ε β ζ radius7 δ supportedSet : ℝ} (hT : 100 ≤ T) (hc1 : 1 ≤ supportedSet) (hLeT5 : supportedSet ≤ T)
    (hkOne2 : 1 ≤ k) (hk : k ≤ T) (hZNonneg3 : 0 ≤ z) (hz : z ≤ T) (hε0 : 0 ≤ ε) (hε : ε ≤ 1) (hN : T ^ 9 ≤ N)
    (hβ : N ≤ β) (hZetaNonneg : 0 ≤ ζ) (hζ : ζ ≤ 2 * √T * k) (hs0 : 0 ≤ radius7) (hδ : δ = 1 / (N * T ^ 5)) :
    N * k * β / (2 * T) + N * ((supportedSet + 1) * (ε * √k) + δ) * (10 * min radius7 (β * T) * √(k * z)) +
        (√N * (ζ + ((supportedSet + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * (10 * min radius7 (β * T) * √(k * z)) ≤
      N * k * (β / T + 400 * supportedSet * ε * radius7 * √z) := by
  have hTPos17 : 0 < T := by linarith
  have hOneLeT : 1 ≤ T := by linarith
  have hKNonneg11 : 0 ≤ k := by linarith
  have hOneLeTNinth : 1 ≤ T ^ 9 := one_le_pow₀ hOneLeT
  have hN1 : 1 ≤ N := le_trans hOneLeTNinth hN
  have hNPos7 : 0 < N := by linarith
  have hBetaPos : 0 < β := by linarith
  have hBetaTNonneg : 0 ≤ β * T := by positivity
  set m := min radius7 (β * T) with hm
  have hm0 : 0 ≤ m := le_min hs0 hBetaTNonneg
  have hm1 : m ≤ radius7 := min_le_left _ _
  have hMLeBetaT : m ≤ β * T := min_le_right _ _
  have hSqrtKZEq : √(k * z) = √k * √z := Real.sqrt_mul hKNonneg11 z
  have hSqrtKMulSelf : √k * √k = k := Real.mul_self_sqrt hKNonneg11
  have hSqrtKZLeT : √(k * z) ≤ T := by
    rw [show T = √(T ^ 2) from (Real.sqrt_sq hTPos17.le).symm]
    apply Real.sqrt_le_sqrt
    calc k * z ≤ T * T := mul_le_mul hk hz hZNonneg3 hTPos17.le
      _ = T ^ 2 := by ring
  have hSqrtNMulSelf : √N * √N = N := Real.mul_self_sqrt hNPos7.le
  have hSqrtNNonneg : 0 ≤ √N := Real.sqrt_nonneg N
  have hOneLeSqrtN3 : 1 ≤ √N := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN1
  have hSqrtNLeN2 : √N ≤ N := by
    calc √N = √N * 1 := by ring
      _ ≤ √N * √N := by gcongr
      _ = N := hSqrtNMulSelf
  have hSqrtTNonneg : 0 ≤ √T := Real.sqrt_nonneg T
  have hSqrtZNonneg : 0 ≤ √z := Real.sqrt_nonneg z
  have hSqrtKNonneg : 0 ≤ √k := Real.sqrt_nonneg k
  have hSqrtKZNonneg : 0 ≤ √(k * z) := Real.sqrt_nonneg _
  have hDeltaNonneg : 0 ≤ δ := by rw [hδ]; positivity
  have hScaledSqrtKZLe : 10 * m * √(k * z) ≤ 10 * (β * T) * T := by
    calc 10 * m * √(k * z) = 10 * (m * √(k * z)) := by ring
      _ ≤ 10 * ((β * T) * T) := by gcongr
      _ = 10 * (β * T) * T := by ring
  have hScaledSqrtKZNonneg : 0 ≤ 10 * m * √(k * z) := by positivity
  have hTSqLower : 10000 ≤ T ^ 2 := by nlinarith
  have hEventually17 : 80 * √T * T ^ 3 ≤ √N := by
    rw [Real.le_sqrt (by positivity) hNPos7.le]
    have hsq : (√T) ^ 2 = T := Real.sq_sqrt hTPos17.le
    have h7 : (80 * √T * T ^ 3) ^ 2 = 6400 * T ^ 7 := by
      calc (80 * √T * T ^ 3) ^ 2 = 6400 * (√T) ^ 2 * T ^ 6 := by ring
        _ = 6400 * T ^ 7 := by rw [hsq]; ring
    rw [h7]
    have h6 : 6400 * T ^ 7 ≤ T ^ 9 := by
      calc 6400 * T ^ 7 ≤ T ^ 2 * T ^ 7 := by gcongr; linarith
        _ = T ^ 9 := by ring
    linarith
  have hA : N * (ε * √k) * (10 * m * √(k * z)) ≤ 10 * N * k * ε * radius7 * √z := by
    rw [hSqrtKZEq]
    have e : N * (ε * √k) * (10 * m * (√k * √z)) = 10 * N * (√k * √k) * ε * m * √z := by ring
    rw [e, hSqrtKMulSelf]
    gcongr
  have hB : √N * (ε * √k) * (10 * m * √(k * z)) ≤ 10 * N * k * ε * radius7 * √z := by
    rw [hSqrtKZEq]
    have e : √N * (ε * √k) * (10 * m * (√k * √z)) = 10 * √N * (√k * √k) * ε * m * √z := by ring
    rw [e, hSqrtKMulSelf]
    gcongr
  have hC : √N * ζ * (10 * m * √(k * z)) ≤ N * k * β / (4 * T) := by
    have h1 : √N * ζ * (10 * m * √(k * z)) ≤ √N * (2 * √T * k) * (10 * (β * T) * T) := by
      calc √N * ζ * (10 * m * √(k * z)) ≤ √N * (2 * √T * k) * (10 * m * √(k * z)) := by gcongr
        _ ≤ √N * (2 * √T * k) * (10 * (β * T) * T) := by gcongr
    have h2 : √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) ≤ N * k * β := by
      have e : √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) = (80 * √T * T ^ 3) * √N * (k * β) := by ring
      rw [e]
      have hKBetaNonneg : 0 ≤ k * β := by positivity
      calc (80 * √T * T ^ 3) * √N * (k * β) ≤ √N * √N * (k * β) := by gcongr
        _ = N * k * β := by rw [hSqrtNMulSelf]; ring
    rw [le_div_iff₀ (by positivity)]
    calc √N * ζ * (10 * m * √(k * z)) * (4 * T)
        ≤ √N * (2 * √T * k) * (10 * (β * T) * T) * (4 * T) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ N * k * β := h2
  have hNN : N ≤ N ^ 2 := by nlinarith
  have hDeltaProductBound : (N * δ + √N * δ + 32 * N ^ 2 * δ) * (10 * m * √(k * z)) ≤
      34 * N ^ 2 * δ * (10 * m * √(k * z)) := by
    have h1 : N * δ + √N * δ + 32 * N ^ 2 * δ ≤ 34 * N ^ 2 * δ := by
      have a1 : N * δ ≤ N ^ 2 * δ := mul_le_mul_of_nonneg_right hNN hDeltaNonneg
      have a2 : √N * δ ≤ N ^ 2 * δ := mul_le_mul_of_nonneg_right (hSqrtNLeN2.trans hNN) hDeltaNonneg
      linarith
    exact mul_le_mul_of_nonneg_right h1 hScaledSqrtKZNonneg
  have hD : 34 * N ^ 2 * δ * (10 * m * √(k * z)) ≤ N * k * β / (4 * T) := by
    rw [hδ]
    have hTFifthBound : 0 < T ^ 5 := by positivity
    have e1 : 34 * N ^ 2 * (1 / (N * T ^ 5)) = 34 * N / T ^ 5 := by field_simp
    rw [e1]
    have h3 : 34 * N / T ^ 5 * (10 * m * √(k * z)) ≤ 34 * N / T ^ 5 * (10 * (β * T) * T) :=
      mul_le_mul_of_nonneg_left hScaledSqrtKZLe (by positivity)
    have h4 : 34 * N / T ^ 5 * (10 * (β * T) * T) ≤ N * k * β / (4 * T) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hTFifthBound (by positivity)]
      have hTSqLeKTSq : T ^ 2 ≤ k * T ^ 2 := le_mul_of_one_le_left (by positivity) hkOne2
      have hKTSqLower : 1360 ≤ k * T ^ 2 := by linarith
      have hNBetaTCubeNonneg : 0 ≤ N * β * T ^ 3 := by positivity
      calc 34 * N * (10 * (β * T) * T) * (4 * T) = 1360 * (N * β * T ^ 3) := by ring
        _ ≤ (k * T ^ 2) * (N * β * T ^ 3) := mul_le_mul_of_nonneg_right hKTSqLower hNBetaTCubeNonneg
        _ = N * k * β * T ^ 5 := by ring
    linarith
  have hsplit : N * k * β / (2 * T) + N * ((supportedSet + 1) * (ε * √k) + δ) * (10 * m * √(k * z)) +
        (√N * (ζ + ((supportedSet + 1) * (ε * √k) + δ)) + 32 * N ^ 2 * δ) * (10 * m * √(k * z)) =
      N * k * β / (2 * T) + (supportedSet + 1) * (N * (ε * √k) * (10 * m * √(k * z))) +
        (supportedSet + 1) * (√N * (ε * √k) * (10 * m * √(k * z))) + √N * ζ * (10 * m * √(k * z)) +
        (N * δ + √N * δ + 32 * N ^ 2 * δ) * (10 * m * √(k * z)) := by ring
  rw [hsplit]
  have hc0 : 0 ≤ supportedSet + 1 := by linarith
  have hA' := mul_le_mul_of_nonneg_left hA hc0
  have hB' := mul_le_mul_of_nonneg_left hB hc0
  have hWeightedSqrtZNonneg : 0 ≤ 10 * N * k * ε * radius7 * √z := by positivity
  have hWeightedSqrtZBound : 2 * ((supportedSet + 1) * (10 * N * k * ε * radius7 * √z)) ≤ 40 * supportedSet * (10 * N * k * ε * radius7 * √z) := by
    have h2 : 2 * (supportedSet + 1) ≤ 40 * supportedSet := by linarith
    calc 2 * ((supportedSet + 1) * (10 * N * k * ε * radius7 * √z)) = (2 * (supportedSet + 1)) * (10 * N * k * ε * radius7 * √z) := by
          ring
      _ ≤ 40 * supportedSet * (10 * N * k * ε * radius7 * √z) := mul_le_mul_of_nonneg_right h2 hWeightedSqrtZNonneg
  have hfin : N * k * β / (2 * T) + N * k * β / (4 * T) + N * k * β / (4 * T) = N * k * β / T := by
    field_simp; ring
  have hrhs : N * k * (β / T + 400 * supportedSet * ε * radius7 * √z) =
      N * k * β / T + 40 * supportedSet * (10 * N * k * ε * radius7 * √z) := by ring
  rw [hrhs]
  linarith

theorem parameter_size_bounds {N R T β G k ε δ supportedSet : ℝ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hT : 100 ≤ T) (hc1 : 1 ≤ supportedSet)
    (hLeT5 : supportedSet ≤ T) (hExpOneLeBetaG : Real.exp 1 ≤ β * G) (hk : 1 ≤ k) (hε0 : 0 ≤ ε) (hδ : δ = 1 / (N * T ^ 5)) :
    2 * (N * (supportedSet * R + 2)) ≤ (N * R * T) ^ 12 ∧
      2 * N * supportedSet * (N * (supportedSet * R + 2)) * Real.log (2 * (N * (supportedSet * R + 2)) / δ) ≤ (N * R * T) ^ 12 ∧
      2 * N * supportedSet * (N * (supportedSet * R + 2)) * Real.log (2 * (N * (supportedSet * R + 2)) / δ) ≤
        (N * R * T * Real.log (β * G)) ^ 12 ∧
      √N * ((supportedSet + 1) * (ε * √k) + δ) + 5 * N * δ ≤ 4 * supportedSet * (ε + 1 / T) * √(k * N) := by
  have hTPos17 : 0 < T := by linarith
  have hNPos7 : 0 < N := by linarith
  have hRPos : 0 < R := by linarith
  have hc0 : 0 < supportedSet := by linarith
  have hx1 : 100 ≤ N * R * T := by
    have : 1 * 1 * 100 ≤ N * R * T := by gcongr
    linarith
  have hx0 : 0 < N * R * T := by linarith
  have hS0 : 0 < N * (supportedSet * R + 2) := by positivity
  have hS : N * (supportedSet * R + 2) ≤ 3 * (N * R * T) := by
    have h1 : supportedSet * R ≤ T * R := mul_le_mul_of_nonneg_right hLeT5 hRPos.le
    have h2 : 2 ≤ 2 * (R * T) := by nlinarith
    nlinarith
  have hDeltaNonneg : 0 < δ := by rw [hδ]; positivity
  have hNRTLePow : N * R * T ≤ (N * R * T) ^ 11 := le_self_pow₀ (by linarith) (by norm_num)
  have hrange : 2 * (N * (supportedSet * R + 2)) ≤ (N * R * T) ^ 12 := by
    have e : (N * R * T) ^ 12 = (N * R * T) ^ 11 * (N * R * T) := by ring
    rw [e]
    have : 6 ≤ (N * R * T) ^ 11 := by linarith
    nlinarith
  have hDivDeltaEq : 2 * (N * (supportedSet * R + 2)) / δ = 2 * (N * (supportedSet * R + 2)) * (N * T ^ 5) := by
    rw [hδ]; field_simp
  have hLogDivDeltaLe : Real.log (2 * (N * (supportedSet * R + 2)) / δ) ≤ 2 * (N * (supportedSet * R + 2)) * (N * T ^ 5) := by
    rw [hDivDeltaEq]
    have hpos : 0 < 2 * (N * (supportedSet * R + 2)) * (N * T ^ 5) := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hScaledLogBound : 2 * N * supportedSet * (N * (supportedSet * R + 2)) * Real.log (2 * (N * (supportedSet * R + 2)) / δ) ≤
      36 * (N ^ 4 * R ^ 2 * T ^ 8) := by
    have hc : 0 ≤ 2 * N * supportedSet * (N * (supportedSet * R + 2)) := by positivity
    calc 2 * N * supportedSet * (N * (supportedSet * R + 2)) * Real.log (2 * (N * (supportedSet * R + 2)) / δ)
        ≤ 2 * N * supportedSet * (N * (supportedSet * R + 2)) * (2 * (N * (supportedSet * R + 2)) * (N * T ^ 5)) :=
          mul_le_mul_of_nonneg_left hLogDivDeltaLe hc
      _ = 4 * N ^ 2 * T ^ 5 * supportedSet * (N * (supportedSet * R + 2)) ^ 2 := by ring
      _ ≤ 4 * N ^ 2 * T ^ 5 * T * (3 * (N * R * T)) ^ 2 := by gcongr
      _ = 36 * (N ^ 4 * R ^ 2 * T ^ 8) := by ring
  have hEventually17 : 36 * (N ^ 4 * R ^ 2 * T ^ 8) ≤ (N * R * T) ^ 12 := by
    have hNFourthLeTwelfth : N ^ 4 ≤ N ^ 12 := pow_le_pow_right₀ hN (by norm_num)
    have hRSqLeTwelfth : R ^ 2 ≤ R ^ 12 := pow_le_pow_right₀ hR (by norm_num)
    have hTFourthLower : 36 ≤ T ^ 4 := by
      have : (100 : ℝ) ^ 4 ≤ T ^ 4 := by gcongr
      norm_num at this ⊢; linarith
    have hPowerProductLe : N ^ 4 * R ^ 2 * T ^ 8 ≤ N ^ 12 * R ^ 12 * T ^ 8 :=
      mul_le_mul_of_nonneg_right (mul_le_mul hNFourthLeTwelfth hRSqLeTwelfth (by positivity) (by positivity)) (by positivity)
    calc 36 * (N ^ 4 * R ^ 2 * T ^ 8) ≤ T ^ 4 * (N ^ 4 * R ^ 2 * T ^ 8) :=
          mul_le_mul_of_nonneg_right hTFourthLower (by positivity)
      _ ≤ T ^ 4 * (N ^ 12 * R ^ 12 * T ^ 8) := mul_le_mul_of_nonneg_left hPowerProductLe (by positivity)
      _ = (N * R * T) ^ 12 := by ring
  have hL : 1 ≤ Real.log (β * G) := by
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hExpOneLeBetaG)]
    exact hExpOneLeBetaG
  have hxL : (N * R * T) ^ 12 ≤ (N * R * T * Real.log (β * G)) ^ 12 :=
    pow_le_pow_left₀ hx0.le (le_mul_of_one_le_right hx0.le hL) 12
  refine ⟨hrange, le_trans hScaledLogBound hEventually17, le_trans hScaledLogBound (le_trans hEventually17 hxL), ?_⟩
  have hKNonneg11 : 0 ≤ k := by linarith
  have hsq : √N * √k = √(k * N) := by rw [mul_comm, ← Real.sqrt_mul hKNonneg11]
  have hOneLeSqrtKN : 1 ≤ √(k * N) := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hSqrtNMulSelf : √N * √N = N := Real.mul_self_sqrt hNPos7.le
  have hOneLeSqrtN3 : 1 ≤ √N := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hN
  have hSqrtNLeN2 : √N ≤ N := by
    calc √N = √N * 1 := by ring
      _ ≤ √N * √N := by gcongr
      _ = N := hSqrtNMulSelf
  have h6 : √N * δ + 5 * N * δ ≤ 6 * N * δ := by
    have := mul_le_mul_of_nonneg_right hSqrtNLeN2 hDeltaNonneg.le
    linarith
  have hSixNDeltaEq : 6 * N * δ = 6 / T ^ 5 := by rw [hδ]; field_simp
  have hTFifthBound : 6 / T ^ 5 ≤ 4 / T := by
    rw [div_le_div_iff₀ (by positivity) hTPos17]
    have : (100 : ℝ) ^ 4 ≤ T ^ 4 := by gcongr
    nlinarith
  have hFourDivTLe : 4 / T ≤ 4 * supportedSet * (1 / T) * √(k * N) := by
    calc 4 / T = 4 * 1 * (1 / T) * 1 := by ring
      _ ≤ 4 * supportedSet * (1 / T) * √(k * N) := by gcongr
  have hEpsSqrtKNNonneg : 0 ≤ ε * √(k * N) := by positivity
  have hScaledEpsSqrtKNLe : (supportedSet + 1) * (ε * √(k * N)) ≤ 4 * supportedSet * (ε * √(k * N)) :=
    mul_le_mul_of_nonneg_right (by linarith) hEpsSqrtKNNonneg
  calc √N * ((supportedSet + 1) * (ε * √k) + δ) + 5 * N * δ
        = (supportedSet + 1) * (ε * (√N * √k)) + (√N * δ + 5 * N * δ) := by ring
    _ ≤ (supportedSet + 1) * (ε * √(k * N)) + 6 / T ^ 5 := by rw [hsq]; linarith
    _ ≤ 4 * supportedSet * (ε * √(k * N)) + 4 * supportedSet * (1 / T) * √(k * N) := by linarith
    _ = 4 * supportedSet * (ε + 1 / T) * √(k * N) := by ring

end ZeroEstimates.Field.Quantitative2
