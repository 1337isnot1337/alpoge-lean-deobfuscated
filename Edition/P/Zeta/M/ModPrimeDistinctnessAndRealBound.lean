/- Reading edition
Shows that for most primes in a prime weighting a derived integer family remains injective
and avoids a target residue modulo the prime, and proves an algebraic bound relating real
scale parameters. Name warnings: `hSqrtNonneg3` states that the width is nonnegative,
with no square root, and `hRegroup2` names two different regrouping identities.
-/

module

public import P.Zeta.S.SupportFiberLimitTransfer
public import P.ZeroEstimates.W.WeightedPrimeReductionInjectivity

@[expose] public section

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.PrimeReductionBounds

open ZeroEstimates ZetaTheory.IsAdmissibleZeta

theorem for_most_primes_injective_and_ne_mod (ω : PrimeWeights2) {k : ℕ} (ν : Fin k → ℤ) (hNuInj : Function.Injective ν) {H : ℝ} (hOneLeH : 1 ≤ H)
    (hNuAbsLe : ∀ u, (|ν u| : ℝ) ≤ H) (s : ℤ) (hSAbsLe : (|s| : ℝ) ≤ H) (hSNotNu : ∀ u, s ≠ ν u) (v : ℤ)
    (hWitness : v = 0 ∨ v = 1) (hNuNeV : ∀ u, ν u ≠ v) (hSNeV : s ≠ v) :
    ω.ForMostGoodPrimes (((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / ω.Λ) fun P =>
      Function.Injective (fun u => ((SupportFiberLimitTransfer.threeBranchMatrices ν v u : ℤ) : ZMod (P : ℕ))) ∧
      ∀ u, ((SupportFiberLimitTransfer.threeBranchMatrices ν v u : ℤ) : ZMod (P : ℕ)) ≠ ((s : ℤ) : ZMod (P : ℕ)) := by
  classical
  have hLogTwoHNonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := ω.lambda_pos2
  have hInjective3 : Function.Injective (SupportFiberLimitTransfer.threeBranchMatrices ν v) := by
    intro a b hab
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b =>
        simp only [SupportFiberLimitTransfer.appendNode_last, SupportFiberLimitTransfer.appendNode_castSucc] at hab
        exact absurd hab.symm (hNuNeV b)
    | cast a =>
      induction b using Fin.lastCases with
      | last =>
        simp only [SupportFiberLimitTransfer.appendNode_last, SupportFiberLimitTransfer.appendNode_castSucc] at hab
        exact absurd hab (hNuNeV a)
      | cast b =>
        simp only [SupportFiberLimitTransfer.appendNode_castSucc] at hab
        rw [hNuInj hab]
  have hs : ∀ u : Fin (k + 1), s ≠ SupportFiberLimitTransfer.threeBranchMatrices ν v u := by
    intro u
    induction u using Fin.lastCases with
    | last => rw [SupportFiberLimitTransfer.appendNode_last]; exact hSNeV
    | cast u => rw [SupportFiberLimitTransfer.appendNode_castSucc]; exact hSNotNu u
  have hsN : s ∉ Finset.univ.image (SupportFiberLimitTransfer.threeBranchMatrices ν v) := by
    rw [Finset.mem_image]; rintro ⟨u, -, hu⟩; exact hs u hu.symm
  have hImageAbsBound : ∀ x ∈ Finset.univ.image (SupportFiberLimitTransfer.threeBranchMatrices ν v), |(x : ℝ)| ≤ H := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, -, rfl⟩ := hx
    induction u using Fin.lastCases with
    | last =>
      rw [SupportFiberLimitTransfer.appendNode_last]
      rcases hWitness with h | h <;> rw [h] <;> norm_num <;> linarith
    | cast u => rw [SupportFiberLimitTransfer.appendNode_castSucc]; exact hNuAbsLe u
  have hcard : (((Finset.univ.image (SupportFiberLimitTransfer.threeBranchMatrices ν v)).card : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 2) ^ 2 := by
    have h1 : (Finset.univ.image (SupportFiberLimitTransfer.threeBranchMatrices ν v)).card ≤ k + 1 :=
      Finset.card_image_le.trans (by simp)
    have h2 : ((Finset.univ.image (SupportFiberLimitTransfer.threeBranchMatrices ν v)).card : ℝ) ≤ k + 1 := by exact_mod_cast h1
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine PrimeWeights2.ForMostGoodPrimes.mono ω (most_primes_injOn_reduction ω hOneLeH hImageAbsBound hsN hSAbsLe)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hLogTwoHNonneg) hΛ.le)
    fun P _ hP => ⟨fun a b hab => hInjective3 ?_, fun u hu => hs u ?_⟩
  · exact hP (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b))) hab
  · exact (hP (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u))) hu.symm)

theorem weighted_sum_le_of_cube_bound {T σ' lo width S a P X : ℝ} (hT : 100 ≤ T) (hSigmaNonneg : 0 ≤ σ') (hLoNonneg : 0 ≤ lo) (hlo : lo ≤ σ' * T / 4)
    (hsn : width ≤ T) (hS : S ≤ 4 * T ^ 2) (ha : a ≤ 6 * T ^ 2) (hSigmaPowLeCube : σ' * T * T ^ 4 ≤ X ^ 3)
    (hSqrtNonneg3 : 0 ≤ width) (hCoeffLeC : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ P) :
    8 * width * (σ' * S + lo * a) ≤ P := by
  have hTPos : (0 : ℝ) < T := by linarith
  have hSigmaMulS := mul_le_mul_of_nonneg_left hS hSigmaNonneg
  have hLoMulA := mul_le_mul_of_nonneg_left ha hLoNonneg
  have hLoMulSixTSq := mul_le_mul_of_nonneg_right hlo (show (0 : ℝ) ≤ 6 * T ^ 2 by positivity)
  have hI : σ' * S + lo * a ≤ 2 * (σ' * T ^ 3) := by
    have h5 : 0 ≤ σ' * T ^ 2 := by positivity
    have hSigmaTCube : σ' * T ^ 3 = T * (σ' * T ^ 2) := by ring
    have hRegroup2 : σ' * T / 4 * (6 * T ^ 2) = 3 / 2 * (σ' * T ^ 3) := by ring
    have h6 := mul_le_mul_of_nonneg_right hT h5
    nlinarith only [hSigmaMulS, hLoMulA, hLoMulSixTSq, h5, hSigmaTCube, hRegroup2, h6]
  have hS0 : 0 ≤ 2 * (σ' * T ^ 3) := by positivity
  have c1 := mul_le_mul_of_nonneg_left hI (by positivity : (0 : ℝ) ≤ 8 * width)
  have c2 := mul_le_mul_of_nonneg_right (show 8 * width ≤ 8 * T by linarith) hS0
  refine c1.trans (c2.trans (hCoeffLeC _ (by positivity) ?_))
  have h5 : 0 ≤ σ' * T ^ 4 := by positivity
  have hSigmaTPowFactor : σ' * T * T ^ 4 = T * (σ' * T ^ 4) := by ring
  have hRegroup2 : 2 * (8 * T * (2 * (σ' * T ^ 3))) = 32 * (σ' * T ^ 4) := by ring
  have h6 := mul_le_mul_of_nonneg_right hT h5
  nlinarith only [hSigmaTPowFactor, hRegroup2, h5, h6, hSigmaPowLeCube]

end ZetaTheory.IsAdmissibleZeta.PrimeReductionBounds
