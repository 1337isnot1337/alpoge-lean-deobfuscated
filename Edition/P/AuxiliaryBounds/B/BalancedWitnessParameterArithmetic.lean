/- Reading edition
Proves numerical inequalities relating T, β and the count k. It then combines transfer
hypotheses with a balanced witness to bound summed Gram pairings from below and to bound
first moments of generic fibres by kβ/T¹⁰⁰.
-/

module
public import P.AuxiliaryBounds.I.IntegerShiftWitnessForHeightBounds
public import P.AuxiliaryBounds.Q.QuantitativeTransferHypotheses
import P.AuxiliaryBounds.S.SignedExpansionGramLowerBounds
import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
import P.AuxiliaryBounds.S.ShearPerturbationEntropyBounds
import P.Auxiliary.F.FiltrationDiscretizationEstimates
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.ParameterArithmetic4
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

theorem count_mul_error_le_ratio {T β : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ 60 + 1) (hβ : T ^ 62 ≤ β) :
    k * (10 * (β * (T ^ 190)⁻¹ + 3) * T) ≤ β ^ 2 * T ^ 30 / (β * T ^ 2) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have hBetaPos5 : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have e : β ^ 2 * T ^ 30 / (β * T ^ 2) = β * T ^ 28 := by
    field_simp
  rw [e]
  set e₁ := β * (T ^ 190)⁻¹ with he₁
  have he0 : 0 ≤ e₁ := by positivity
  have hEOneMulTPowLeBeta : e₁ * T ^ 61 ≤ β := by
    have h1 : e₁ * T ^ 190 = β := by rw [he₁]; field_simp
    calc e₁ * T ^ 61 ≤ e₁ * T ^ 190 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 (by norm_num)) he0
      _ = β := h1
  have hOneLeTSixtieth : (1 : ℝ) ≤ T ^ 60 := one_le_pow₀ hOneLeT5
  have hKLeTwiceTSixtieth : (k : ℝ) ≤ 2 * T ^ 60 := by linarith
  have hTPowLeBeta7 : 60 * T ^ 61 ≤ β := by
    have : T ^ 62 = T * T ^ 61 := by ring
    have hTPowSixtyOneNonneg : 0 ≤ T ^ 61 := by positivity
    nlinarith
  have hHundredLeTPowTwentyEight : (100 : ℝ) ≤ T ^ 28 := by
    calc (100 : ℝ) ≤ T := hT
      _ = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 28 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hA : 0 ≤ 10 * (e₁ + 3) * T := by positivity
  calc (k : ℝ) * (10 * (e₁ + 3) * T) ≤ (2 * T ^ 60) * (10 * (e₁ + 3) * T) :=
        mul_le_mul_of_nonneg_right hKLeTwiceTSixtieth hA
    _ = 20 * (e₁ * T ^ 61) + 60 * T ^ 61 := by ring
    _ ≤ 20 * β + β := by linarith
    _ ≤ β * T ^ 28 := by nlinarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

theorem balancedWitness_param_bounds {c' : ℕ} (hc : 2000 * (c' + 100) ≤ c) (hParams13 : w.HasBalancedWitness c sc g) :
    sc.T ^ 62 ≤ g.β ∧ (100 : ℝ) ≤ sc.lo := by
  have hT := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPowLeBeta : sc.T ^ c ≤ g.β := hParams13.1.2.2.2.1
  have hlo : (g.β * sc.T) ^ c ≤ sc.lo := hParams13.1.2.2.2.2.1
  have hSixtyTwoLeC : 62 ≤ c := by omega
  have hTPowLeBeta7 : sc.T ^ 62 ≤ g.β := (pow_le_pow_right₀ hOneLeT5 hSixtyTwoLeC).trans hTPowLeBeta
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT5).trans hTPowLeBeta7
  have hHundredLeBetaT : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  refine ⟨hTPowLeBeta7, ?_⟩
  calc (100 : ℝ) ≤ g.β * sc.T := hHundredLeBetaT
    _ ≤ (g.β * sc.T) ^ c := le_self_pow₀ (by linarith) (by omega)
    _ ≤ sc.lo := hlo

open Classical in
theorem gram_sum_lower_bound_of_transfer {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hParams13 : w.HasBalancedWitness c sc g)
    (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : LocalModels.Data2 w.W.M k} {R B : ℝ}
    (hI : TransferHypotheses w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B frame4.j frame4.τ frame4.b k frame4.V cN D) :
    ∀ hSignedDigits : SignedDigitExpansion, norm2 (hSignedDigits.top w.W) ^ 2 ≤ 3 * sc.T →
      -(k * profileMassSum sc.n frame4.b) - g.β ^ 2 * sc.T ^ 30 / (g.β * sc.T ^ 2) ≤ ∑ v, pairing2 (D.z v) (hSignedDigits.neg2 w.W) := by
  intro hSignedDigits hIndexCond
  have h1 := transfer_gram_lower_bound hI hSignedDigits hIndexCond
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ (Finset.univ : Finset (Fin k))) => h1 v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hT := sc.hundred_le_T
  have hk' : (k : ℝ) ≤ sc.T ^ 60 + 1 := by
    rw [hk]; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hKTEstimate := count_mul_error_le_ratio hT hk' (balancedWitness_param_bounds hc hParams13).1
  nlinarith

open Classical in
theorem firstMoment_genericFiber_le {c' : ℕ} (hc' : 1 ≤ c') (hc : 2000 * (c' + 100) ≤ c) (hParams13 : w.HasBalancedWitness c sc g)
    (frame4 : ProfilePerturbationData w sc g c σ₀ σ₁ Nodes Grid N AlgNumbers) {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) {cN : Fin k → ℤ}
    {D : LocalModels.Data2 w.W.M k} {R B : ℝ}
    (hI : TransferHypotheses w sc.ω sc.n sc.T (g.β * sc.T ^ 2) sc.lo (sc.τ / 4) (sc.T ^ 900)⁻¹ (sc.T ^ 190)⁻¹
      (g.β * (sc.T ^ 190)⁻¹) R B frame4.j frame4.τ frame4.b k frame4.V cN D) :
    ∀ q : L × L, q ≠ 0 → |(D.supportFiltration.eval2 q).mean2| ≤ k * g.β / sc.T ^ 100 := by
  intro q hq
  have : Infinite L := CharZero.infinite L
  rw [LocalModels.Data2.supportFiltration_degree_eq_sum D hq]
  have hT := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hBetaPos5 : 0 ≤ g.β := g.beta_pos.le
  have hAbsZLeBetaMulInvTPow : ∀ v, |(D.z v).mean2| ≤ g.β * (sc.T ^ 190)⁻¹ := by
    intro v
    have hε : (sc.T ^ 190)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by norm_num))
    obtain ⟨P, hP, hQ⟩ := PrimeWeights2.ForMostGoodPrimes.exists _ (hI.hCover18 v) hε
    obtain ⟨E, hE⟩ := hI.hExistsApproximation P hP
    have hd := hQ E hE
    have hPMem : P ∈ w.SubFamily := hI.hω hP
    have hm := (w.reduceAt_firstMoment_and_norm hPMem (D.z v)).1
    have h7 : 7 ≤ (P : ℕ) := by
      have h1 := hI.hPrimeCondition3 P hP
      have h2 := (balancedWitness_param_bounds hc hParams13).2
      have h3 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
      exact_mod_cast h3
    have : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
    have hENondeg : Uniform2 fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by convert hE.1
    have hU := nondegenerate_shear5 (i := ((none : Option (σ₀ ⊕ σ₁)), frame4.τ)) (j := (some (.inr frame4.j), frame4.τ))
      (by simp) hENondeg ((cN v : ℤ) : ZMod ((P : ℕ) ^ sc.n))
    have hPEstimate := Setup2.cone_sum_first_moment_zero w.toBase5 P h7 (fun α => hI.hb α) hU
    have hab := (Filtration2.abs_degree_sub_le_dist (L := (w.A.res P).M.Sub Unit) (by exact (w.A.res P).mass) _ _).trans hd
    rw [hm] at hab
    refine le_of_eq_of_le ?_ hab
    have h0 : ∀ x : ℝ, x = 0 → |(D.z v).mean2| = |(D.z v).mean2 - x| := by
      intro x hx
      rw [hx, sub_zero]
    exact h0 _ hPEstimate
  have hinv : g.β * (sc.T ^ 190)⁻¹ ≤ g.β / sc.T ^ 100 := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (by norm_num))) hBetaPos5
  calc |∑ v, (D.z v).mean2| ≤ ∑ v, |(D.z v).mean2| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Fin k, g.β * (sc.T ^ 190)⁻¹ := Finset.sum_le_sum fun v _ => hAbsZLeBetaMulInvTPow v
    _ = k * (g.β * (sc.T ^ 190)⁻¹) := by simp
    _ ≤ k * (g.β / sc.T ^ 100) := by gcongr
    _ = k * g.β / sc.T ^ 100 := by ring

end ZeroEstimates.Field.Quantitative2.ParameterArithmetic4
