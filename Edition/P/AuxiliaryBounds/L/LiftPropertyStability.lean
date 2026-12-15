/- Reading edition
Proves stability of the lift property under padding by zero weights, weight perturbation
with error growth r, raising the depth, and lowering the depth at cost 1/S under a shift
chain condition.
-/

module
public import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
public import P.AuxiliaryBounds.D.DecreasingProfilesAndModularReduction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem Setup2.HasWeightedApprox.sum_elim_zero_weights {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasUniformProfileBounds ω S n a) {V : σ → SampleDomain → ℤ} {B e : ℝ} (h : w.HasWeightedApprox ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (V' : σ' → SampleDomain → ℤ) :
    w.HasWeightedApprox ω S n (fun P => Sum.elim (a P) 0) (Sum.elim V V') B e := by
  unfold Setup2.HasWeightedApprox Setup2.HasWeightedApproxAtRadius at h ⊢
  obtain ⟨y, f, hy, hErrorNonneg19, hSumNonneg29, hf⟩ := h
  refine ⟨y, f, hy, hErrorNonneg19, hSumNonneg29, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
  have hsa : ∀ x, IsDecreasingProfile n (Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) x) := by
    rintro (α | β)
    · exact (hst.1 P hP).1 α
    · exact isDecreasingProfile_zero n
  have h0 : w.coneSum2 P n (fun β => Sum.elim (a P) (0 : σ' → ℕ → ℝ → ℝ≥0) (Sum.inr β)) (fun β => E (Sum.inr β)) = 0 :=
    Setup2.conePoint_zero_profile w P h7 (nondegenerate_comp_injective Sum.inr_injective hE.1)
  rw [Setup2.cone_sum_sum_type_split w P h7 hsa hE.1, h0, box_zero]
  exact hf P hP (fun α => E (Sum.inl α)) ⟨nondegenerate_comp_injective Sum.inl_injective hE.1, fun α => hE.2 (Sum.inl α)⟩

theorem Setup2.HasWeightedApprox.weights_perturb {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (ha : HasUniformProfileBounds ω S n a) (hb : HasUniformProfileBounds ω S n b) {r : ℝ} (hr : 0 ≤ r)
    (hab : ∀ P ∈ ω.S, ∑ α, Cone.logDistanceSq2 (P : ℕ) n (a P α) (b P α) ≤ r ^ 2) {V : σ → SampleDomain → ℤ} {B e : ℝ}
    (h : w.HasWeightedApprox ω S n a V B e) : w.HasWeightedApprox ω S n b V B (e + r) := by
  unfold Setup2.HasWeightedApprox Setup2.HasWeightedApproxAtRadius at h ⊢
  obtain ⟨y, f, hy, hErrorNonneg19, hSumNonneg29, hf⟩ := h
  refine ⟨y, fun P => f P + r, hy, fun P => add_nonneg (hErrorNonneg19 P) hr, ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.weightSum3, one_mul]
    linarith
  · have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
    have hd := Setup2.dist_sq_cone_sum_eq_block_sum w P h7 (ha.1 P hP).1 (hb.1 P hP).1 hE.1
    have hdr : dist (w.coneSum2 P n (a P) E) (w.coneSum2 P n (b P) E) ≤ r := by
      have h2 := hab P hP
      rw [← hd] at h2
      nlinarith [dist_nonneg (x := w.coneSum2 P n (a P) E) (y := w.coneSum2 P n (b P) E)]
    calc dist (w.A.restrictValue P y) (w.coneSum2 P n (b P) E)
        ≤ dist (w.A.restrictValue P y) (w.coneSum2 P n (a P) E) + dist (w.coneSum2 P n (a P) E) (w.coneSum2 P n (b P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + r := add_le_add (hf P hP E hE) hdr

theorem Setup2.HasWeightedApprox.raise_order_of_vanishing {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : HasUniformProfileBounds ω S j a) {V : σ → SampleDomain → ℤ} {B e : ℝ}
    (h : w.HasWeightedApprox ω S j a V B e) : w.HasWeightedApprox ω S n a V B e := by
  unfold Setup2.HasWeightedApprox Setup2.HasWeightedApproxAtRadius at h ⊢
  obtain ⟨y, f, hy, hErrorNonneg19, hSumNonneg29, hf⟩ := h
  refine ⟨y, f, hy, hErrorNonneg19, hSumNonneg29, fun P hP E hE => ?_⟩
  rw [Setup2.cone_eq_cone_reduce w P hjn (hst.1 P hP).1 hE.1]
  exact hf P hP _ (hE.reduce2 hjn)

theorem Setup2.HasWeightedApprox.model_integral_pos {w : Setup2} {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {j n : ℕ} (hjn : j ≤ n)
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → ℤ} (ht : ShiftChainCondition ω S n a V) (hst : HasUniformProfileBounds ω S j a) {B e : ℝ}
    (h : w.HasWeightedApprox ω S n a V B e) : w.HasWeightedApprox ω S j a V B (e + 1 / S) := by
  unfold Setup2.HasWeightedApprox Setup2.HasWeightedApproxAtRadius at h ⊢
  obtain ⟨y, f, hy, hErrorNonneg19, hSumNonneg29, hf⟩ := h
  have hS : (100 : ℝ) ≤ S := hreg.1
  have hS0 : 0 < S := by linarith
  have hInvSLeOne : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hInvSNonneg : 0 ≤ S⁻¹ := inv_nonneg.mpr hS0.le
  have hInvSLeInvHundred : S⁻¹ ≤ 100⁻¹ := inv_anti₀ (by norm_num) hS
  refine ⟨y, fun P => f P + 1 / S, hy, fun P => add_nonneg (hErrorNonneg19 P) (by positivity), ?_, fun P hP E hE => ?_⟩
  · simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.weightSum3, one_mul]
    linarith
  · obtain ⟨-, hcard, htP⟩ := ht
    obtain ⟨-, -, hPBound, H, hH⟩ := htP P hP
    have hHReal := hH.reduce2 (j := j) hjn
    have hStP := hst.1 P hP
    have h1 : dist (w.A.restrictValue P y) (w.coneSum2 P j (a P) (fun α o => reduce2 (P : ℕ) j (H α o))) ≤ f P := by
      rw [← Setup2.cone_eq_cone_reduce w P hjn hStP.1 hH.1]
      exact hf P hP H hH
    have hTauNonneg : 0 ≤ tau2 S := by unfold tau2; positivity
    have hτ1 : tau2 S ≤ S⁻¹ := by unfold tau2; exact pow_le_of_le_one hInvSNonneg hInvSLeOne (by norm_num)
    have hLogNonneg : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
    have hJLogPLeS : (j : ℝ) * Real.log P ≤ S :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hjn) hLogNonneg) hPBound
    have hMismatchLeTwoTau : ∀ α, prob (fun o => reduce2 (P : ℕ) j (H α o) ≠ E α o) ≤ tau2 S + tau2 S := fun α =>
      IsApproximateReduction.disagreement_le_add2 ⟨nondegenerate_component2 hHReal.1 α, hHReal.2 α⟩ ⟨nondegenerate_component2 hE.1 α, hE.2 α⟩
    have h2 := Setup2.dist_conePoint_le_of_prob_ne w P hStP.1 hStP.2 hHReal.1 hE.1 (by linarith) (by linarith) hMismatchLeTwoTau
    have hSqrtNonneg : 0 ≤ hKBound6 (tau2 S + tau2 S) (j * Real.log P) := Real.sqrt_nonneg _
    have h3 := scaled_entropy_error_le_inv_pow hS (by linarith) (by linarith : tau2 S + tau2 S ≤ 5 * tau2 S)
      (mul_nonneg (Nat.cast_nonneg _) hLogNonneg) hJLogPLeS
    have h4 : 4 * S * (Fintype.card σ : ℝ) * hKBound6 (tau2 S + tau2 S) (j * Real.log P) ≤
        4 * S * S * hKBound6 (tau2 S + tau2 S) (j * Real.log P) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by positivity)) hSqrtNonneg
    have h5 : S⁻¹ ^ 4 ≤ 1 / S := by
      rw [one_div]; exact pow_le_of_le_one hInvSNonneg hInvSLeOne (by norm_num)
    calc dist (w.A.restrictValue P y) (w.coneSum2 P j (a P) E)
        ≤ dist (w.A.restrictValue P y) (w.coneSum2 P j (a P) (fun α o => reduce2 (P : ℕ) j (H α o))) +
          dist (w.coneSum2 P j (a P) (fun α o => reduce2 (P : ℕ) j (H α o))) (w.coneSum2 P j (a P) E) :=
          dist_triangle _ _ _
      _ ≤ f P + 1 / S := by linarith

end ZeroEstimates
