/- Reading edition
Bounds the contribution of small primes to a quartic kernel sum, relates weighted
Frobenius pairs to prime shares, and establishes auxiliary scale inequalities.
-/

module
public import P.AuxiliaryBounds.F.FrobeniusPairCounting
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.ZeroEstimates.F.FrobeniusSharesAndSplittingCounts
public import P.ZeroEstimates.R.ResidueHomomorphismsAndFrobenius
public import P.AuxiliaryBounds.P.PrimeSumKernelIntegralBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.FrobeniusPrimeSumBounds
open ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem quartic_prime_sum_le_tail_add_error {c m vr Z : ℝ} {sh : ℕ → ℝ} (hc : 0 < c) (hm : 1 ≤ m) (hVrPos : 0 < vr)
    (hShiftLift2 : ∀ p, 0 ≤ sh p ∧ sh p ≤ 1) :
    ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime, sh p * Real.log p *
        (quarticKernelIntegral (m ^ 2 / p) / m ^ 2 - quarticKernelIntegral (vr * m ^ 2 / p) / (vr * m ^ 2)) ≤
      ∑ P ∈ (Finset.Icc ⌈8 * c * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime, sh (P : ℕ) * Real.log ((P : ℕ) : ℝ) *
        (quarticKernelIntegral (m ^ 2 / ((P : ℕ) : ℝ)) / m ^ 2 -
          quarticKernelIntegral (vr * m ^ 2 / ((P : ℕ) : ℝ)) / (vr * m ^ 2)) +
        16 * c * (4 + 2 * Real.log m) / m := by
  set κ := quarticKernelIntegral with hKappa4
  set N := ⌈8 * c * m⌉₊ with hN
  have hMSqPos : 0 < m ^ 2 := by positivity
  rw [Finset.sum_subtype_eq_sum_filter (f := fun p : ℕ => sh p * Real.log (p : ℝ) *
    (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)))]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime) (fun p => N ≤ p)]
  have e1 : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => N ≤ p) =
      (Finset.Icc N ⌊Z⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
    tauto
  rw [e1]
  have hKappaEstimate := ZeroEstimates.sum_prime_log_mul_kappa_div_sq_le (κ := κ)
    (fun y hy => ⟨quartic_kernel_integral_nonneg hy.le, quartic_integral_le_four_add_log_pos hy⟩) hc hm
  have hsub : ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p) ⊆
      (Finset.Ioo 0 N).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Iic, not_le] at hp ⊢
    exact ⟨⟨hp.1.2.pos, hp.2⟩, hp.1.2⟩
  have h2 : ∑ p ∈ ((Finset.Iic ⌊Z⌋₊).filter Nat.Prime).filter (fun p => ¬ N ≤ p),
      sh p * Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2 - κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2)) ≤
      ∑ p ∈ (Finset.Ioo 0 N).filter Nat.Prime, Real.log (p : ℝ) * (κ (m ^ 2 / (p : ℝ)) / m ^ 2) := by
    refine le_trans (Finset.sum_le_sum fun p _ => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
    · have hKappaDivMSqNonneg : 0 ≤ κ (m ^ 2 / (p : ℝ)) / m ^ 2 :=
        div_nonneg (quartic_kernel_integral_nonneg (by positivity)) hMSqPos.le
      have hScaledKappaDivNonneg : 0 ≤ κ (vr * m ^ 2 / (p : ℝ)) / (vr * m ^ 2) :=
        div_nonneg (quartic_kernel_integral_nonneg (by positivity)) (by positivity)
      have hl := Real.log_natCast_nonneg p
      have hs := hShiftLift2 p
      nlinarith [mul_nonneg (mul_nonneg hs.1 hl) hScaledKappaDivNonneg, mul_nonneg (sub_nonneg.2 hs.2) (mul_nonneg hl hKappaDivMSqNonneg)]
    · intro p _ _
      exact mul_nonneg (Real.log_natCast_nonneg p)
        (div_nonneg (quartic_kernel_integral_nonneg (by positivity)) hMSqPos.le)
  linarith

theorem frobenius_share_mem_unit_interval (σ : L ≃ₐ[ℚ] L) (p : ℕ) : 0 ≤ frobeniusShare L σ p ∧ frobeniusShare L σ p ≤ 1 := by
  obtain ⟨hhNonneg, hSumLeOne, -⟩ := frobeniusShare_isShare L
  exact ⟨hhNonneg σ p, (Finset.single_le_sum (fun c _ => hhNonneg c p) (Finset.mem_univ σ)).trans (hSumLeOne p)⟩

theorem exists_residue_pair_of_split_prime {q : Nat.Primes} (hq : (q : ℕ) ∈ splitPrimes L) : ∃ p : Place2 L, p.1.P = q := by
  have hQProperty : Good L q := by
    obtain ⟨-, h1⟩ := hq
    unfold frobeniusShare at h1
    split_ifs at h1 with h
    · exact h.2
    · exact absurd h1 (by norm_num)
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  have hc := card_hom_algClosure_eq_finrank (L := L) (q : ℕ) hQProperty
  have hpos : 0 < Nat.card (𝓞 L →+* AlgebraicClosure (ZMod (q : ℕ))) := by
    rw [hc]; exact Module.finrank_pos
  obtain ⟨ι⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨⟨⟨q, ι⟩, hQProperty⟩, rfl⟩

theorem sum_frobenius_pairs_eq_share_sum (w : Setup2 L) (σ : L ≃ₐ[ℚ] L) (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) :
    ∑ p ∈ frobeniusPairs σ S, w.logPrimeWeight p * f p.1.P = ∑ P ∈ S, frobeniusShare L σ (P : ℕ) * Real.log (P : ℕ) * f P := by
  rw [← sum_frobeniusPairs_log σ S f]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hd : (Fintype.card w.D : ℝ) = Module.finrank ℚ L := by
    exact_mod_cast (Module.finrank_eq_card_basis w.b).symm
  simp only [Ext.logPrimeWeight, hd]

theorem sixteen_mul_top_le_mul_hi {c m M a r hi top Q : ℝ} (hc1 : 1 ≤ c) (hm0 : 0 < m) (hmM : m * M = a) (ha0 : 0 < a)
    (hr : r ≤ 2) (hhi : M / c ≤ hi) (htop : r * a = top) (hQ : 32 * c * m ≤ Q) : 16 * top ≤ Q * hi := by
  have hc0 : (0 : ℝ) < c := by linarith
  have hMNonneg : 0 ≤ M := by
    by_contra h
    push_neg at h
    nlinarith
  have e1 : 32 * c * m * (M / c) = 32 * a := by rw [← hmM]; field_simp
  have e2 : 32 * c * m * (M / c) ≤ Q * hi :=
    mul_le_mul hQ hhi (div_nonneg hMNonneg hc0.le) (le_trans (mul_nonneg (by linarith) hm0.le) hQ)
  have hExpEqPow2 : r * a ≤ 2 * a := mul_le_mul_of_nonneg_right hr ha0.le
  rw [← htop]; linarith

theorem scale_ratio_le_one_of_le_base {integerShift j₀ m : ℝ} {c : ℕ} (hc : 1 ≤ c) (hm : 2 ≤ m) (hj : 0 < j₀) (hκ : integerShift ≤ m) :
    integerShift * j₀ / (j₀ * m ^ c) ≤ 1 := by
  rw [div_le_one (by positivity)]
  have e1 : m ≤ m ^ c := le_self_pow₀ (by linarith) (by omega)
  have hExpEqPow2 := mul_le_mul_of_nonneg_right (hκ.trans e1) hj.le
  linarith

end ZeroEstimates.Field.Quantitative2.FrobeniusPrimeSumBounds
