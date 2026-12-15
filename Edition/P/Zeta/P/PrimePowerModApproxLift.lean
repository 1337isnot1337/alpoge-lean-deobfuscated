/- Reading edition
Constructs a digit-packing equivalence for ZMod (a * b) and lifts a nondegenerate modular
approximation from modulus Pᵐ to Pⁿ with controlled error while preserving projection to
modulus Pᵐ.
-/

module
public import P.ZeroEstimates.N.NondegenerateModularWitnesses
public import P.ZeroEstimates.P.PrimePowerReductionOfRandomDigits
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ModApproxLifting

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

def zmodDivModEquiv (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hN : N = a * b) : ZMod N ≃ ZMod a × ZMod b where
  toFun x := ((x.val : ZMod a), ((x.val / a : ℕ) : ZMod b))
  invFun y := ((y.1.val + a * y.2.val : ℕ) : ZMod N)
  left_inv x := by
    have hx : x.val < a * b := by rw [← hN]; exact ZMod.val_lt x
    have hq : x.val / a < b := Nat.div_lt_of_lt_mul hx
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hq]
    rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  right_inv y := by
    have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
    have h1 : y.1.val < a := ZMod.val_lt y.1
    have h2 : y.2.val < b := ZMod.val_lt y.2
    have hlt : y.1.val + a * y.2.val < N := by
      rw [hN]
      have : a * (y.2.val + 1) ≤ a * b := Nat.mul_le_mul_left a h2
      nlinarith
    simp only [ZMod.val_cast_of_lt hlt]
    ext
    · simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt h1, zero_add, ZMod.natCast_zmod_val]

theorem packedDigitsEquiv_fst (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hN : N = a * b) (x : ZMod N) :
    (zmodDivModEquiv a b N hN x).1 = (x.val : ZMod a) :=
  rfl

theorem exists_prime_pow_mod_approx_lift {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} (hX : Uniform2 X) (P : Nat.Primes) {m n : ℕ}
    (hmn : m ≤ n) {τ : ℝ} {E : SampleDomain → ZMod ((P : ℕ) ^ m)} (hE : IsApproximateReduction τ E (lift2 X)) :
    ∃ E' : SampleDomain → ZMod ((P : ℕ) ^ n), IsApproximateReduction (2 * τ + 3 * (((P : ℕ) ^ n : ℕ) : ℝ) / q) E' (lift2 X) ∧
      ∀ ω, reduce2 (P : ℕ) m (E' ω) = E ω := by
  classical
  have hN : (P : ℕ) ^ n = (P : ℕ) ^ m * (P : ℕ) ^ (n - m) := by rw [← pow_add, Nat.add_sub_cancel' hmn]
  let e := zmodDivModEquiv ((P : ℕ) ^ m) ((P : ℕ) ^ (n - m)) ((P : ℕ) ^ n) hN
  obtain ⟨H, hH⟩ := exists_nondegenerate_mod_approx2 (m := (P : ℕ) ^ n) hX
  let R : SampleDomain → ZMod ((P : ℕ) ^ m) := fun ω => (e (H ω)).1
  let U : SampleDomain → ZMod ((P : ℕ) ^ (n - m)) := fun ω => (e (H ω)).2
  have hPairRUNondegenerate : Uniform2 (pair2 R U) := Locality.nondegenerate_comp_equiv hH.1 e
  obtain ⟨hR, hU, hIndepRU⟩ := nondegenerate_pair_iff.1 hPairRUNondegenerate
  have hREq2 : ∀ ω, R ω = reduce2 (P : ℕ) m (H ω) := fun ω => packedDigitsEquiv_fst _ _ _ hN (H ω)
  have hLiftApprox2 : IsApproximateReduction ((((P : ℕ) ^ n : ℕ) : ℝ) / q) R (lift2 X) := by
    refine ⟨hR, le_trans (FiniteProbability.prob_mono (B := fun ω => H ω ≠ project2 ((P : ℕ) ^ n) (lift2 X) ω)
      fun ω h hc => h ?_) hH.2⟩
    rw [hREq2, hc]
    exact reduce_intCast hmn (lift2 X ω)
  have hEAux := IsApproximateReduction.disagreement_le_add2 hE hLiftApprox2
  have hPairSets : ∀ A : Set (ZMod ((P : ℕ) ^ m) × ZMod ((P : ℕ) ^ (n - m))),
      prob (fun ω => (E ω, U ω) ∈ A) ≤
        (𝔼 c : ZMod ((P : ℕ) ^ (n - m)), prob fun ω => (E ω, c) ∈ A) + prob (fun ω => E ω ≠ R ω) := by
    intro A
    have h1 : prob (fun ω => (E ω, U ω) ∈ A) ≤ prob (fun ω => (R ω, U ω) ∈ A) + prob (fun ω => E ω ≠ R ω) :=
      FiniteProbability.event_measure_le_add_of_imp_or fun ω hB hC => by
        rw [not_not] at hC
        rw [hC]
        exact hB
    have h2 : prob (fun ω => (R ω, U ω) ∈ A) = 𝔼 c : ZMod ((P : ℕ) ^ (n - m)), prob fun ω => (R ω, c) ∈ A :=
      FiniteProbability.prob_eq_average_of_indep_uniform hU hIndepRU.symm (fun r u => (r, u) ∈ A)
    have h3 : ∀ c : ZMod ((P : ℕ) ^ (n - m)), prob (fun ω => (R ω, c) ∈ A) = prob (fun ω => (E ω, c) ∈ A) :=
      fun c => (FiniteProbability.prob_eq_average_indicator hR (fun r => (r, c) ∈ A)).trans
        (FiniteProbability.prob_eq_average_indicator hE.1 (fun r => (r, c) ∈ A)).symm
    rw [h2] at h1
    simp only [h3] at h1
    exact h1
  obtain ⟨D, hD, hDE, hDMismatchBound⟩ := FiniteProbability.exists_fresh_conditional_samples (Γ := ZMod ((P : ℕ) ^ (n - m))) hE.1.1 hU.1 hPairSets
  refine ⟨fun ω => e.symm (E ω, D ω), ⟨?_, ?_⟩, fun ω => ?_⟩
  · exact Locality.nondegenerate_comp_equiv (nondegenerate_pair_iff.2 ⟨hE.1, hD, hDE.symm⟩) e.symm
  · have hReconstructionErrorLe : prob (fun ω => e.symm (E ω, D ω) ≠ project2 ((P : ℕ) ^ n) (lift2 X) ω) ≤
        prob (fun ω => E ω ≠ R ω ∨ D ω ≠ U ω) + prob (fun ω => H ω ≠ project2 ((P : ℕ) ^ n) (lift2 X) ω) :=
      FiniteProbability.event_measure_le_add_of_imp_or fun ω hB hC hMismatch => by
        push_neg at hB hC
        apply hMismatch
        rw [hB.1, hB.2, ← hC]
        exact e.symm_apply_apply (H ω)
    have hMismatchUnionLe : prob (fun ω => E ω ≠ R ω ∨ D ω ≠ U ω) ≤ prob (fun ω => E ω ≠ R ω) + prob (fun ω => D ω ≠ U ω) :=
      FiniteProbability.event_measure_le_add_of_imp_or fun ω hB hC h => h.elim hB hC
    refine le_trans hReconstructionErrorLe ?_
    rw [mul_div_assoc]
    linarith [hH.2]
  · have h := congrArg Prod.fst (e.apply_symm_apply (E ω, D ω))
    rw [packedDigitsEquiv_fst] at h
    exact h

end ZetaTheory.ModApproxLifting
