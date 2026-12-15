/- Reading edition
Collects facts on splitting and merging nondegenerate residue families, projecting multi
cones onto fixed subspaces with error bounds, and numeric growth scale inequalities used
in weighted prime averages.
-/

module
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
public import P.AuxiliaryBounds.L.LayeredConeProfilesAndPairings
import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations
import P.AuxiliaryBounds.C.ConeStabilityUnderPerturbation
import P.AuxiliaryBounds.S.ShiftIncrementCommutation
import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.Auxiliary.C.ConeMetricInnerProductLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem Setup2.cone_eq_core_cone (w : Setup2) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) :
    w.coneSum2 P n a E = (w.core P).shiftIncrement (Cone.coneSum2 (w.sys P h7) n a fun o α => E α o) := by
  unfold Setup2.coneSum2 Cone.coneSum2
  rw [shift_increment_finset_box_sum]
  simp only [Setup2.cone2, dif_pos h7]

theorem nondeg_sum_elim_split {m : ℕ} [NeZero m] {E : σ → SampleDomain → ZMod m} {E' : σ' → SampleDomain → ZMod m}
    (h : Uniform2 fun o α => Sum.elim E E' α o) :
    Uniform2 (fun o α => E α o) ∧ Uniform2 (fun o α => E' α o) ∧ Indep (fun o α => E α o) (fun o α => E' α o) :=
  nondegenerate_pair_iff.1 (Locality.nondegenerate_comp_equiv h (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)))

section Core
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (hScheme : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ}

theorem proj_cone_sum_elim_eq {A : σ → ℕ → ℝ → ℝ≥0} {A' : σ' → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsDecreasingProfile n (A α))
    (hA' : ∀ α, IsDecreasingProfile n (A' α)) {E : σ → SampleDomain → ZMod (p ^ n)} {E' : σ' → SampleDomain → ZMod (p ^ n)}
    (hU : Uniform2 fun o α => Sum.elim E E' α o) {Γ : Type} {V : SampleDomain → Γ}
    (hi : Indep (fun o α => E' α o) (pair2 V fun o α => E α o)) :
    stabilizerProj V (Cone.coneSum2 hScheme n (Sum.elim A A') fun o α => Sum.elim E E' α o) =
      stabilizerProj V (Cone.coneSum2 hScheme n A fun o α => E α o) := by
  obtain ⟨hE, hUSpec, -⟩ := nondeg_sum_elim_split hU
  have hAllElim : ∀ α, IsDecreasingProfile n (Sum.elim A A' α) := by
    rintro (α | α)
    · exact hA α
    · exact hA' α
  rw [Cone.cone_sum_sum_type_split hScheme hAllElim hU, MetricCone.box_comm]
  exact proj_box_eq_of_indep hi (fun ω ω' h => congrArg Prod.fst h) ((Cone.cone_sum_equivariant_polar hScheme hA').outputNode _ hUSpec)
    (Cone.cone_sum_fixed_by_stabilizer hScheme hA' hUSpec) ((Cone.cone_sum_fixed_by_stabilizer hScheme hA hE).mono fun ω ω' h => congrArg Prod.snd h)

theorem dist_cone_proj_le {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsDecreasingProfile n (A α)) {ϱ : ℝ≥0}
    (hGammaLe10 : ∀ α i μ, A α i μ ≤ ϱ) {E : σ → SampleDomain → ZMod (p ^ n)} {V : σ → SampleDomain → ℤ} (hV : ∀ α, Loc (V α)) {τ' : ℝ}
    (hTauBound7 : 0 ≤ τ') (hτ₁ : τ' ≤ 1 / 4) (hE : Bounds5 τ' E V) :
    dist (Cone.coneSum2 hScheme n A fun o α => E α o) (stabilizerProj (fun o α => V α o) (Cone.coneSum2 hScheme n A fun o α => E α o)) ≤
      4 * ϱ * Fintype.card σ * hKBound6 (2 * τ') (n * Real.log p) :=
  cone_dist_conditional_le hScheme hA hGammaLe10 hE.1 (Loc.stack hV) (f := fun α z => (z α : ZMod (p ^ n))) hTauBound7 hτ₁ fun α => hE.2 α

end Core

theorem small_errors_le_inv_sq {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) {k : ℝ} (hk : k ≤ S⁻¹ ^ 4) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) + k ≤ S⁻¹ ^ 2 := by
  have hS0 : 0 < S := by linarith
  have hQLower12 : 4 * S ^ 5 ≤ Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by
    rw [show 4 * S ^ 5 = Real.sqrt ((4 * S ^ 5) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have h1 : S ^ 20 * (S⁻¹ ^ 9 / 2) ≤ (N : ℝ) * (S⁻¹ ^ 9 / 2) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    have h2 : S ^ 20 * (S⁻¹ ^ 9 / 2) = S ^ 10 * S / 2 := by
      field_simp
    have h3 : (4 * S ^ 5) ^ 2 ≤ S ^ 10 * S / 2 := by
      have hSTenPos : 0 < S ^ 10 := by positivity
      nlinarith
    linarith
  have hsq : 0 < Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := lt_of_lt_of_le (by positivity) hQLower12
  have h3 : 2 * S ^ 3 / Real.sqrt (N * (S⁻¹ ^ 9 / 2)) ≤ S⁻¹ ^ 2 / 2 := by
    rw [div_le_iff₀ hsq]
    calc 2 * S ^ 3 = S⁻¹ ^ 2 / 2 * (4 * S ^ 5) := by field_simp; ring
      _ ≤ S⁻¹ ^ 2 / 2 * Real.sqrt (N * (S⁻¹ ^ 9 / 2)) := by gcongr
  have hScalarCondition : 0 < S⁻¹ := inv_pos.2 hS0
  have hInvSLe : S⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have h4 : S⁻¹ ^ 9 / 2 + S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 / 2 := by
    have h7 : S⁻¹ ^ 7 ≤ 1 / 100 := le_trans (pow_le_of_le_one hScalarCondition.le (by linarith) (by norm_num)) hInvSLe
    have h2 : S⁻¹ ^ 2 ≤ 1 / 100 := le_trans (pow_le_of_le_one hScalarCondition.le (by linarith) (by norm_num)) hInvSLe
    have hInvNineSplit : S⁻¹ ^ 9 = S⁻¹ ^ 2 * S⁻¹ ^ 7 := by ring
    have hInvFourSplit : S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 := by ring
    have hp : 0 ≤ S⁻¹ ^ 2 := by positivity
    have a1 : S⁻¹ ^ 2 * S⁻¹ ^ 7 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h7 hp
    have a2 : S⁻¹ ^ 2 * S⁻¹ ^ 2 ≤ S⁻¹ ^ 2 * (1 / 100) := mul_le_mul_of_nonneg_left h2 hp
    rw [hInvNineSplit, hInvFourSplit]
    linarith
  linarith

theorem log_growth_poly_le {S G : ℝ} (hS : 100 ≤ S) (hG : 1 ≤ G) (hLogBound28 : Real.log G ≤ S) {N : ℕ}
    (hN : (N : ℝ) ≤ 2 * S ^ 20) : 4 * 10 ^ 5 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2) ≤ S ^ 30 := by
  have hS0 : 0 < S := by linarith
  have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg hG
  have hl : Real.log (G ^ 2) ≤ 2 * S := by rw [Real.log_pow]; push_cast; linarith
  have hLogGSqNonneg : 0 ≤ Real.log (G ^ 2) := by rw [Real.log_pow]; positivity
  have h3 : S ^ 3 + 1 ≤ 2 * S ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (show (1:ℝ) ≤ S by linarith) 3]
  calc 4 * 10 ^ 5 * (N : ℝ) * (S ^ 3 + 1) * Real.log (G ^ 2)
      ≤ 4 * 10 ^ 5 * (2 * S ^ 20) * (2 * S ^ 3) * (2 * S) := by gcongr
    _ = 3200000 * S ^ 24 := by ring
    _ ≤ S ^ 6 * S ^ 24 := by
        gcongr
        calc (3200000 : ℝ) ≤ 100 ^ 6 := by norm_num
          _ ≤ S ^ 6 := by gcongr
    _ = S ^ 30 := by ring

theorem growthScale_consequences2 {ω : PrimeWeights2} {S G : ℝ} (h : GrowthScale ω S G) :
    0 < S ∧ 1 ≤ G ∧ 100 ≤ G ^ 2 ∧ 1 / G ^ 2 ≤ S⁻¹ ^ 9 / 2 ∧ S ^ 3 ≤ G ^ 2 ∧ 4 * G ≤ G ^ 2 ∧
      2 * S ^ 20 ≤ G ^ 2 ∧ (G ^ 2) ^ 140 ≤ ω.Λ := by
  obtain ⟨hS, hOneLeS, -, hΛ⟩ := h
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have hPowLeG : ∀ k ≤ 50, S ^ k ≤ G := fun k hk => le_trans (pow_le_pow_right₀ hS1 hk) hOneLeS
  have hSLeG2 : S ≤ G := by simpa using hPowLeG 1 (by norm_num)
  have hOneLeG : 1 ≤ G := by linarith
  have hGLeSq : G ≤ G ^ 2 := by nlinarith
  have hTwoPowTwentyLe : 2 * S ^ 20 ≤ S ^ 21 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 20]
  have hTwoPowNineLe : 2 * S ^ 9 ≤ S ^ 10 := by
    rw [pow_succ]; nlinarith [pow_pos hS0 9]
  refine ⟨hS0, hOneLeG, by nlinarith, ?_, le_trans (hPowLeG 3 (by norm_num)) hGLeSq, by nlinarith,
    le_trans hTwoPowTwentyLe (le_trans (hPowLeG 21 (by norm_num)) hGLeSq), ?_⟩
  · have hTwoPowNineLeGSq : 2 * S ^ 9 ≤ G ^ 2 := le_trans hTwoPowNineLe (le_trans (hPowLeG 10 (by norm_num)) hGLeSq)
    have hp : 0 < 2 * S ^ 9 := by positivity
    calc 1 / G ^ 2 ≤ 1 / (2 * S ^ 9) := one_div_le_one_div_of_le hp hTwoPowNineLeGSq
      _ = S⁻¹ ^ 9 / 2 := by field_simp
  · calc (G ^ 2) ^ 140 = G ^ 280 := by ring
      _ ≤ G ^ 1000 := pow_le_pow_right₀ hOneLeG (by norm_num)
      _ ≤ ω.Λ := hΛ

theorem small_errors_le_inv {S : ℝ} (hS : 100 ≤ S) {N : ℕ} (hN : S ^ 20 ≤ N) :
    S⁻¹ ^ 9 / 2 + 2 * S ^ 3 / Real.sqrt N ≤ 1 / S := by
  have hS0 : 0 < S := by linarith
  have hQLower12 : S ^ 10 ≤ Real.sqrt N := by
    rw [show S ^ 10 = Real.sqrt ((S ^ 10) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by rw [← pow_mul]; exact hN)
  have hsq : 0 < Real.sqrt N := lt_of_lt_of_le (by positivity) hQLower12
  have h1 : 2 * S ^ 3 / Real.sqrt N ≤ 1 / (2 * S) := by
    rw [div_le_div_iff₀ hsq (by positivity)]
    have hFourLePow : 4 ≤ S ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS 6)
    calc 2 * S ^ 3 * (2 * S) = 4 * S ^ 4 := by ring
      _ ≤ S ^ 6 * S ^ 4 := by gcongr
      _ = 1 * S ^ 10 := by ring
      _ ≤ 1 * Real.sqrt N := by gcongr
  have h2 : S⁻¹ ^ 9 / 2 ≤ 1 / (2 * S) := by
    have hScalarCondition : 0 < S⁻¹ := inv_pos.2 hS0
    have : S⁻¹ ^ 9 ≤ S⁻¹ := pow_le_of_le_one hScalarCondition.le (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
    have e : 1 / (2 * S) = S⁻¹ / 2 := by field_simp
    rw [e]; linarith
  have e : 1 / S = 1 / (2 * S) + 1 / (2 * S) := by field_simp; ring
  linarith

theorem weighted_sum_exceptional_le (ω : PrimeWeights2) {f : Nat.Primes → ℝ} {Q : Nat.Primes → Prop} [DecidablePred Q]
    {C ε c : ℝ} (hC : 0 ≤ C) (hQ : ω.ForMostGoodPrimes ε Q) :
    ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) ≤ ∑ P ∈ ω.S, ω.w P * f P + c + C * ε := by
  have hQ' : ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) ≤ ε := by
    unfold PrimeWeights2.ForMostGoodPrimes at hQ
    rw [Finset.sum_filter] at hQ
    convert hQ
  have hsum : ∑ P ∈ ω.S, ω.w P * (f P + c + (if Q P then 0 else C)) =
      ∑ P ∈ ω.S, ω.w P * f P + c * ∑ P ∈ ω.S, ω.w P + ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  have hWeightedSumLe : ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C) ≤ C * ε := by
    calc ∑ P ∈ ω.S, ω.w P * (if Q P then 0 else C)
        ≤ ∑ P ∈ ω.S, C * (if ¬ Q P then ω.w P else 0) := by
          refine Finset.sum_le_sum fun P _ => ?_
          by_cases hq : Q P
          · simp [hq]
          · simp [hq, mul_comm]
      _ = C * ∑ P ∈ ω.S, (if ¬ Q P then ω.w P else 0) := by rw [Finset.mul_sum]
      _ ≤ C * ε := mul_le_mul_of_nonneg_left hQ' hC
  rw [hsum, ω.weightSum3, mul_one]
  linarith

theorem nondeg_of_pair_nondeg {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)] [∀ α, Fintype (Δ α)] {E : (α : σ) → SampleDomain → Γ α}
    {Q : (α : σ) → SampleDomain → Δ α} (h : Uniform2 fun o α => (E α o, Q α o)) : Uniform2 fun o α => E α o :=
  Locality.nondegenerate_fst_of_pair (E := fun o α => E α o) (E' := fun o α => Q α o)
    (Locality.nondegenerate_comp_equiv h (Equiv.arrowProdEquivProdArrow σ Γ Δ))

theorem nondeg_sum_elim_of_indep {m : ℕ} [NeZero m] {E : σ → SampleDomain → ZMod m} {E' : σ' → SampleDomain → ZMod m}
    (h : Uniform2 fun o α => E α o) (h' : Uniform2 fun o α => E' α o)
    (hi : Indep (fun o α => E α o) (fun o α => E' α o)) : Uniform2 fun o α => Sum.elim E E' α o := by
  have := Locality.nondegenerate_comp_equiv (nondegenerate_pair_iff.2 ⟨h, h', hi⟩) (Equiv.sumArrowEquivProdArrow σ σ' (ZMod m)).symm
  convert this using 1
  funext o β
  cases β <;> rfl

theorem lift_mismatch_le_of_mod {m q : ℕ} [NeZero m] {X : SampleDomain → ZMod q} {E : SampleDomain → ZMod m} {Q : SampleDomain → ℕ} {t : ℝ}
    (h : prob (fun o => lift2 X o ≠ lift2 E o + (m : ℤ) * (Q o : ℤ)) ≤ t) : prob (fun o => E o ≠ project2 m (lift2 X) o) ≤ t := by
  refine le_trans (FiniteProbability.prob_mono (B := fun o => lift2 X o ≠ lift2 E o + (m : ℤ) * (Q o : ℤ)) fun o ho heq => ho ?_) h
  show E o = ((lift2 X o : ℤ) : ZMod m)
  rw [heq]
  simp [lift2, ZMod.natCast_self, ZMod.natCast_zmod_val]

theorem div_le_tau_of_mul_pow_le {S : ℝ} (hS : 100 ≤ S) {m q : ℕ} (hq : 4 * (m : ℝ) * S ^ 20 ≤ q) :
    (m : ℝ) / q ≤ tau2 S := by
  unfold tau2
  have hS0 : 0 < S := by linarith
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp only [Nat.cast_zero, zero_div]; positivity
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hQPos : 0 < (q : ℝ) := lt_of_lt_of_le (by positivity) hq
  rw [div_le_iff₀ hQPos, inv_pow]
  have h1 : (m : ℝ) * S ^ 20 ≤ q := by nlinarith [pow_pos hS0 20]
  calc (m : ℝ) = (S ^ 20)⁻¹ * (m * S ^ 20) := by field_simp
    _ ≤ (S ^ 20)⁻¹ * q := by gcongr

end ZeroEstimates
