/- Reading edition
Establishes additivity of decreasing profiles, sum formulas for weighted points,
growth-scale consequences, and rules combining approximation bounds under addition,
scaling and finite sums over the number field setting.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.N.NumberFieldRationalApproximation
public import P.AuxiliaryBounds.W.WeightedPrimeRationalSumApproximation
public import P.AuxiliaryBounds.R.RationalBoxSumApproximation
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.AuxiliaryBounds.I.IntegerApproximantCombination

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace HasLabelSymmetry

private theorem admissible_weights_zero {n : ℕ} : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem isDecreasingProfile_add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) : IsDecreasingProfile n (a + b) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  obtain ⟨hAddendProperty, ⟨C, hC⟩, hAddendAux, hAddendSpec⟩ := hb
  refine ⟨fun m => (h1 m).add (hAddendProperty m), ⟨B + C, fun m μ => add_le_add (hB m μ) (hC m μ)⟩,
    fun m μ => add_le_add (h3 m μ) (hAddendAux m μ), fun m hm => ?_⟩
  funext μ
  simp [h4 m hm, hAddendSpec m hm]

private theorem isDecreasingProfile_list_sum {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0)) (hl : ∀ a ∈ l, ∀ α, IsDecreasingProfile n (a α)) (α : σ) :
    IsDecreasingProfile n (l.sum α) := by
  induction l with
  | nil => exact admissible_weights_zero
  | cons a l ih =>
    rw [List.sum_cons, Pi.add_apply]
    exact isDecreasingProfile_add (hl a (by simp) α) (ih fun b hb => hl b (by simp [hb]))

private theorem weightedPoint_list_sum_eq_foldr (w : ZeroEstimates.Setup2) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0))
    (hl : ∀ a ∈ l, ∀ α, IsDecreasingProfile n (a α)) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    w.coneSum2 P n l.sum E = (l.map fun a => w.coneSum2 P n a E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rw [List.sum_nil, List.map_nil, List.foldr_nil]; exact w.conePoint_zero_profile P hP hE
  | cons a l ih =>
    have hl' : ∀ b ∈ l, ∀ α, IsDecreasingProfile n (b α) := fun b hb => hl b (by simp [hb])
    rw [List.sum_cons, w.dimScaleRel P hP (hl a (by simp)) (isDecreasingProfile_list_sum l hl') hE, ih hl', List.map_cons,
      List.foldr_cons]

private theorem weightedPoint_finset_sum_eq_boxSum (w : ZeroEstimates.Setup2) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} (s : Finset ι)
    (a : ι → σ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ s, ∀ α, IsDecreasingProfile n (a i α)) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)}
    (hE : Uniform2 fun o α => E α o) : w.coneSum2 P n (∑ i ∈ s, a i) E = coneSum s fun i => w.coneSum2 P n (a i) E := by
  have hl : ∀ b ∈ s.toList.map a, ∀ α, IsDecreasingProfile n (b α) := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    exact ha i (Finset.mem_toList.1 hi)
  rw [← Finset.sum_map_toList, weightedPoint_list_sum_eq_foldr w P hP _ hl hE, List.map_map]
  rfl

private theorem mul_pow_le_pow_of_le_pow_sub {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (hkm2 : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel hkm2]

private theorem growthScale_consequences {ω : PrimeWeights2} {S G : ℝ} (hreg : ZeroEstimates.GrowthScale ω S G) :
    100 ≤ G ∧ 1 / G ≤ S⁻¹ ^ 9 ∧ S⁻¹ ^ 9 ≤ 1 ∧ S ^ 3 ≤ G ∧ S⁻¹ ^ 9 ≤ S⁻¹ ^ 2 ∧ G ^ 10 ≤ ω.Λ ∧
      G ^ 70 ≤ ω.Λ ∧ 0 ≤ Real.log G ∧ Real.log G ≤ S := by
  obtain ⟨hS, hSLeG, hRegSecond, hΛ⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hSPos : (0 : ℝ) < S := by linarith
  have hSPowLeG : ∀ k : ℕ, k ≤ 50 → S ^ k ≤ G := fun k hk => (pow_le_pow_right₀ hS1 hk).trans hSLeG
  have hG : 100 ≤ G := by
    have := hSPowLeG 1 (by norm_num)
    rw [pow_one] at this
    linarith
  have hOneLeG : (1 : ℝ) ≤ G := by linarith
  have hinv : S⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hS1
  have hInvSNonneg : 0 ≤ S⁻¹ := inv_nonneg.2 hSPos.le
  refine ⟨hG, ?_, pow_le_one₀ hInvSNonneg hinv, hSPowLeG 3 (by norm_num), pow_le_pow_of_le_one hInvSNonneg hinv (by norm_num),
    (pow_le_pow_right₀ hOneLeG (by norm_num)).trans hΛ, (pow_le_pow_right₀ hOneLeG (by norm_num)).trans hΛ,
    Real.log_nonneg hOneLeG, hRegSecond⟩
  rw [inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (pow_pos hSPos 9) (hSPowLeG 9 (by norm_num))


theorem bounds_mono_four {w : Setup2 L} {P : Nat.Primes} {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)}
    {V : σ → SampleDomain → 𝓞 L} (h : w.Bounds5 P n τ E V) : w.Bounds5 P n (4 * τ) E V :=
  ⟨h.1, fun α => (h.2 α).trans (by linarith)⟩

private theorem inv_pow_nonneg {S : ℝ} (hS : 0 ≤ S) : 0 ≤ tau2 S := pow_nonneg (inv_nonneg.2 hS) _

private theorem thirdCanonicalClass_le_scale {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) : w.supportedSet ≤ S :=
  (le_self_pow₀ (by linarith [w.reduction8.hundred]) (by norm_num)).trans hreg.2.2

private theorem reduction_smul {w : Setup2 L} {P : Nat.Primes} (c : ℝ≥0) (y : w.W.M.F) :
    w.reduce2 P (c • y) = c • w.reduce2 P y := by
  unfold Setup2.reduce2
  split_ifs
  · exact ReductionData6.reduce_smul _ c y
  · simp

end HasLabelSymmetry

open HasLabelSymmetry

theorem Setup2.HasWeightedApprox.add {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → 𝓞 L} (ha : w.ShiftChainCondition ω S n a V) (hb : w.ShiftChainCondition ω S n b V)
    (hab : w.ShiftChainCondition ω S n (a + b) V) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (hOneLeE4 : e' ≤ 1)
    (h : w.HasWeightedApprox ω S n a V B e) (h' : w.HasWeightedApprox ω S n b V B' e') :
    w.HasWeightedApprox ω S n (a + b) V (B + B' + S ^ 30) (e + e' + 1 / S) := by
  obtain ⟨hG, hDeltaPos10, hδ1, hPowLeG2, hδ2, hSLeG2, -, hLogNonneg, hDeltaSmall3⟩ := growthScale_consequences hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hWidthLe8 : w.supportedSet ≤ S := thirdCanonicalClass_le_scale hreg
  have hc0 : (0 : ℝ) ≤ w.supportedSet := by linarith [w.reduction8.hundred]
  have hSLeG : S ≤ G := (le_self_pow₀ (by linarith) (by norm_num)).trans hPowLeG2
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hf⟩ := h
  obtain ⟨y', f', hy', hYPrimeAux, hFPrimeAux, hf'⟩ := h'
  obtain ⟨z, hz, -, hZSpec16⟩ := exists_rat_box_sum_approx w ω hreg.2.1 hG (hWidthLe8.trans hSLeG) hDeltaPos10 hδ1 hPowLeG2 hPowLeG2 hB hB' hSLeG2 hy hy'
  classical
  have hLocalExists : ∀ P ∈ ω.S, ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), w.Bounds5 P n (tau2 S) E V :=
    fun P hP => (hab.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → SampleDomain → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (hLocalExists P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.Bounds5 P n (tau2 S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (hLocalExists P hP).choose_spec
  have hOneLeSCube : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have hR : S ^ 3 + S ^ 3 + S⁻¹ ^ 9 ≤ S ^ 7 := by
    have := mul_pow_le_pow_of_le_pow_sub (C := 3) hS (k := 3) (m := 7) (by norm_num) (by norm_num)
    linarith
  have hApproxForMost : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P =>
      dist (w.reduce2 P z) (w.toBase5.coneSum2 P n ((a + b) P) (E P)) ≤ (f P + f' P) + S⁻¹ ^ 2 := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hZSpec16 le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
    have hsum : w.toBase5.coneSum2 P n ((a + b) P) (E P) = w.toBase5.coneSum2 P n (a P) (E P) ⊞₂ w.toBase5.coneSum2 P n (b P) (E P) :=
      w.toBase5.dimScaleRel P h7 (ha.2.2 P hP).1 (hb.2.2 P hP).1 (hE P hP).1
    rw [hsum]
    calc dist (w.reduce2 P z) (w.toBase5.coneSum2 P n (a P) (E P) ⊞₂ w.toBase5.coneSum2 P n (b P) (E P))
        ≤ dist (w.reduce2 P z) (w.reduce2 P y ⊞₂ w.reduce2 P y') +
            dist (w.reduce2 P y ⊞₂ w.reduce2 P y') (w.toBase5.coneSum2 P n (a P) (E P) ⊞₂ w.toBase5.coneSum2 P n (b P) (E P)) :=
          dist_triangle _ _ _
      _ ≤ S⁻¹ ^ 9 + (f P + f' P) :=
          add_le_add hQ.1 ((MetricCone.dist_box_eq_of_compatible _ _ _ _).trans
            (add_le_add (hf P hP _ (hE P hP)) (hf' P hP _ (hE P hP))))
      _ ≤ (f P + f' P) + S⁻¹ ^ 2 := by linarith
  have hSumLe23 : ∑ P ∈ ω.S, ω.w P * (f P + f' P) ≤ e + e' := by
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  obtain ⟨u, g, hu, hg0, hGBound10, hg⟩ := w.rational_approx_of_local_closeness hreg hab hz hR E
    (fun P hP => bounds_mono_four (inv_pow_nonneg hS0) (hE P hP)) (fun P => add_nonneg (hErrorNonneg19 P) (hYPrimeAux P))
    (by linarith) hSumLe23 hApproxForMost
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, hGBound10, hg⟩
  have hPowLe39 := mul_pow_le_pow_of_le_pow_sub (C := 30) hS (k := 5) (m := 30) (by norm_num) (by norm_num)
  have h1 : 10 * w.supportedSet * (S ^ 3 + S ^ 3 + 1) ≤ 10 * S * (3 * S ^ 3) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hmul : 10 * w.supportedSet * (S ^ 3 + S ^ 3 + 1) * Real.log G ≤ 10 * S * (3 * S ^ 3) * S :=
    mul_le_mul h1 hDeltaSmall3 hLogNonneg (by rw [show 10 * S * (3 * S ^ 3) = 30 * S ^ 4 by ring]; positivity)
  have hRingEq3 : 10 * S * (3 * S ^ 3) * S = 30 * S ^ 5 := by ring
  linarith

theorem Setup2.HasWeightedApprox.smul {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → 𝓞 L} (ha : w.ShiftChainCondition ω S n a V) {c : ℝ≥0} (hc : (c : ℝ) ≤ S)
    (hca : w.ShiftChainCondition ω S n (c • a) V) {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1)
    (h : w.HasWeightedApprox ω S n a V B e) :
    w.HasWeightedApprox ω S n (c • a) V (c * B) (c * e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hf⟩ := h
  classical
  have hLocalExists : ∀ P ∈ ω.S, ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), w.Bounds5 P n (tau2 S) E V :=
    fun P hP => (hca.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → SampleDomain → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (hLocalExists P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.Bounds5 P n (tau2 S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (hLocalExists P hP).choose_spec
  have hR : (c : ℝ) * S ^ 3 ≤ S ^ 7 := by
    have h4 := mul_pow_le_pow_of_le_pow_sub (C := 1) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    have : (c : ℝ) * S ^ 3 ≤ S * S ^ 3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hS0 3)
    have hRingEq3 : S * S ^ 3 = 1 * S ^ 4 := by ring
    linarith
  have hApproxForMost : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P =>
      dist (w.reduce2 P (c • y)) (w.toBase5.coneSum2 P n ((c • a) P) (E P)) ≤ c * f P + S⁻¹ ^ 2 := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.forMostGoodPrimes_zero_of_forall ω fun P hP => ?_) (by positivity) fun _ _ hQ => hQ
    have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
    rw [reduction_smul, show (c • a) P = c • a P from rfl,
      w.toBase5.cone_sum_smul P h7 (ha.2.2 P hP).1 c (hE P hP).1]
    erw [MetricCone.dist_smul_smul]
    have := mul_le_mul_of_nonneg_left (hf P hP _ (hE P hP)) (NNReal.coe_nonneg c)
    have : (0 : ℝ) ≤ S⁻¹ ^ 2 := by positivity
    linarith
  have hSumLe23 : ∑ P ∈ ω.S, ω.w P * (c * f P) ≤ c * e := by
    have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  exact w.rational_approx_of_local_closeness hreg hca (hy.smul c) hR E (fun P hP => bounds_mono_four (inv_pow_nonneg hS0) (hE P hP))
    (fun P => mul_nonneg (NNReal.coe_nonneg c) (hErrorNonneg19 P)) (by linarith) hSumLe23 hApproxForMost

theorem Setup2.HasWeightedApprox.smul_of_le_one {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} (hS : 0 ≤ S) (hω : w.Support2 ω) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, ∀ α, IsDecreasingProfile n (a P α)) {V : σ → SampleDomain → 𝓞 L} {c : ℝ≥0}
    (hc : c ≤ 1) {B e : ℝ} (h : w.HasWeightedApprox ω S n a V B e) :
    w.HasWeightedApprox ω S n (c • a) V (c * B) (c * e) := by
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hf⟩ := h
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, fun P => c * f P, (hy.smul c).mono ?_ le_rfl, fun P => mul_nonneg (NNReal.coe_nonneg c) (hErrorNonneg19 P),
    ?_, fun P hP E hE => ?_⟩
  · have := mul_le_mul_of_nonneg_right hc1 (pow_nonneg hS 3)
    linarith
  · have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  · rw [reduction_smul, show (c • a) P = c • a P from rfl, w.toBase5.cone_sum_smul P (ω.primeGe P hP) (ha P hP) c hE.1]
    erw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left (hf P hP E hE) (NNReal.coe_nonneg c)

theorem Setup2.HasWeightedApprox.sum2 {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → 𝓞 L}
    (ha : ∀ i ∈ s, w.ShiftChainCondition ω S n (a i) V) (hsum : w.ShiftChainCondition ω S n (∑ i ∈ s, a i) V) {B e : ι → ℝ}
    (hB : ∀ i ∈ s, B i ≤ G) (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1)
    (h : ∀ i ∈ s, w.HasWeightedApprox ω S n (a i) V (B i) (e i)) :
    w.HasWeightedApprox ω S n (∑ i ∈ s, a i) V (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  obtain ⟨hG, hDeltaPos10, hδ1, hPowLeG2, hδ2, -, hScalePowerBound, hLogNonneg, hDeltaSmall3⟩ := growthScale_consequences hreg.1
  have hS : 100 ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hWidthLe8 : w.supportedSet ≤ S := thirdCanonicalClass_le_scale hreg
  have hc0 : (0 : ℝ) ≤ w.supportedSet := by linarith [w.reduction8.hundred]
  have hSLeG : S ≤ G := (le_self_pow₀ (by linarith) (by norm_num)).trans hPowLeG2
  classical
  simp only [Setup2.HasWeightedApprox, Setup2.HasWeightedApproxAtRadius] at h
  choose! y f hy hErrorNonneg19 hfe hf using h
  obtain ⟨z, hz, -, hZSpec16⟩ := exists_rational_finset_sum w ω hreg.2.1 hG (hWidthLe8.trans hSLeG) hDeltaPos10 hδ1 s (hs.trans hSLeG)
    (R := fun _ => S ^ 3) hy (fun _ _ => hPowLeG2) hB hScalePowerBound
  have hLocalExists : ∀ P ∈ ω.S, ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), w.Bounds5 P n (tau2 S) E V :=
    fun P hP => (hsum.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → SampleDomain → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (hLocalExists P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, w.Bounds5 P n (tau2 S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (hLocalExists P hP).choose_spec
  have hcard0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
  have hSumSCubeEq : ∑ _i ∈ s, S ^ 3 = s.card * S ^ 3 := by rw [Finset.sum_const, nsmul_eq_mul]
  have hCardMulSCubeLeSFourth : s.card * S ^ 3 ≤ S ^ 4 := by
    have := mul_le_mul_of_nonneg_right hs (pow_nonneg hS0 3)
    have hRingEq3 : S * S ^ 3 = S ^ 4 := by ring
    linarith
  have hOneLeSFourth : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ (by linarith)
  have hR : ∑ _i ∈ s, S ^ 3 + S⁻¹ ^ 9 ≤ S ^ 7 := by
    have := mul_pow_le_pow_of_le_pow_sub (C := 2) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    rw [hSumSCubeEq]
    linarith
  have hApproxForMost : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P =>
      dist (w.reduce2 P z) (w.toBase5.coneSum2 P n ((∑ i ∈ s, a i) P) (E P)) ≤ (∑ i ∈ s, f i P) + S⁻¹ ^ 2 := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hZSpec16 le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
    rw [Finset.sum_apply, weightedPoint_finset_sum_eq_boxSum w.toBase5 P h7 s (fun i => a i P)
      (fun i hi => ((ha i hi).2.2 P hP).1) (hE P hP).1]
    calc dist (w.reduce2 P z) (coneSum s fun i => w.toBase5.coneSum2 P n (a i P) (E P))
        ≤ dist (w.reduce2 P z) (coneSum s fun i => w.reduce2 P (y i)) +
            dist (coneSum s fun i => w.reduce2 P (y i)) (coneSum s fun i => w.toBase5.coneSum2 P n (a i P) (E P)) :=
          dist_triangle _ _ _
      _ ≤ S⁻¹ ^ 9 + ∑ i ∈ s, f i P :=
          add_le_add hQ ((dist_finset_box_sum_le_sum_dist s _ _).trans (Finset.sum_le_sum fun i hi => hf i hi P hP _ (hE P hP)))
      _ ≤ (∑ i ∈ s, f i P) + S⁻¹ ^ 2 := by linarith
  have hSumLe23 : ∑ P ∈ ω.S, ω.w P * ∑ i ∈ s, f i P ≤ ∑ i ∈ s, e i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i hi => hfe i hi
  have hSumELeSAddOne : ∑ i ∈ s, e i ≤ S + 1 := by
    have : ∑ i ∈ s, e i ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum he
    rw [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    linarith
  obtain ⟨u, g, hu, hg0, hGBound10, hg⟩ := w.rational_approx_of_local_closeness hreg hsum hz hR E
    (fun P hP => bounds_mono_four (inv_pow_nonneg hS0) (hE P hP)) (fun P => Finset.sum_nonneg fun i hi => hErrorNonneg19 i hi P)
    hSumELeSAddOne hSumLe23 hApproxForMost
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, hGBound10, hg⟩
  have hPowLe39 := mul_pow_le_pow_of_le_pow_sub (C := 400) hS (k := 7) (m := 30) (by norm_num) (by norm_num)
  have hSumSCubeAddOneNonneg : (0 : ℝ) ≤ ∑ _i ∈ s, S ^ 3 + 1 := by
    rw [hSumSCubeEq]
    nlinarith [pow_nonneg hS0 3]
  have hA : (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) ≤ S * (2 * S ^ 4) := by
    rw [hSumSCubeEq]
    exact mul_le_mul hs (by linarith) (by positivity) hS0
  have hScaledCardSumBound : 200 * w.supportedSet * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) ≤ 200 * S * (S * (2 * S ^ 4)) := by
    have : 200 * w.supportedSet * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) =
        (200 * w.supportedSet) * ((s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1)) := by ring
    rw [this]
    exact mul_le_mul (by linarith) hA (mul_nonneg hcard0 hSumSCubeAddOneNonneg) (by linarith)
  have hmul : 200 * w.supportedSet * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) * Real.log G ≤
      200 * S * (S * (2 * S ^ 4)) * S :=
    mul_le_mul hScaledCardSumBound hDeltaSmall3 hLogNonneg (by rw [show 200 * S * (S * (2 * S ^ 4)) = 400 * S ^ 6 by ring]; positivity)
  have hRingEq3 : 200 * S * (S * (2 * S ^ 4)) * S = 400 * S ^ 7 := by ring
  linarith

end ZeroEstimates.Field.Quantitative2
