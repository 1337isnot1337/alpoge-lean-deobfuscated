/- Reading edition
Integer-valued counterpart proving additivity of decreasing profiles, sum formulas for
weighted points, growth-scale consequences, and how approximation bounds combine under
addition, scaling and finite sums.
-/

module
public import P.AuxiliaryBounds.R.RationalPointApproximationQuality
public import P.AuxiliaryBounds.R.RationalApproximationOfBoxSumsPart2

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

namespace HasLabelSymmetry

theorem isDecreasingProfile_zero {n : ℕ} : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem isDecreasingProfile_add {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) : IsDecreasingProfile n (a + b) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  obtain ⟨hAddendProperty, ⟨C, hC⟩, hAddendAux, hAddendSpec⟩ := hb
  refine ⟨fun m => (h1 m).add (hAddendProperty m), ⟨B + C, fun m μ => add_le_add (hB m μ) (hC m μ)⟩,
    fun m μ => add_le_add (h3 m μ) (hAddendAux m μ), fun m hm => ?_⟩
  funext μ
  simp [h4 m hm, hAddendSpec m hm]

theorem isDecreasingProfile_list_sum {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0)) (hl : ∀ a ∈ l, ∀ α, IsDecreasingProfile n (a α)) (α : σ) :
    IsDecreasingProfile n (l.sum α) := by
  induction l with
  | nil => exact isDecreasingProfile_zero
  | cons a l ih =>
    rw [List.sum_cons, Pi.add_apply]
    exact isDecreasingProfile_add (hl a (by simp) α) (ih fun b hb => hl b (by simp [hb]))

theorem coneSum_list_sum (w : Setup2) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} (l : List (σ → ℕ → ℝ → ℝ≥0))
    (hl : ∀ a ∈ l, ∀ α, IsDecreasingProfile n (a α)) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) :
    w.coneSum2 P n l.sum E = (l.map fun a => w.coneSum2 P n a E).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => rw [List.sum_nil, List.map_nil, List.foldr_nil]; exact w.conePoint_zero_profile P hP hE
  | cons a l ih =>
    have hl' : ∀ b ∈ l, ∀ α, IsDecreasingProfile n (b α) := fun b hb => hl b (by simp [hb])
    rw [List.sum_cons, w.dimScaleRel P hP (hl a (by simp)) (isDecreasingProfile_list_sum l hl') hE, ih hl', List.map_cons,
      List.foldr_cons]

theorem coneSum_finset_sum (w : Setup2) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} (s : Finset ι)
    (a : ι → σ → ℕ → ℝ → ℝ≥0) (ha : ∀ i ∈ s, ∀ α, IsDecreasingProfile n (a i α)) {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)}
    (hE : Uniform2 fun o α => E α o) : w.coneSum2 P n (∑ i ∈ s, a i) E = coneSum s fun i => w.coneSum2 P n (a i) E := by
  have hl : ∀ b ∈ s.toList.map a, ∀ α, IsDecreasingProfile n (b α) := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
    exact ha i (Finset.mem_toList.1 hi)
  rw [← Finset.sum_map_toList, coneSum_list_sum w P hP _ hl hE, List.map_map]
  rfl

theorem const_mul_pow_le_pow2 {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (hkm2 : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel hkm2]

theorem growthScale_bounds {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) :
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

theorem bounds_mono_four {m : ℕ} [NeZero m] {τ : ℝ} (hτ : 0 ≤ τ) {E : σ → SampleDomain → ZMod m} {V : σ → SampleDomain → ℤ}
    (h : Bounds5 τ E V) : Bounds5 (4 * τ) E V :=
  ⟨h.1, fun α => (h.2 α).trans (by linarith)⟩

theorem tau_nonneg {S : ℝ} (hS : 0 ≤ S) : 0 ≤ tau2 S := pow_nonneg (inv_nonneg.2 hS) _

end HasLabelSymmetry

open HasLabelSymmetry

theorem Setup2.HasWeightedApprox.add {w : Setup2} {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → ℤ} (ha : ShiftChainCondition ω S n a V) (hb : ShiftChainCondition ω S n b V)
    (hab : ShiftChainCondition ω S n (a + b) V) {B B' e e' : ℝ} (hB : B ≤ G) (hB' : B' ≤ G) (he : e ≤ 1) (hOneLeE4 : e' ≤ 1)
    (h : w.HasWeightedApprox ω S n a V B e) (h' : w.HasWeightedApprox ω S n b V B' e') :
    w.HasWeightedApprox ω S n (a + b) V (B + B' + S ^ 30) (e + e' + 1 / S) := by
  obtain ⟨hG, hDeltaPos10, hδ1, hPowLeG2, hδ2, hRegCond, -, hLogNonneg, hDeltaSmall3⟩ := growthScale_bounds hreg
  have hS : 100 ≤ S := hreg.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hf⟩ := h
  obtain ⟨y', f', hy', hYFSpec, hFSpec, hf'⟩ := h'
  obtain ⟨z, hz, -, hZSpec16⟩ := exists_rat_box_sum_approx w.additionLawsExistIff ω hG hDeltaPos10 hδ1 hPowLeG2 hPowLeG2 hB hB' hRegCond hy hy'
  classical
  have hLocalExists : ∀ P ∈ ω.S, ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 (tau2 S) E V :=
    fun P hP => (hab.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → SampleDomain → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (hLocalExists P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, Bounds5 (tau2 S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (hLocalExists P hP).choose_spec
  have hOneLeSCube : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ (by linarith)
  have hR : S ^ 3 + S ^ 3 + S⁻¹ ^ 9 ≤ S ^ 7 := by
    have := const_mul_pow_le_pow2 (C := 3) hS (k := 3) (m := 7) (by norm_num) (by norm_num)
    linarith
  have hApproxForMost : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P =>
      dist (w.A.restrictValue P z) (w.coneSum2 P n ((a + b) P) (E P)) ≤ (f P + f' P) + S⁻¹ ^ 2 := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hZSpec16 le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
    have hsum : w.coneSum2 P n ((a + b) P) (E P) = w.coneSum2 P n (a P) (E P) ⊞₂ w.coneSum2 P n (b P) (E P) :=
      w.dimScaleRel P h7 (ha.2.2 P hP).1 (hb.2.2 P hP).1 (hE P hP).1
    rw [hsum]
    calc dist (w.A.restrictValue P z) (w.coneSum2 P n (a P) (E P) ⊞₂ w.coneSum2 P n (b P) (E P))
        ≤ dist (w.A.restrictValue P z) (w.A.restrictValue P y ⊞₂ w.A.restrictValue P y') +
            dist (w.A.restrictValue P y ⊞₂ w.A.restrictValue P y') (w.coneSum2 P n (a P) (E P) ⊞₂ w.coneSum2 P n (b P) (E P)) :=
          dist_triangle _ _ _
      _ ≤ S⁻¹ ^ 9 + (f P + f' P) :=
          add_le_add hQ.1 ((MetricCone.dist_box_eq_of_compatible _ _ _ _).trans
            (add_le_add (hf P hP _ (hE P hP)) (hf' P hP _ (hE P hP))))
      _ ≤ (f P + f' P) + S⁻¹ ^ 2 := by linarith
  have hSumLe23 : ∑ P ∈ ω.S, ω.w P * (f P + f' P) ≤ e + e' := by
    simp only [mul_add, Finset.sum_add_distrib]
    linarith
  obtain ⟨u, g, hu, hg0, hGBound10, hg⟩ := w.rational_approx_of_local_closeness hreg hab hz hR E
    (fun P hP => bounds_mono_four (tau_nonneg hS0) (hE P hP)) (fun P => add_nonneg (hErrorNonneg19 P) (hYFSpec P))
    (by linarith) hSumLe23 hApproxForMost
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, hGBound10, hg⟩
  have hPowLe39 := const_mul_pow_le_pow2 (C := 3 * 10 ^ 4) hS (k := 4) (m := 30) (by norm_num) (by norm_num)
  have hmul : 10 ^ 4 * (S ^ 3 + S ^ 3 + 1) * Real.log G ≤ 10 ^ 4 * (3 * S ^ 3) * S :=
    mul_le_mul (by linarith) hDeltaSmall3 hLogNonneg (by positivity)
  have hRingEq3 : 10 ^ 4 * (3 * S ^ 3) * S = 3 * 10 ^ 4 * S ^ 4 := by ring
  linarith

theorem Setup2.HasWeightedApprox.smul {w : Setup2} {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → ℤ} (ha : ShiftChainCondition ω S n a V) {c : ℝ≥0} (hc : (c : ℝ) ≤ S)
    (hca : ShiftChainCondition ω S n (c • a) V) {B e : ℝ} (hB : B ≤ G) (he : e ≤ 1) (hce : c * e ≤ 1) (h : w.HasWeightedApprox ω S n a V B e) :
    w.HasWeightedApprox ω S n (c • a) V (c * B) (c * e + 1 / S) := by
  have hS : 100 ≤ S := hreg.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hf⟩ := h
  classical
  have hLocalExists : ∀ P ∈ ω.S, ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 (tau2 S) E V :=
    fun P hP => (hca.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → SampleDomain → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (hLocalExists P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, Bounds5 (tau2 S) (E P) V := fun P hP => by
    simp only [E, dif_pos hP]
    exact (hLocalExists P hP).choose_spec
  have hR : (c : ℝ) * S ^ 3 ≤ S ^ 7 := by
    have h4 := const_mul_pow_le_pow2 (C := 1) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    have : (c : ℝ) * S ^ 3 ≤ S * S ^ 3 := mul_le_mul_of_nonneg_right hc (pow_nonneg hS0 3)
    have hRingEq3 : S * S ^ 3 = 1 * S ^ 4 := by ring
    linarith
  have hApproxForMost : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P =>
      dist (w.A.restrictValue P (c • y)) (w.coneSum2 P n ((c • a) P) (E P)) ≤ c * f P + S⁻¹ ^ 2 := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.forMostGoodPrimes_zero_of_forall ω fun P hP => ?_) (by positivity) fun _ _ hQ => hQ
    have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
    rw [ArithmeticModel.reduce_smul, show (c • a) P = c • a P from rfl,
      w.cone_sum_smul P h7 (ha.2.2 P hP).1 c (hE P hP).1, MetricCone.dist_smul_smul]
    have := mul_le_mul_of_nonneg_left (hf P hP _ (hE P hP)) (NNReal.coe_nonneg c)
    have : (0 : ℝ) ≤ S⁻¹ ^ 2 := by positivity
    linarith
  have hSumLe23 : ∑ P ∈ ω.S, ω.w P * (c * f P) ≤ c * e := by
    have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  exact w.rational_approx_of_local_closeness hreg hca (hy.smul w.additionLawsExistIff c) hR E (fun P hP => bounds_mono_four (tau_nonneg hS0) (hE P hP))
    (fun P => mul_nonneg (NNReal.coe_nonneg c) (hErrorNonneg19 P)) (by linarith) hSumLe23 hApproxForMost

theorem Setup2.HasWeightedApprox.smul_of_le_one {w : Setup2} {ω : PrimeWeights2} {S : ℝ} (hS : 0 ≤ S) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : ∀ P ∈ ω.S, ∀ α, IsDecreasingProfile n (a P α)) {V : σ → SampleDomain → ℤ} {c : ℝ≥0}
    (hc : c ≤ 1) {B e : ℝ} (h : w.HasWeightedApprox ω S n a V B e) :
    w.HasWeightedApprox ω S n (c • a) V (c * B) (c * e) := by
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hf⟩ := h
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  refine ⟨c • y, fun P => c * f P, (hy.smul w.additionLawsExistIff c).mono ?_ le_rfl, fun P => mul_nonneg (NNReal.coe_nonneg c) (hErrorNonneg19 P), ?_,
    fun P hP E hE => ?_⟩
  · have := mul_le_mul_of_nonneg_right hc1 (pow_nonneg hS 3)
    linarith
  · have : ∑ P ∈ ω.S, ω.w P * (c * f P) = c * ∑ P ∈ ω.S, ω.w P * f P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hfe (NNReal.coe_nonneg c)
  · rw [ArithmeticModel.reduce_smul, show (c • a) P = c • a P from rfl, w.cone_sum_smul P (ω.primeGe P hP) (ha P hP) c hE.1,
      MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left (hf P hP E hE) (NNReal.coe_nonneg c)

theorem Setup2.HasWeightedApprox.sum2 {w : Setup2} {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ} {ι : Type}
    (s : Finset ι) (hs : (s.card : ℝ) ≤ S) {a : ι → Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → ℤ}
    (ha : ∀ i ∈ s, ShiftChainCondition ω S n (a i) V) (hsum : ShiftChainCondition ω S n (∑ i ∈ s, a i) V) {B e : ι → ℝ} (hB : ∀ i ∈ s, B i ≤ G)
    (hBs : ∑ i ∈ s, B i ≤ G) (he : ∀ i ∈ s, e i ≤ 1) (h : ∀ i ∈ s, w.HasWeightedApprox ω S n (a i) V (B i) (e i)) :
    w.HasWeightedApprox ω S n (∑ i ∈ s, a i) V (∑ i ∈ s, B i + S ^ 30) (∑ i ∈ s, e i + 1 / S) := by
  obtain ⟨hG, hDeltaPos10, hδ1, hPowLeG2, hδ2, -, hRegBound, hLogNonneg, hDeltaSmall3⟩ := growthScale_bounds hreg
  have hS : 100 ≤ S := hreg.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hSLeG : S ≤ G := by
    have := hPowLeG2
    have h1 : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  classical
  simp only [Setup2.HasWeightedApprox, Setup2.HasWeightedApproxAtRadius] at h
  choose! y f hy hErrorNonneg19 hfe hf using h
  obtain ⟨z, hz, -, hZSpec16⟩ := exists_rational_finset_sum w.additionLawsExistIff ω hG hDeltaPos10 hδ1 s (hs.trans hSLeG) (R := fun _ => S ^ 3) hy
    (fun _ _ => hPowLeG2) hB hRegBound
  have hLocalExists : ∀ P ∈ ω.S, ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 (tau2 S) E V :=
    fun P hP => (hsum.2.2 P hP).2.2.2
  let E : (P : Nat.Primes) → σ → SampleDomain → ZMod ((P : ℕ) ^ n) := fun P =>
    if hP : P ∈ ω.S then (hLocalExists P hP).choose else fun _ _ => 0
  have hE : ∀ P ∈ ω.S, Bounds5 (tau2 S) (E P) V := fun P hP => by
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
    have := const_mul_pow_le_pow2 (C := 2) hS (k := 4) (m := 7) (by norm_num) (by norm_num)
    rw [hSumSCubeEq]
    linarith
  have hApproxForMost : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P =>
      dist (w.A.restrictValue P z) (w.coneSum2 P n ((∑ i ∈ s, a i) P) (E P)) ≤ (∑ i ∈ s, f i P) + S⁻¹ ^ 2 := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hZSpec16 le_rfl fun P hP hQ => ?_
    have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
    rw [Finset.sum_apply, coneSum_finset_sum w P h7 s (fun i => a i P) (fun i hi => ((ha i hi).2.2 P hP).1)
      (hE P hP).1]
    calc dist (w.A.restrictValue P z) (coneSum s fun i => w.coneSum2 P n (a i P) (E P))
        ≤ dist (w.A.restrictValue P z) (coneSum s fun i => w.A.restrictValue P (y i)) +
            dist (coneSum s fun i => w.A.restrictValue P (y i)) (coneSum s fun i => w.coneSum2 P n (a i P) (E P)) :=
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
    (fun P hP => bounds_mono_four (tau_nonneg hS0) (hE P hP)) (fun P => Finset.sum_nonneg fun i hi => hErrorNonneg19 i hi P)
    hSumELeSAddOne hSumLe23 hApproxForMost
  refine ⟨u, g, hu.mono le_rfl ?_, hg0, hGBound10, hg⟩
  have hPowLe39 := const_mul_pow_le_pow2 (C := 4 * 10 ^ 5) hS (k := 6) (m := 30) (by norm_num) (by norm_num)
  have hA : (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) ≤ S * (2 * S ^ 4) := by
    rw [hSumSCubeEq]
    exact mul_le_mul hs (by linarith) (by positivity) hS0
  have hmul : 2 * 10 ^ 5 * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) * Real.log G ≤ 2 * 10 ^ 5 * (S * (2 * S ^ 4)) * S := by
    have : 2 * 10 ^ 5 * (s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1) = 2 * 10 ^ 5 * ((s.card : ℝ) * (∑ _i ∈ s, S ^ 3 + 1)) := by
      ring
    rw [this]
    exact mul_le_mul (by linarith) hDeltaSmall3 hLogNonneg (by positivity)
  have hRingEq3 : 2 * 10 ^ 5 * (S * (2 * S ^ 4)) * S = 4 * 10 ^ 5 * S ^ 6 := by ring
  linarith
end ZeroEstimates
