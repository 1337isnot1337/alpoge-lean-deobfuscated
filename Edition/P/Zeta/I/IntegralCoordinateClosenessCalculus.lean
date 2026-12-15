/- Reading edition
Develops scaling, moving, contraction and iterated contraction rules for closeness of a
rational point to local points, and derives such closeness from weighted approximation
hypotheses over integral or integer inputs.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.ZeroEstimates.S.ShiftChainRationalApproximationLift
public import P.ZeroEstimates.L.LocalExpansionTransferLemmas
public import P.Zeta.R.RenamingNormAndContractionBudget

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem HasWeightedReductionApproximation.smul {w : Setup2 L} {ω : PrimeWeights2} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : HasWeightedReductionApproximation w ω y x e δ) {c : ℝ≥0} (hc : 1 ≤ c) :
    HasWeightedReductionApproximation w ω (c • y) (fun P => c • x P) (c * e) (c * δ) := by
  obtain ⟨g, hg0, hSumLe23, hm⟩ := h
  have hm' := hm
  unfold PrimeWeights2.ForMostGoodPrimes at hm'
  have hδ : 0 ≤ δ := le_trans (Finset.sum_nonneg fun P _ => ω.nonneg P) hm'
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨fun P => c * g P, fun P => mul_nonneg hc0 (hg0 P), ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (c * g P) = c * ∑ P ∈ ω.S, ω.w P * g P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left hSumLe23 hc0
  · refine PrimeWeights2.ForMostGoodPrimes.mono ω hm (by nlinarith) fun P _ hP => ?_
    show dist (w.reduce2 P (c • y)) (c • x P) ≤ c * g P + c * δ
    rw [w.reduction_smul3 P c y, MetricCone.dist_smul_smul]
    have := mul_le_mul_of_nonneg_left hP hc0
    linarith

theorem HasWeightedReductionApproximation.smul_of_le_one2 {w : Setup2 L} {ω : PrimeWeights2} {y : w.W.M.F} {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : HasWeightedReductionApproximation w ω y x e δ) (hδ : 0 ≤ δ) {c : ℝ≥0} (hc : c ≤ 1) :
    HasWeightedReductionApproximation w ω (c • y) (fun P => c • x P) (c * e) δ := by
  obtain ⟨g, hg0, hSumLe23, hm⟩ := h
  have hc1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  refine ⟨fun P => c * g P, fun P => mul_nonneg hc0 (hg0 P), ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (c * g P) = c * ∑ P ∈ ω.S, ω.w P * g P := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left hSumLe23 hc0
  · refine PrimeWeights2.ForMostGoodPrimes.mono ω hm le_rfl fun P _ hP => ?_
    show dist (w.reduce2 P (c • y)) (c • x P) ≤ c * g P + δ
    rw [w.reduction_smul3 P c y, MetricCone.dist_smul_smul]
    have h1 := mul_le_mul_of_nonneg_left hP hc0
    have h2 : (c : ℝ) * δ ≤ δ := mul_le_of_le_one_left hδ hc1
    linarith

theorem HasWeightedReductionApproximation.move {w : Setup2 L} {ω : PrimeWeights2} {y : w.W.M.F} {x x' : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ η : ℝ} (h : HasWeightedReductionApproximation w ω y x e δ) (hη : 0 ≤ η) (hx : ∀ P ∈ ω.S, dist (x P) (x' P) ≤ η) :
    HasWeightedReductionApproximation w ω y x' (e + η) δ := by
  obtain ⟨g, hg0, hSumLe23, hm⟩ := h
  refine ⟨fun P => g P + η, fun P => add_nonneg (hg0 P) hη, ?_, ?_⟩
  · have e1 : ∑ P ∈ ω.S, ω.w P * (g P + η) = ∑ P ∈ ω.S, ω.w P * g P + η := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ω.weightSum3, one_mul]
    rw [e1]
    linarith
  · refine PrimeWeights2.ForMostGoodPrimes.mono ω hm le_rfl fun P hP hd => ?_
    show dist (w.reduce2 P y) (x' P) ≤ g P + η + δ
    have h1 := dist_triangle (w.reduce2 P y) (x P) (x' P)
    have h2 := hx P hP
    have h3 : dist (w.reduce2 P y) (x P) ≤ g P + δ := hd
    linarith

theorem HasWeightedReductionApproximation.addScaledSignedDigits {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 7) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : HasWeightedReductionApproximation w ω y x e δ) (step7 : SignedDigitExpansion) (hTopNormSq2 : norm2 (step7.top w.W) ^ 2 ≤ S ^ 2) {ϱ : ℝ≥0}
    (hGammaLe10 : (ϱ : ℝ) ≤ S) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + S ^ 4) (B + S ^ 30) ∧
      HasWeightedReductionApproximation w ω y' (fun P => ZetaTheory.GridApproximation.addScaledSignedDigits (w.A.res P) step7 ϱ (x P)) e (δ + S⁻¹ ^ 12) := by
  exact exists_rational_contract_close hreg hy hR hB h step7 hTopNormSq2 hGammaLe10

theorem HasWeightedReductionApproximation.foldr_contract {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {y : w.W.M.F}
    {R B : ℝ} (hy : w.IsRat y R B) (hR : R ≤ S ^ 6) (hB : B ≤ G) {x : ∀ P : Nat.Primes, (w.A.res P).M.F}
    {e δ : ℝ} (h : HasWeightedReductionApproximation w ω y x e δ) (l : List (SignedDigitExpansion × ℝ≥0)) (hl : (l.length : ℝ) ≤ S)
    (hTopNormSq2 : ∀ b ∈ l, norm2 (b.1.top w.W) ^ 2 ≤ S ^ 2 ∧ (b.2 : ℝ) ≤ S)
    (hBudget2 : B + l.length * S ^ 30 ≤ G) :
    ∃ y' : w.W.M.F, w.IsRat y' (R + l.length * S ^ 4) (B + l.length * S ^ 30) ∧
      HasWeightedReductionApproximation w ω y' (fun P => l.foldr (fun b z => ZetaTheory.GridApproximation.addScaledSignedDigits (w.A.res P) b.1 b.2 z) (x P)) e
        (δ + l.length * S⁻¹ ^ 12) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  induction l with
  | nil =>
    refine ⟨y, ?_, ?_⟩
    · simpa using hy
    · simpa using h
  | cons b l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl hBudget2 ⊢
    have hLenNonneg : (0 : ℝ) ≤ l.length := Nat.cast_nonneg _
    have hSPowNonneg : (0 : ℝ) ≤ S ^ 30 := by positivity
    have e0 : ((l.length : ℝ) + 1) * S ^ 30 = l.length * S ^ 30 + S ^ 30 := by ring
    obtain ⟨y1, hy1, hc1⟩ := ih (by linarith) (fun c hc => hTopNormSq2 c (List.mem_cons_of_mem b hc)) (by linarith)
    have hR1 : R + l.length * S ^ 4 ≤ S ^ 7 := by
      have h5 := mul_le_mul_of_nonneg_right (by linarith : (l.length : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 4)
      have hMulPow : S * S ^ 4 = S ^ 5 := by ring
      have hPowMono : S ^ 5 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
      have hTwoMulLe := mul_le_mul_of_nonneg_right (by linarith [hreg.1.1] : (2 : ℝ) ≤ S) (by positivity : (0 : ℝ) ≤ S ^ 6)
      have hMulPowSeven : S * S ^ 6 = S ^ 7 := by ring
      linarith
    obtain ⟨y2, hy2, hc2⟩ := exists_rational_contract_close hreg hy1 hR1 (by linarith) hc1 b.1 (hTopNormSq2 b List.mem_cons_self).1
      (hTopNormSq2 b List.mem_cons_self).2
    refine ⟨y2, hy2.mono (le_of_eq (by ring)) (le_of_eq (by ring)), ?_⟩
    have hSplit : δ + ((l.length : ℝ) + 1) * S⁻¹ ^ 12 = δ + l.length * S⁻¹ ^ 12 + S⁻¹ ^ 12 := by ring
    rw [hSplit]
    exact hc2

theorem exists_rational_close_of_weightedApprox {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → 𝓞 L} {B e : ℝ} (h : w.HasWeightedApprox ω S n a V B e) :
    ∃ y : w.W.M.F, w.IsRat y (S ^ 3) B ∧
      ∀ E : (P : Nat.Primes) → σ → SampleDomain → ZMod ((P : ℕ) ^ n), (∀ P ∈ ω.S, w.Bounds5 P n (tau2 S) (E P) V) →
        HasWeightedReductionApproximation w ω y (fun P => w.toBase5.coneSum2 P n (a P) (E P)) e 0 := by
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hd⟩ := h
  refine ⟨y, hy, fun E hE => ⟨f, hErrorNonneg19, hfe, PrimeWeights2.for_most_good_primes_of_forall_mem ω fun P hP => ?_⟩⟩
  show dist (w.reduce2 P y) (w.toBase5.coneSum2 P n (a P) (E P)) ≤ f P + 0
  rw [add_zero]
  exact hd P hP (E P) (hE P hP)

private theorem reduce_extendedDerivation_eq (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (y : w.A.M.F) :
    w.reduce2 P (Ext.TransferLemmas2.extFiltration w.toExt y) = w.A.restrictValue P y := by
  rw [w.prime_reduction_eq_reduce_filtration hP]
  apply Filtration2.ext
  funext a
  simp only [LocalExpansionData.restrictValue, ReductionData6.restrictValue, Filtration2.step_map, Ext.TransferLemmas2.extFiltration, ArithmeticModel.step_reduce]
  rw [w.reduce_eq_proj_reduce, w.primeEmbedSpec (w.primePoint P hP).1.P (w.primePoint P hP).2 (w.primePoint P hP).1.ι]
  rfl

theorem exists_rational_close_of_integerApprox {w : Setup2 L} {ω : PrimeWeights2} (hω : w.Support2 ω) {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → ℤ} {B e : ℝ}
    (h : w.toBase5.HasWeightedApprox ω S n a V B e) :
    ∃ y : w.W.M.F, w.IsRat y (S ^ 3) B ∧
      ∀ E : (P : Nat.Primes) → σ → SampleDomain → ZMod ((P : ℕ) ^ n), (∀ P ∈ ω.S, ZeroEstimates.Bounds5 (tau2 S) (E P) V) →
        HasWeightedReductionApproximation w ω y (fun P => w.toBase5.coneSum2 P n (a P) (E P)) e 0 := by
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hd⟩ := h
  refine ⟨Ext.TransferLemmas2.extFiltration w.toExt y, ⟨Ext.TransferLemmas2.is_finite_basic_ext_filtration w.toExt hy.fin, ?_, ?_, ?_⟩,
    fun E hE => ⟨f, hErrorNonneg19, hfe, PrimeWeights2.for_most_good_primes_of_forall_mem ω fun P hP => ?_⟩⟩
  · rw [← hy.mean]
    exact Filtration2.degree_map2 (w.ext Unit) (fun U => Ext.TransferLemmas2.dim_ext w.toExt U)
      (Ext.TransferLemmas2.ext_top2 w.toExt) y
  · exact (PrimeCoordinates.map_preserves_bounds_and_grid (w.ext Unit) (fun U => Ext.TransferLemmas2.dim_ext w.toExt U)
      (Ext.TransferLemmas2.ext_top2 w.toExt) (δ := 0)).1 hy.range
  · rw [Ext.TransferLemmas2.height_extendedDerivation w.toExt hy.fin]
    exact hy.ht
  · show dist (w.reduce2 P (Ext.TransferLemmas2.extFiltration w.toExt y)) (w.toBase5.coneSum2 P n (a P) (E P)) ≤ f P + 0
    rw [add_zero]
    convert hd P hP (E P) (hE P hP) using 2
    congr 1
    exact reduce_extendedDerivation_eq w (hω hP) y

end ZetaTheory.GridApproximation
