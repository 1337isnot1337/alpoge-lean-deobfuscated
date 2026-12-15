/- Reading edition
Develops weighted ℓ¹ norms on complex power series, splits coefficients by divisor
exponents, and iterates a half-contracting correction to obtain division by perturbed
monomials and a Weierstrass-type division.
-/

import Mathlib
import P.AdditionalResults.W.WeightedConvergentPowerSeriesToolkit
import P.AdditionalResults.W.WeightedNormAndAnalyticityBasics

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.B.WeightedDivision

open scoped NNReal ENNReal Topology
open Filter ModularFiniteness.B

noncomputable section

section Basic

variable {σ : Type} [Fintype σ]

theorem wt_add (ρ : σ → ℝ≥0) (a b : σ →₀ ℕ) : wt ρ (a + b) = wt ρ a * wt ρ b := by
  simp only [wt, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

theorem wt_ne_zero (ρ : σ → ℝ≥0) (hρ : radiiPos ρ) (a : σ →₀ ℕ) : wt ρ a ≠ 0 := by
  unfold wt
  rw [Finset.prod_ne_zero_iff]
  intro i _
  exact pow_ne_zero _ (ENNReal.coe_ne_zero.mpr (hρ i).ne')

theorem wt_ne_top (ρ : σ → ℝ≥0) (a : σ →₀ ℕ) : wt ρ a ≠ ⊤ := by
  unfold wt
  exact ENNReal.prod_ne_top (fun i _ => ENNReal.pow_ne_top ENNReal.coe_ne_top)

theorem coeff_mul_wt_le_norm (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β ≤ weightedNorm2 ρ f :=
  ENNReal.le_tsum (f := fun α => (‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α) β

theorem norm_neg4 (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ) : weightedNorm2 ρ (-f) = weightedNorm2 ρ f := by
  simp only [weightedNorm2, map_neg, nnnorm_neg]

theorem norm_finset_sum_le2 (hWeightInput4 : normSeminormProps) {ι : Type} (s : Finset ι) (ρ : σ → ℝ≥0)
    (F : ι → MvPowerSeries σ ℂ) : weightedNorm2 ρ (∑ i ∈ s, F i) ≤ ∑ i ∈ s, weightedNorm2 ρ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weightedNorm_zero2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((hWeightInput4 σ ρ _ _ 0).1).trans (add_le_add le_rfl ih)

end Basic

section Div

variable {σ J : Type} [Fintype σ] [Fintype J]

open Classical in
def selectionMatrix (α : J → σ →₀ ℕ) (β : σ →₀ ℕ) : Option J :=
  if h : ∃ j, α j ≤ β then some (Classical.choose h) else none

theorem le_of_select_eq_some (α : J → σ →₀ ℕ) {β : σ →₀ ℕ} {j : J} (h : selectionMatrix α β = some j) : α j ≤ β := by
  unfold selectionMatrix at h
  split_ifs at h with hh
  · rw [← Option.some.inj h]
    exact Classical.choose_spec hh

theorem not_le_of_select_eq_none (α : J → σ →₀ ℕ) {β : σ →₀ ℕ} (h : selectionMatrix α β = none) (j : J) : ¬ α j ≤ β := by
  intro hj
  unfold selectionMatrix at h
  rw [dif_pos ⟨j, hj⟩] at h
  exact Option.some_ne_none _ h

open Classical in
def selectedQuotient (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun γ => if selectionMatrix α (γ + α j) = some j then MvPowerSeries.coeff (γ + α j) f else 0

open Classical in
def divisionRemainder (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun β => if selectionMatrix α β = none then MvPowerSeries.coeff β f else 0

open Classical in
theorem coeff_quotientPart (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) (γ : σ →₀ ℕ) :
    MvPowerSeries.coeff γ (selectedQuotient α j f) =
      if selectionMatrix α (γ + α j) = some j then MvPowerSeries.coeff (γ + α j) f else 0 := rfl

open Classical in
theorem coeff_remainderPart (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (divisionRemainder α f) = if selectionMatrix α β = none then MvPowerSeries.coeff β f else 0 := rfl

open Classical in
theorem coeff_quotientPart_mul_monomial (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (selectedQuotient α j f * MvPowerSeries.monomial (α j) 1) =
      if selectionMatrix α β = some j then MvPowerSeries.coeff β f else 0 := by
  rw [MvPowerSeries.coeff_mul_monomial, mul_one]
  by_cases hle : α j ≤ β
  · rw [if_pos hle, coeff_quotientPart, tsub_add_cancel_of_le hle]
  · rw [if_neg hle]
    by_cases hs : selectionMatrix α β = some j
    · exact absurd (le_of_select_eq_some α hs) hle
    · rw [if_neg hs]

theorem eq_sum_quotient_mul_monomial_add_remainder (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    f = ∑ j, selectedQuotient α j f * MvPowerSeries.monomial (α j) 1 + divisionRemainder α f := by
  ext β
  rw [map_add, map_sum]
  simp only [coeff_quotientPart_mul_monomial, coeff_remainderPart]
  cases h : selectionMatrix α β with
  | none => simp
  | some someIdx2 =>
    rw [Finset.sum_eq_single someIdx2 (fun j _ hj => if_neg (fun e => hj (Option.some.inj e).symm))
      (fun h => absurd (Finset.mem_univ someIdx2) h), if_pos rfl, if_neg (Option.some_ne_none someIdx2),
      add_zero]

open Classical in
theorem norm_quotientPart_mul_wt_eq_tsum (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ) (j : J) (f : MvPowerSeries σ ℂ) :
    weightedNorm2 ρ (selectedQuotient α j f) * wt ρ (α j) =
      ∑' β, if selectionMatrix α β = some j then (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β else 0 := by
  have hinj : Function.Injective (fun γ : σ →₀ ℕ => γ + α j) := add_left_injective (α j)
  have hsupp : Function.support (fun β => if selectionMatrix α β = some j then
      (‖MvPowerSeries.coeff β f‖₊ : ℝ≥0∞) * wt ρ β else 0) ⊆
      Set.range (fun γ : σ →₀ ℕ => γ + α j) := by
    intro β hβ
    rw [Function.mem_support] at hβ
    by_cases hs : selectionMatrix α β = some j
    · exact ⟨β - α j, tsub_add_cancel_of_le (le_of_select_eq_some α hs)⟩
    · exact absurd (if_neg hs) hβ
  unfold weightedNorm2
  rw [← ENNReal.tsum_mul_right, ← hinj.tsum_eq hsupp]
  congr 1
  funext γ
  rw [coeff_quotientPart]
  by_cases hs : selectionMatrix α (γ + α j) = some j
  · rw [if_pos hs, if_pos hs, wt_add, mul_assoc]
  · rw [if_neg hs, if_neg hs]
    simp

theorem sum_norm_quotientPart_mul_wt_le (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ) (f : MvPowerSeries σ ℂ) :
    ∑ j, weightedNorm2 ρ (selectedQuotient α j f) * wt ρ (α j) ≤ weightedNorm2 ρ f := by
  simp only [norm_quotientPart_mul_wt_eq_tsum]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  unfold weightedNorm2
  refine ENNReal.tsum_le_tsum fun β => ?_
  cases h : selectionMatrix α β with
  | none => simp
  | some someIdx2 =>
    rw [Finset.sum_eq_single someIdx2 (fun j _ hj => if_neg (fun e => hj (Option.some.inj e).symm))
      (fun h => absurd (Finset.mem_univ someIdx2) h), if_pos rfl]

def isBoundedDatum (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries σ ℂ :=
  ∑ j, selectedQuotient α j f * u j

theorem norm_perturbation_le_half (hWeightInput4 : normSeminormProps) (h1b : normSubmultiplicative) (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ)
    (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, weightedNorm2 ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) : weightedNorm2 ρ (isBoundedDatum α u f) ≤ weightedNorm2 ρ f / 2 := by
  unfold isBoundedDatum
  calc weightedNorm2 ρ (∑ j, selectedQuotient α j f * u j) ≤ ∑ j, weightedNorm2 ρ (selectedQuotient α j f * u j) := norm_finset_sum_le2 hWeightInput4 _ _ _
    _ ≤ ∑ j, weightedNorm2 ρ (selectedQuotient α j f) * (wt ρ (α j) / 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (h1b σ ρ _ _).trans (by gcongr; exact hu j)
    _ = (∑ j, weightedNorm2 ρ (selectedQuotient α j f) * wt ρ (α j)) / 2 := by
        simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ ≤ weightedNorm2 ρ f / 2 := ENNReal.div_le_div_right (sum_norm_quotientPart_mul_wt_le ρ α f) 2

noncomputable def correctionIterate (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    ℕ → MvPowerSeries σ ℂ
  | 0 => f
  | n + 1 => -isBoundedDatum α u (correctionIterate α u f n)

theorem correctionIterate_zero (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) :
    correctionIterate α u f 0 = f := rfl

theorem correctionIterate_succ (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (f : MvPowerSeries σ ℂ) (n : ℕ) :
    correctionIterate α u f (n + 1) = -isBoundedDatum α u (correctionIterate α u f n) := rfl

theorem norm_correctionIterate_le_geometric (hWeightInput4 : normSeminormProps) (h1b : normSubmultiplicative) (ρ : σ → ℝ≥0) (α : J → σ →₀ ℕ)
    (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, weightedNorm2 ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) (n : ℕ) : weightedNorm2 ρ (correctionIterate α u f n) ≤ 2⁻¹ ^ n * weightedNorm2 ρ f := by
  induction n with
  | zero => rw [correctionIterate_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [correctionIterate_succ, norm_neg4]
    calc weightedNorm2 ρ (isBoundedDatum α u (correctionIterate α u f n)) ≤ weightedNorm2 ρ (correctionIterate α u f n) / 2 :=
          norm_perturbation_le_half hWeightInput4 h1b ρ α u hu _
      _ ≤ (2⁻¹ ^ n * weightedNorm2 ρ f) / 2 := ENNReal.div_le_div_right ih 2
      _ = 2⁻¹ ^ (n + 1) * weightedNorm2 ρ f := by rw [pow_succ, div_eq_mul_inv]; ring

theorem summable_coeff_correctionIterate (hWeightInput4 : normSeminormProps) (h1b : normSubmultiplicative) (ρ : σ → ℝ≥0) (hρ : radiiPos ρ)
    (α : J → σ →₀ ℕ) (u : J → MvPowerSeries σ ℂ) (hu : ∀ j, weightedNorm2 ρ (u j) ≤ wt ρ (α j) / 2)
    (f : MvPowerSeries σ ℂ) (hf : weightedNorm2 ρ f < ⊤) (β : σ →₀ ℕ) :
    Summable (fun i => MvPowerSeries.coeff β (correctionIterate α u f i)) := by
  have hb : ∀ i, (‖MvPowerSeries.coeff β (correctionIterate α u f i)‖₊ : ℝ≥0∞) ≤
      2⁻¹ ^ i * (weightedNorm2 ρ f * (wt ρ β)⁻¹) := by
    intro i
    rw [← mul_assoc, ← div_eq_mul_inv,
      ENNReal.le_div_iff_mul_le (Or.inl (wt_ne_zero ρ hρ β)) (Or.inl (wt_ne_top ρ β))]
    exact (coeff_mul_wt_le_norm ρ _ β).trans (norm_correctionIterate_le_geometric hWeightInput4 h1b ρ α u hu f i)
  have hs : ∑' i, (‖MvPowerSeries.coeff β (correctionIterate α u f i)‖₊ : ℝ≥0∞) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
    exact ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top hf.ne (ENNReal.inv_ne_top.mpr (wt_ne_zero ρ hρ β)))
  exact Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.mp hs)

theorem summable_ite_const {ι : Type} (p : Prop) [Decidable p] (c : ι → ℂ) (hc : Summable c) :
    Summable (fun i => if p then c i else 0) := by
  by_cases hp : p
  · simpa [hp] using hc
  · simp [hp]

def tsumCoeff (G : ℕ → MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun β => ∑' i, MvPowerSeries.coeff β (G i)

theorem coeff_seriesSum (G : ℕ → MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (tsumCoeff G) = ∑' i, MvPowerSeries.coeff β (G i) := rfl

theorem norm_seriesSum_le_tsum (ρ : σ → ℝ≥0) (G : ℕ → MvPowerSeries σ ℂ) :
    weightedNorm2 ρ (tsumCoeff G) ≤ ∑' i, weightedNorm2 ρ (G i) := by
  unfold weightedNorm2
  calc ∑' β, (‖MvPowerSeries.coeff β (tsumCoeff G)‖₊ : ℝ≥0∞) * wt ρ β
      ≤ ∑' β, ∑' i, (‖MvPowerSeries.coeff β (G i)‖₊ : ℝ≥0∞) * wt ρ β := by
        refine ENNReal.tsum_le_tsum fun β => ?_
        rw [ENNReal.tsum_mul_right, coeff_seriesSum]
        gcongr
        exact enorm_tsum_le_tsum_enorm (f := fun i => MvPowerSeries.coeff β (G i))
    _ = _ := ENNReal.tsum_comm

theorem coeff_seriesSum_mul (G : ℕ → MvPowerSeries σ ℂ) (v : MvPowerSeries σ ℂ)
    (hG : ∀ γ, Summable (fun i => MvPowerSeries.coeff γ (G i))) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (tsumCoeff G * v) = ∑' i, MvPowerSeries.coeff β (G i * v) := by
  classical
  simp only [MvPowerSeries.coeff_mul, coeff_seriesSum]
  have hs : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal β, Summable (fun i =>
      MvPowerSeries.coeff p.1 (G i) * MvPowerSeries.coeff p.2 v) :=
    fun p _ => Summable.mul_right _ (hG p.1)
  rw [Summable.tsum_finsetSum hs]
  exact Finset.sum_congr rfl fun p _ => tsum_mul_right.symm

theorem coeff_seriesSum_mul_monomial (G : ℕ → MvPowerSeries σ ℂ) (a : σ →₀ ℕ) (β : σ →₀ ℕ) :
    MvPowerSeries.coeff β (tsumCoeff G * MvPowerSeries.monomial a 1) =
      ∑' i, MvPowerSeries.coeff β (G i * MvPowerSeries.monomial a 1) := by
  by_cases h : a ≤ β
  · simp only [MvPowerSeries.coeff_mul_monomial, h, if_true, mul_one, coeff_seriesSum]
  · simp only [MvPowerSeries.coeff_mul_monomial, h, if_false, tsum_zero]

end Div

theorem perturbed_division_of_norm_axioms (hWeightInput4 : normSeminormProps) (h1b : normSubmultiplicative) : SubstitutionDerivativeSystem := by
  intro σ J _ _ ρ hρ α u hu f hf
  classical
  have sc : ∀ γ, Summable (fun i => MvPowerSeries.coeff γ (correctionIterate α u f i)) :=
    fun γ => summable_coeff_correctionIterate hWeightInput4 h1b ρ hρ α u hu f hf γ
  have sQ : ∀ j γ, Summable (fun i => MvPowerSeries.coeff γ (selectedQuotient α j (correctionIterate α u f i))) := by
    intro j γ
    simp only [coeff_quotientPart]
    exact summable_ite_const _ _ (sc _)
  refine ⟨fun j => tsumCoeff (fun i => selectedQuotient α j (correctionIterate α u f i)), tsumCoeff (fun i => divisionRemainder α (correctionIterate α u f i)), ?_, ?_, ?_⟩
  · ext β
    obtain ⟨A, hA⟩ : ∃ A : ℕ → J → ℂ, A = fun i j =>
        MvPowerSeries.coeff β (selectedQuotient α j (correctionIterate α u f i) * MvPowerSeries.monomial (α j) 1) := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : ℕ → J → ℂ, B = fun i j =>
        MvPowerSeries.coeff β (selectedQuotient α j (correctionIterate α u f i) * u j) := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R : ℕ → ℂ, R = fun i => MvPowerSeries.coeff β (divisionRemainder α (correctionIterate α u f i)) :=
      ⟨_, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, c = fun i => MvPowerSeries.coeff β (correctionIterate α u f i) := ⟨_, rfl⟩
    have e1 : ∀ i, c i = ∑ j, A i j + R i := by
      intro i
      have := congrArg (MvPowerSeries.coeff β) (eq_sum_quotient_mul_monomial_add_remainder α (correctionIterate α u f i))
      rw [map_add, map_sum] at this
      simpa only [hA, hR, hc] using this
    have e2 : ∀ i, c (i + 1) = - ∑ j, B i j := by
      intro i
      rw [hc, hB]
      show MvPowerSeries.coeff β (correctionIterate α u f (i + 1)) = _
      rw [correctionIterate_succ, isBoundedDatum, map_neg, map_sum]
    have hSummableA : ∀ j, Summable (fun i => A i j) := by
      intro j
      simp only [hA, coeff_quotientPart_mul_monomial]
      exact summable_ite_const _ _ (sc β)
    have hSummableB : ∀ j, Summable (fun i => B i j) := by
      intro j
      simp only [hB, MvPowerSeries.coeff_mul]
      exact summable_sum fun p _ => Summable.mul_right _ (sQ j p.1)
    have hSummableR : Summable R := by
      simp only [hR, coeff_remainderPart]
      exact summable_ite_const _ _ (sc β)
    have hSummableC : Summable c := by rw [hc]; exact sc β
    have hCoeffVertexMul : ∀ j, MvPowerSeries.coeff β (tsumCoeff (fun i => selectedQuotient α j (correctionIterate α u f i)) *
        MvPowerSeries.monomial (α j) 1) = ∑' i, A i j := by
      intro j
      rw [hA]
      exact coeff_seriesSum_mul_monomial _ _ β
    have hCoeffVertexMulU : ∀ j, MvPowerSeries.coeff β (tsumCoeff (fun i => selectedQuotient α j (correctionIterate α u f i)) * u j) =
        ∑' i, B i j := by
      intro j
      rw [hB]
      exact coeff_seriesSum_mul _ (u j) (sQ j) β
    have hCoeffEqTsumR : MvPowerSeries.coeff β (tsumCoeff (fun i => divisionRemainder α (correctionIterate α u f i))) = ∑' i, R i := by
      rw [hR, coeff_seriesSum]
    have hCoeffFEqCZero : MvPowerSeries.coeff β f = c 0 := by simp only [hc, correctionIterate_zero]
    rw [map_add, map_sum, hCoeffFEqCZero, hCoeffEqTsumR]
    simp only [mul_add, map_add, hCoeffVertexMul, hCoeffVertexMulU]
    have hSumTsumA : ∑ j, ∑' i, A i j = ∑' i, ∑ j, A i j :=
      (Summable.tsum_finsetSum fun j _ => hSummableA j).symm
    have hSumTsumB : ∑ j, ∑' i, B i j = ∑' i, ∑ j, B i j :=
      (Summable.tsum_finsetSum fun j _ => hSummableB j).symm
    have hBc : ∑' i, ∑ j, B i j = - ∑' i, c (i + 1) := by
      rw [← tsum_neg]
      congr 1
      funext i
      rw [e2 i, neg_neg]
    have hTsumAAddREqC : ∑' i, ∑ j, A i j + ∑' i, R i = ∑' i, c i := by
      rw [← Summable.tsum_add (summable_sum fun j _ => hSummableA j) hSummableR]
      congr 1
      funext i
      rw [e1 i]
    rw [Finset.sum_add_distrib, hSumTsumA, hSumTsumB, hBc, add_right_comm, hTsumAAddREqC, hSummableC.tsum_eq_zero_add]
    ring
  · calc ∑ j, weightedNorm2 ρ (tsumCoeff (fun i => selectedQuotient α j (correctionIterate α u f i))) * wt ρ (α j)
        ≤ ∑ j, (∑' i, weightedNorm2 ρ (selectedQuotient α j (correctionIterate α u f i))) * wt ρ (α j) :=
          Finset.sum_le_sum fun j _ => by gcongr; exact norm_seriesSum_le_tsum ρ _
      _ = ∑' i, ∑ j, weightedNorm2 ρ (selectedQuotient α j (correctionIterate α u f i)) * wt ρ (α j) := by
          rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
          exact Finset.sum_congr rfl fun j _ => ENNReal.tsum_mul_right.symm
      _ ≤ ∑' i, weightedNorm2 ρ (correctionIterate α u f i) :=
          ENNReal.tsum_le_tsum fun i => sum_norm_quotientPart_mul_wt_le ρ α (correctionIterate α u f i)
      _ ≤ ∑' i, 2⁻¹ ^ i * weightedNorm2 ρ f :=
          ENNReal.tsum_le_tsum fun i => norm_correctionIterate_le_geometric hWeightInput4 h1b ρ α u hu f i
      _ = 2 * weightedNorm2 ρ f := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]
  · intro β hβ j hj
    apply hβ
    have hs : selectionMatrix α β ≠ none := fun h => not_le_of_select_eq_none α h j hj
    rw [coeff_seriesSum]
    simp only [coeff_remainderPart, hs, if_false, tsum_zero]

section Weights

variable {σ : Type} [Fintype σ]

theorem prod_min_one_le (ρ : σ → ℝ≥0) (i : σ) : ∏ k, min 1 (ρ k) ≤ ρ i := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  calc min 1 (ρ i) * ∏ k ∈ Finset.univ.erase i, min 1 (ρ k) ≤ min 1 (ρ i) * 1 := by
        gcongr
        exact Finset.prod_le_one₀ (fun _ _ => zero_le) fun _ _ => min_le_left _ _
    _ ≤ ρ i := by rw [mul_one]; exact min_le_right _ _

theorem prod_min_one_pos (ρ : σ → ℝ≥0) (hρ : radiiPos ρ) : 0 < ∏ k, min 1 (ρ k) :=
  Finset.prod_pos fun k _ => lt_min one_pos (hρ k)

theorem prod_min_one_le_one (ρ : σ → ℝ≥0) : ∏ k, min 1 (ρ k) ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => zero_le) fun k _ => min_le_left _ _

theorem prod_scaled_weight_le (ω : σ → ℕ) (hω : ∀ i, 0 < ω i) (c t : ℝ≥0) (hc : c ≤ 1) (ht : t ≤ 1)
    (ρ : σ → ℝ≥0) (hLowerBound34 : ∀ i, c ≤ ρ i) (α : σ →₀ ℕ) (n : ℕ) (hn : n ≤ ∑ i, ω i * α i) :
    ∏ i, ((c * t) ^ ω i) ^ α i ≤ t ^ n * ∏ i, ρ i ^ α i := by
  have h1 : ∏ i, ((c * t) ^ ω i) ^ α i = (∏ i, c ^ (ω i * α i)) * t ^ (∑ i, ω i * α i) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul, mul_pow]
  rw [h1, mul_comm (t ^ n)]
  refine mul_le_mul' (Finset.prod_le_prod₀ (fun i _ => zero_le) fun i _ => ?_)
    (pow_le_pow_of_le_one (zero_le) ht hn)
  calc c ^ (ω i * α i) ≤ c ^ α i :=
        pow_le_pow_of_le_one (zero_le) hc (Nat.le_mul_of_pos_left _ (hω i))
    _ ≤ ρ i ^ α i := pow_le_pow_left₀ (zero_le) (hLowerBound34 i) _

end Weights

theorem weighted_radius_leading_monomial : leadingMonomialDominates := by
  intro σ _ ω hω g α₀ hg h1 hMinWeight2
  obtain ⟨ρ, hρ, hM⟩ := hg
  obtain ⟨c, hCEqProdMin⟩ : ∃ c : ℝ≥0, c = ∏ k, min 1 (ρ k) := ⟨_, rfl⟩
  have hc0 : 0 < c := hCEqProdMin ▸ prod_min_one_pos ρ hρ
  have hc1 : c ≤ 1 := hCEqProdMin ▸ prod_min_one_le_one ρ
  have hLowerBound34 : ∀ i, c ≤ ρ i := fun i => hCEqProdMin ▸ prod_min_one_le ρ i
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = ∑ i, ω i * α₀ i := ⟨_, rfl⟩
  obtain ⟨M, hBoundEqM⟩ : ∃ M : ℝ≥0, weightedNorm2 ρ g = M := ⟨_, (ENNReal.coe_toNNReal hM.ne).symm⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ≥0, m = min 1 (c ^ d / (2 * (M + 1))) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    exact lt_min one_pos (div_pos (pow_pos hc0 d) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT (mul_pos hc0 hm0)] with θ hθ
  obtain ⟨_, hThetaUpper⟩ := hθ
  obtain ⟨t, hTEqThetaDivC⟩ : ∃ t : ℝ≥0, t = θ / c := ⟨_, rfl⟩
  have hThetaFactor : θ = c * t := by rw [hTEqThetaDivC]; field_simp
  have hTLtM : t < m := by
    rw [hTEqThetaDivC, div_lt_iff₀ hc0, mul_comm]
    exact hThetaUpper
  have hTLeOne2 : t ≤ 1 := hTLtM.le.trans (hm ▸ min_le_left _ _)
  have htm : t ≤ c ^ d / (2 * (M + 1)) := hTLtM.le.trans (hm ▸ min_le_right _ _)
  have hTMulMLeHalfPow : t * M ≤ c ^ d / 2 := by
    calc t * M ≤ t * (M + 1) := by gcongr; exact le_self_add
      _ ≤ (c ^ d / (2 * (M + 1))) * (M + 1) := by gcongr
      _ = c ^ d / 2 := by field_simp
  have hN : t ^ (d + 1) * M ≤ (c * t) ^ d / 2 := by
    calc t ^ (d + 1) * M = t ^ d * (t * M) := by ring
      _ ≤ t ^ d * (c ^ d / 2) := by gcongr
      _ = (c * t) ^ d / 2 := by rw [mul_pow]; ring
  have hWeightEqProd : ∀ α : σ →₀ ℕ, wt (fun i => θ ^ ω i) α = ((∏ i, ((c * t) ^ ω i) ^ α i : ℝ≥0) : ℝ≥0∞) := by
    intro α
    unfold wt
    rw [hThetaFactor]
    push_cast
    rfl
  have hWeightedCoeffBound : ∀ α, (‖MvPowerSeries.coeff α (g - MvPowerSeries.monomial α₀ 1)‖₊ : ℝ≥0∞) *
      wt (fun i => θ ^ ω i) α ≤
      ((t ^ (d + 1) : ℝ≥0) : ℝ≥0∞) * ((‖MvPowerSeries.coeff α g‖₊ : ℝ≥0∞) * wt ρ α) := by
    intro α
    classical
    by_cases hα : α = α₀
    · subst hα
      simp [h1]
    · rw [map_sub, MvPowerSeries.coeff_monomial_ne hα, sub_zero]
      by_cases hg0 : MvPowerSeries.coeff α g = 0
      · simp [hg0]
      · have hn : d + 1 ≤ ∑ i, ω i * α i := hd ▸ hMinWeight2 α hα hg0
        have hk := prod_scaled_weight_le ω hω c t hc1 hTLeOne2 ρ hLowerBound34 α (d + 1) hn
        rw [mul_left_comm]
        gcongr
        rw [hWeightEqProd]
        unfold wt
        exact_mod_cast hk
  have hw0 : wt (fun i => θ ^ ω i) α₀ = (((c * t) ^ d : ℝ≥0) : ℝ≥0∞) := by
    rw [hWeightEqProd, hd, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.prod_congr rfl fun i _ => (pow_mul _ _ _).symm
  calc weightedNorm2 (fun i => θ ^ ω i) (g - MvPowerSeries.monomial α₀ 1)
      ≤ ∑' α, ((t ^ (d + 1) : ℝ≥0) : ℝ≥0∞) * ((‖MvPowerSeries.coeff α g‖₊ : ℝ≥0∞) * wt ρ α) :=
        ENNReal.tsum_le_tsum hWeightedCoeffBound
    _ = ((t ^ (d + 1) * M : ℝ≥0) : ℝ≥0∞) := by
        rw [ENNReal.tsum_mul_left]
        change _ * weightedNorm2 ρ g = _
        rw [hBoundEqM]
        push_cast
        rfl
    _ ≤ (((c * t) ^ d / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hN
    _ = wt (fun i => θ ^ ω i) α₀ / 2 := by
        rw [hw0, ENNReal.coe_div two_ne_zero]
        rfl

theorem weierstrass_division_of_axioms (hWeightInput4 : normSeminormProps) (hCompare11 : normMonotone) (h4 : SubstitutionDerivativeSystem) (hEstimate54 : leadingMonomialDominates) : weierstrassDivision := by
  intro Y _ P μ hP hPSpec hμ f hf
  classical
  obtain ⟨p, hp⟩ : ∃ p : ℂ, p = MvPowerSeries.coeff (Finsupp.single none μ) P := ⟨_, rfl⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : Option Y →₀ ℕ, α₀ = Finsupp.single none μ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : MvPowerSeries (Option Y) ℂ, g = p⁻¹ • P := ⟨_, rfl⟩
  obtain ⟨ω, hOmegaDef⟩ : ∃ ω : Option Y → ℕ, ω = fun o => Option.elim o 1 (fun _ => μ + 1) :=
    ⟨_, rfl⟩
  have hp0 : p ≠ 0 := hp ▸ hμ
  have hω : ∀ i, 0 < ω i := by
    intro i
    cases i <;> simp [hOmegaDef]
  have hGMem : g ∈ convergentSeries (Option Y) := by
    obtain ⟨ρ, hρ, h⟩ := hP
    refine ⟨ρ, hρ, ?_⟩
    rw [hg, ((hWeightInput4 (Option Y) ρ P P p⁻¹).2.1)]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top h
  have hg1 : MvPowerSeries.coeff α₀ g = 1 := by
    rw [hg, map_smul, smul_eq_mul, hα₀, ← hp]
    exact inv_mul_cancel₀ hp0
  have hOmegaNone : ω none = 1 := by rw [hOmegaDef]; rfl
  have hOmegaSome : ∀ y, ω (some y) = μ + 1 := by intro y; rw [hOmegaDef]; rfl
  have hMinWeight2 : ∀ α, α ≠ α₀ → MvPowerSeries.coeff α g ≠ 0 →
      ∑ i, ω i * α₀ i < ∑ i, ω i * α i := by
    intro α hAlphaSupport hα
    have hPα : MvPowerSeries.coeff α P ≠ 0 := by
      intro h
      apply hα
      rw [hg, map_smul, h, smul_zero]
    rw [Fintype.sum_option, Fintype.sum_option, hOmegaNone]
    simp only [hOmegaSome, hα₀, Finsupp.single_eq_same, Finsupp.single_apply, reduceCtorEq, if_false,
      mul_zero, Finset.sum_const_zero, add_zero, one_mul]
    by_contra hle
    rw [not_lt] at hle
    have hy : ∀ y, α (some y) = 0 := by
      intro y
      by_contra hy0
      have : μ + 1 ≤ ∑ y, (μ + 1) * α (some y) :=
        le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hy0))
          (Finset.single_le_sum (f := fun y => (μ + 1) * α (some y))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
      omega
    have hAlphaEqSingleNone : α = Finsupp.single none (α none) := by
      ext o
      cases o with
      | none => simp
      | some y => simp [hy y]
    have hne' : α none ≠ μ := by
      intro h
      apply hAlphaSupport
      rw [hAlphaEqSingleNone, h, hα₀]
    have hlt : α none < μ := by omega
    exact hPα (by rw [hAlphaEqSingleNone]; exact hPSpec _ hlt)
  obtain ⟨rhoBound, hRhoEval, hFSpec⟩ := hf
  have hRhoBound := prod_min_one_pos rhoBound hRhoEval
  have hEventuallyEval := hEstimate54 (Option Y) ω hω g α₀ hGMem hg1 hMinWeight2
  have hEventuallyThetaSmall : ∀ᶠ θ in 𝓝[>] (0 : ℝ≥0), θ ∈ Set.Ioo 0 (min 1 (∏ k, min 1 (rhoBound k))) :=
    Ioo_mem_nhdsGT (lt_min one_pos hRhoBound)
  obtain ⟨θ, hThetaEval6, hThetaPos, hThetaLtMin⟩ := (hEventuallyEval.and hEventuallyThetaSmall).exists
  have hThetaPowPos : radiiPos (fun i => θ ^ ω i) := fun i => pow_pos hThetaPos _
  have hThetaPowLeRho : ∀ i, θ ^ ω i ≤ rhoBound i := by
    intro i
    calc θ ^ ω i ≤ θ := pow_le_of_le_one (zero_le) (hThetaLtMin.le.trans (min_le_left _ _))
          (hω i).ne'
      _ ≤ ∏ k, min 1 (rhoBound k) := hThetaLtMin.le.trans (min_le_right _ _)
      _ ≤ rhoBound i := prod_min_one_le rhoBound i
  have hfB : f ∈ boundedSeries (fun i => θ ^ ω i) :=
    lt_of_le_of_lt (hCompare11 (Option Y) _ rhoBound hThetaPowLeRho f) hFSpec
  obtain ⟨h, r, hfe, hRemainderSpec, hsupp⟩ := h4 (Option Y) Unit (fun i => θ ^ ω i) hThetaPowPos (fun _ => α₀)
    (fun _ => g - MvPowerSeries.monomial α₀ 1) (fun _ => hThetaEval6) f hfB
  refine ⟨p⁻¹ • h (), ?_, ?_⟩
  · refine ⟨fun i => θ ^ ω i, hThetaPowPos, ?_⟩
    rw [((hWeightInput4 (Option Y) _ (h ()) (h ()) p⁻¹).2.1)]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    have hb1 : weightedNorm2 (fun i => θ ^ ω i) (h ()) * wt (fun i => θ ^ ω i) α₀ ≤
        2 * weightedNorm2 (fun i => θ ^ ω i) f := by
      simpa using hRemainderSpec
    have hb2 : weightedNorm2 (fun i => θ ^ ω i) (h ()) * wt (fun i => θ ^ ω i) α₀ < ⊤ :=
      lt_of_le_of_lt hb1 (ENNReal.mul_lt_top (by norm_num) hfB)
    exact ENNReal.lt_top_of_mul_ne_top_left hb2.ne (wt_ne_zero _ hThetaPowPos α₀)
  · intro α hα
    have hr : f - p⁻¹ • h () * P = r := by
      have e : f = h () * g + r := by
        rw [hfe]
        simp
      rw [e, hg, mul_smul_comm, smul_mul_assoc]
      abel
    rw [hr]
    by_contra hAlphaSupport
    exact hsupp α hAlphaSupport () (by rw [hα₀]; exact Finsupp.single_le_iff.mpr hα)

theorem perturbed_division : SubstitutionDerivativeSystem :=
  perturbed_division_of_norm_axioms ModularFiniteness.B.ConvergentSeriesBasics.norm_seminorm_props ModularFiniteness.B.ConvergentSeriesBasics.norm_submultiplicative

theorem weierstrass_division : weierstrassDivision :=
  weierstrass_division_of_axioms ModularFiniteness.B.ConvergentSeriesBasics.norm_seminorm_props ModularFiniteness.B.ConvergentSeriesBasics.norm_monotone perturbed_division weighted_radius_leading_monomial

end

end ModularFiniteness.B.WeightedDivision
