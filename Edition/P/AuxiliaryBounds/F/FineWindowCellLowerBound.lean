/- Reading edition
Under fine window partitions of interlacing decreasing profiles, bounds the log inner
product of a cut weight below by cell pairings with infimal weights, up to explicit
δ-dependent errors.
-/

module
public import P.AuxiliaryBounds.C.ConeFiltrationFromWindowPartition

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.WindowPartition
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem cell_pairing_lower_bound (hW : StandardWindowConventions) (hA : IsDecreasingProfile n A) (hC : IsDecreasingProfile n C)
    (hAC : ∀ m, ∀ μ ∈ admissibleInterval p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {boundA : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ boundA)
    {J : Type} [Fintype J] {ρ : J → ℕ → ℝ → ℝ≥0}
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ admissibleInterval p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ} (hDeltaNonneg10 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : isFineWindowPartition p δ' (windowProfileFamily p n A C ρ) U) {m : ℕ} (hm : m < n) (j : J) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hkAux4 : ε ≤ 1) :
    (1 - 4 * n * ε) * weightInner p (ZeroEstimates.cut2 p (ρ j m)) (ZeroEstimates.cut2 p (A m - C m)) ≤
      ∑ i, (cellSlope n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * weightMass p (indicatorWeight (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) +
        δ' * (((1 + 4 * n) * (p ^ 2 + boundA * p) + (2 * n + 3) * boundA * p ^ 2) * (logMeasure p).real Set.univ) := by
  classical
  obtain ⟨hMeasSet, hUAux, hUc, -, hSpanEq⟩ := hU
  have hWindowEq : admissibleInterval p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hWindowMeasurable : MeasurableSet (admissibleInterval p) := by rw [hWindowEq]; exact measurableSet_Ioo
  have hUI : ∀ i, U i ⊆ admissibleInterval p := fun i => (Set.subset_iUnion U i).trans hUc.le
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hBoundNonneg : (0 : ℝ) ≤ boundA := boundA.2
  set w : ι → ℝ := fun i => (cellSlope n U A C m i : ℝ) with hw
  set r : ι → ℝ := fun i => ((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) with hr
  set s : ℝ → ℝ := fun μ => ∑ i, w i * (r i * (indicatorWeight (U i) μ : ℝ)) with hs
  set f : ℝ → ℝ := fun μ => (ZeroEstimates.cut2 p (ρ j m) μ : ℝ) * (ZeroEstimates.cut2 p (A m - C m) μ : ℝ) with hf
  have hw0 : ∀ i, 0 ≤ w i := fun i => NNReal.coe_nonneg _
  have hr0 : ∀ i, 0 ≤ r i := fun i => NNReal.coe_nonneg _
  have hPointwiseBounds : ∀ μ, 0 ≤ s μ ∧ s μ ≤ f μ ∧ f μ ≤ s μ + δ' * (p ^ 2 + boundA) ∧ f μ ≤ boundA * p := by
    intro μ
    by_cases hμ : μ ∈ admissibleInterval p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hUc ▸ hμ)
      have hμ' := hμ
      rw [hWindowEq] at hμ'
      have hμ0 : 0 < μ := by linarith [hμ'.1]
      have hsμ : s μ = w i * (r i * μ) := by
        simp only [hs]
        rw [Finset.sum_eq_single i]
        · simp only [indicatorWeight, Set.indicator_of_mem hi, Real.coe_toNNReal _ hμ0.le]
        · intro k _ hk
          have hk' : μ ∉ U k := fun h => Set.disjoint_left.1 (hUAux hk) h hi
          simp only [indicatorWeight, Set.indicator_of_notMem hk', NNReal.coe_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      have hCA := (hAC m μ hμ).1
      have hfμ : f μ = (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [hf, ZeroEstimates.cut2, Set.indicator_of_mem hμ, Pi.sub_apply, NNReal.coe_sub hCA]
      have hw1 : w i * μ ≤ (A m μ : ℝ) - C m μ := by
        have h1 : cellSlope n U A C m i ≤ (A m μ - C m μ) / μ.toNNReal := by
          simp only [cellSlope, hm, ↓reduceIte]
          exact ciInf_le (OrderBot.bddBelow _) (⟨μ, hi⟩ : U i)
        have h2 : w i ≤ ((A m μ : ℝ) - C m μ) / μ := by
          have h3 := NNReal.coe_le_coe.2 h1
          rwa [NNReal.coe_div, NNReal.coe_sub hCA, Real.coe_toNNReal _ hμ0.le] at h3
        exact (le_div_iff₀ hμ0).1 h2
      have hSubLeWeightMul : (A m μ : ℝ) - C m μ ≤ (w i + δ') * μ := by
        have : ((A m μ : ℝ) - C m μ) / μ - δ' ≤ w i := by
          have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
          simp only [hw, cellSlope, hm, ↓reduceIte, NNReal.coe_iInf]
          refine le_ciInf fun x => ?_
          obtain ⟨x, hx⟩ := x
          have hxI := hUI i hx
          have hx' := hxI
          rw [hWindowEq] at hx'
          have hx0 : 0 < x := by linarith [hx'.1]
          have hACLeft := (hAC m x hxI).1
          have ho := hSpanEq (Sum.inl ⟨m, hm⟩) i μ hi x hx
          simp only [windowProfileFamily, Sum.elim_inl, Set.indicator_of_mem hμ,
            Set.indicator_of_mem hxI] at ho
          rw [NNReal.coe_div, NNReal.coe_sub hACLeft, Real.coe_toNNReal _ hx0.le]
          linarith [(abs_le.1 ho).2]
        exact (div_le_iff₀ hμ0).1 (by linarith)
      have hr1 : r i ≤ ρ j m μ := NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hi⟩ : U i))
      have hRhoLeRAddDelta : (ρ j m μ : ℝ) ≤ r i + δ' := by
        have : (ρ j m μ : ℝ) - δ' ≤ r i := by
          have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
          simp only [hr, NNReal.coe_iInf]
          refine le_ciInf fun x => ?_
          obtain ⟨x, hx⟩ := x
          have ho := hSpanEq (Sum.inr (j, ⟨m, hm⟩)) i μ hi x hx
          simp only [windowProfileFamily, Sum.elim_inr, Set.indicator_of_mem hμ,
            Set.indicator_of_mem (hUI i hx)] at ho
          linarith [(abs_le.1 ho).2]
        linarith
      have hRhoLeMu : (ρ j m μ : ℝ) ≤ μ := (hρ j m).2 μ hμ
      have hRhoNonneg : (0 : ℝ) ≤ ρ j m μ := NNReal.coe_nonneg _
      have hAB : (A m μ : ℝ) - C m μ ≤ boundA := by
        have h1 : (A m μ : ℝ) ≤ boundA := by exact_mod_cast hBA m μ
        have h2 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
        linarith
      have hSubNonneg : (0 : ℝ) ≤ (A m μ : ℝ) - C m μ := by
        have := NNReal.coe_le_coe.2 hCA
        linarith
      have hμp : μ ≤ p := hμ'.2.le
      have hWeightMulMuNonneg : 0 ≤ w i * μ := mul_nonneg (hw0 i) hμ0.le
      rw [hsμ, hfμ]
      refine ⟨mul_nonneg (hw0 i) (mul_nonneg (hr0 i) hμ0.le), ?_, ?_, ?_⟩
      · calc w i * (r i * μ) = r i * (w i * μ) := by ring
          _ ≤ (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := mul_le_mul hr1 hw1 hWeightMulMuNonneg hRhoNonneg
      · have hRMulMuLePSq : r i * μ ≤ p ^ 2 := by
          have := mul_le_mul (hr1.trans (hRhoLeMu.trans hμp)) hμp hμ0.le (by linarith)
          nlinarith
        calc (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) ≤ (r i + δ') * ((A m μ : ℝ) - C m μ) :=
              mul_le_mul_of_nonneg_right hRhoLeRAddDelta hSubNonneg
          _ = r i * ((A m μ : ℝ) - C m μ) + δ' * ((A m μ : ℝ) - C m μ) := by ring
          _ ≤ r i * ((w i + δ') * μ) + δ' * boundA :=
              add_le_add (mul_le_mul_of_nonneg_left hSubLeWeightMul (hr0 i)) (mul_le_mul_of_nonneg_left hAB hDeltaNonneg10)
          _ = w i * (r i * μ) + δ' * (r i * μ) + δ' * boundA := by ring
          _ ≤ w i * (r i * μ) + δ' * p ^ 2 + δ' * boundA := by
              linarith [mul_le_mul_of_nonneg_left hRMulMuLePSq hDeltaNonneg10]
          _ = w i * (r i * μ) + δ' * (p ^ 2 + boundA) := by ring
      · calc (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) ≤ p * boundA :=
              mul_le_mul (hRhoLeMu.trans hμp) hAB hSubNonneg (by linarith)
          _ = boundA * p := by ring
    · have hFZero : f μ = 0 := by simp only [hf, ZeroEstimates.cut2, Set.indicator_of_notMem hμ, NNReal.coe_zero, zero_mul]
      have hs0 : s μ = 0 := by
        simp only [hs]
        refine Finset.sum_eq_zero   fun i _ => ?_
        have hi : μ ∉ U i := fun    h => hμ (hUI i h)
        simp only [indicatorWeight, Set.indicator_of_notMem hi, NNReal.coe_zero, mul_zero]
      rw [hFZero, hs0]
      refine ⟨le_rfl, le_rfl, ?_,   by positivity⟩
      simp only [zero_add]
      positivity
  have : IsFiniteMeasure (logMeasure p) := by
    constructor
    unfold logMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ μ in Set.Ico (1 : ℝ) p, ENNReal.ofReal μ⁻¹ ≤ ∫⁻ _μ in Set.Ico (1 : ℝ) p, 1 :=
          setLIntegral_mono measurable_const fun μ hμ => ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
      _ < ⊤ := by simp [Real.volume_Ico]
  have hFMeasurable : Measurable f :=
    (((hρ j m).1.indicator hWindowMeasurable).coe_nnreal_real).mul
      (((show Measurable (A m - C m) from (hA.1 m).sub (hC.1 m)).indicator hWindowMeasurable).coe_nnreal_real)
  have mU : ∀ i, Measurable fun μ => (indicatorWeight (U i) μ : ℝ) := fun i =>
    (measurable_real_toNNReal.indicator (hMeasSet i)).coe_nnreal_real
  have iU : ∀ i, Integrable (fun μ => (indicatorWeight (U i) μ : ℝ)) (logMeasure p) := by
    intro i
    refine (integrable_const (p : ℝ)).mono' (mU i).aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    unfold indicatorWeight
    by_cases h : μ ∈ U i
    · rw [Set.indicator_of_mem h]
      have h' := hUI i h
      rw [hWindowEq] at h'
      rw [Real.coe_toNNReal _ (by linarith [h'.1])]
      exact h'.2.le
    · rw [Set.indicator_of_notMem h]
      simp
  have hSummandIntegrable : ∀ i, Integrable (fun μ => w i * (r i * (indicatorWeight (U i) μ : ℝ))) (logMeasure p) :=
    fun i => ((iU i).const_mul _).const_mul _
  have hSIntegrable : Integrable s (logMeasure p) := integrable_finsetSum _ fun i _ => hSummandIntegrable i
  have hFIntegrable : Integrable f (logMeasure p) := by
    refine (integrable_const ((boundA : ℝ) * p)).mono' hFMeasurable.aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((hPointwiseBounds μ).1.trans (hPointwiseBounds μ).2.1)]
    exact (hPointwiseBounds μ).2.2.2
  set M : ℝ := (logMeasure p).real Set.univ with hM
  have hMNonneg : 0 ≤ M := measureReal_nonneg
  have hL : weightInner p (ZeroEstimates.cut2 p (ρ j m)) (ZeroEstimates.cut2 p (A m - C m)) = ∫ μ, f μ ∂logMeasure p := rfl
  have hS : ∫ μ, s μ ∂logMeasure p = ∑ i, w i * (r i * weightMass p (indicatorWeight (U i))) := by
    simp only [hs]
    rw [integral_finsetSum _ fun i _ => hSummandIntegrable i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul]
    rfl
  have hIntegralSLeF : ∫ μ, s μ ∂logMeasure p ≤ ∫ μ, f μ ∂logMeasure p := integral_mono hSIntegrable hFIntegrable fun μ => (hPointwiseBounds μ).2.1
  have hIntegralFLeSAddError : ∫ μ, f μ ∂logMeasure p ≤ ∫ μ, s μ ∂logMeasure p + δ' * (p ^ 2 + boundA) * M := by
    have : ∫ μ, f μ ∂logMeasure p ≤ ∫ μ, (s μ + δ' * (p ^ 2 + boundA)) ∂logMeasure p :=
      integral_mono hFIntegrable (hSIntegrable.add (integrable_const (δ' * (p ^ 2 + boundA)))) fun μ => (hPointwiseBounds μ).2.2.1
    rw [integral_add hSIntegrable (integrable_const _), integral_const, smul_eq_mul] at this
    linarith
  have hIntegralFUpper : ∫ μ, f μ ∂logMeasure p ≤ boundA * p * M := by
    have := integral_mono hFIntegrable (integrable_const ((boundA : ℝ) * p)) fun μ => (hPointwiseBounds μ).2.2.2
    rw [integral_const, smul_eq_mul] at this
    linarith
  have hS0 : 0 ≤ ∫ μ, s μ ∂logMeasure p := integral_nonneg fun μ => (hPointwiseBounds μ).1
  have hsum : ∑ i, (cellSlope n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * weightMass p (indicatorWeight (U i)) *
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ') * ∫ μ, s μ ∂logMeasure p := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw, hr]
    ring
  rw [hL, hsum]
  set L := ∫ μ, f μ ∂logMeasure p with hLDef
  set S := ∫ μ, s μ ∂logMeasure p with hS4
  have h1 : (1 - 4 * n * ε) * L ≤ (1 - 4 * n * ε) * S + (L - S) := by
    have : 0 ≤ 4 * n * ε * (L - S) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h2 : (1 - 4 * n * ε) * S ≤ (1 - (2 * n + 2) * ε) * S := by
    have : 0 ≤ (2 * n - 2) * ε * S := mul_nonneg (mul_nonneg (by linarith) hε0) hS0
    nlinarith
  have h3 : (2 * n + 3) * δ' * S ≤ (2 * n + 3) * boundA * p ^ 2 * M * δ' := by
    have hSp : S ≤ boundA * p ^ 2 * M := by
      have : boundA * p * M ≤ boundA * p ^ 2 * M := by
        have : (p : ℝ) ≤ p ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left this hBoundNonneg
        exact mul_le_mul_of_nonneg_right this hMNonneg
      linarith
    have := mul_le_mul_of_nonneg_left hSp (show (0 : ℝ) ≤ (2 * n + 3) * δ' by positivity)
    nlinarith
  have h4 : δ' * (p ^ 2 + boundA) * M ≤ (1 + 4 * n) * (p ^ 2 + boundA * p) * M * δ' := by
    have hc : (p : ℝ) ^ 2 + boundA ≤ (1 + 4 * n) * (p ^ 2 + boundA * p) := by
      have : (boundA : ℝ) ≤ boundA * p := le_mul_of_one_le_right hBoundNonneg hp1
      nlinarith
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg hMNonneg hDeltaNonneg10)
    nlinarith
  nlinarith

end ZeroEstimates.Cone.WindowPartition
