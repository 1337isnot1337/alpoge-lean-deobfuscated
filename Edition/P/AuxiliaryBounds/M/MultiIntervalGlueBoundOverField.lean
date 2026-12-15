/- Reading edition
Proves glued interval indicator profiles are bounded, measurable and decreasing, then
combines single-interval approximations into a bound for sums over consecutive intervals
over a Galois number field.
-/

module
public import P.AuxiliaryBounds.F.FieldApproximantCombination
public import P.AuxiliaryBounds.G.GaloisSingleLayerStatement
public import P.AuxiliaryBounds.N.NumberFieldApproximationClosure
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

private lemma glue_le_one2 (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : glue2 j I m μ ≤ 1 := by
  unfold glue2
  split_ifs
  · by_cases h : μ ∈ I <;> simp [h]
  · simp

private lemma glue_empty (j : ℕ) : glue2 j (∅ : Set ℝ) = 0 := by
  funext m μ
  unfold glue2
  split_ifs <;> simp

private lemma measurable_glue (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I) (m : ℕ) :
    Measurable (glue2 j I m) := by
  unfold glue2
  split_ifs
  · exact measurable_const.indicator hI
  · exact measurable_const

private lemma glue_succ_le (j : ℕ) (I : Set ℝ) (m : ℕ) (μ : ℝ) : glue2 j I (m + 1) μ ≤ glue2 j I m μ := by
  unfold glue2
  split_ifs with h1 h2
  · exact le_rfl
  · omega
  · simp
  · exact le_rfl

private lemma decreasing_sum_glue {n : ℕ} (s : Finset ℕ) (j : ℕ → ℕ) (I : ℕ → Set ℝ)
    (hj : ∀ d ∈ s, j d ≤ n) (hI : ∀ d ∈ s, MeasurableSet (I d)) :
    IsDecreasingProfile n (∑ d ∈ s, glue2 (j d) (I d)) := by
  refine ⟨fun m => ?_, ⟨s.card, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Finset.sum_apply]
    have h := Finset.measurable_sum s (f := fun d μ => glue2 (j d) (I d) m μ)
      (fun d hd => measurable_glue (j d) (hI d hd) m)
    convert h using 1
    funext μ
    simp [Finset.sum_apply]
  · simp only [Finset.sum_apply]
    calc ∑ d ∈ s, glue2 (j d) (I d) m μ ≤ ∑ _d ∈ s, (1 : ℝ≥0) :=
          Finset.sum_le_sum fun d _ => glue_le_one2 _ _ _ _
      _ = s.card := by simp
  · simp only [Finset.sum_apply]
    exact Finset.sum_le_sum fun d _ => glue_succ_le _ _ _ _
  · funext μ
    simp only [Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun d hd => ?_
    have : ¬ m < j d := by have := hj d hd; omega
    simp [glue2, this]

private lemma log_bound_of_sizeParams2 {ω : PrimeWeights2} {S : ℝ} {n q : ℕ} (hS : 1 ≤ S)
    (hConstantCase2 : SizeParams ω S n (fun _ : Unit => q)) : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
  intro P hP
  obtain ⟨modulus, hq⟩ := hConstantCase2 ()
  have h4 := hq P hP
  have hPPos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.2.pos
  have hPPowPos : (0 : ℝ) < (P : ℝ) ^ n := pow_pos hPPos n
  have hOneLeSPow : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hle : (P : ℝ) ^ n ≤ q := by nlinarith
  calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
    _ ≤ Real.log q := Real.log_le_log hPPowPos hle
    _ ≤ S := modulus

private lemma has_mono_bounds {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.Has2 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.Has2 ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem has_multi_interval_glue (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : IntervalProfileApproximation L) :
    ∃ c : ℕ, ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (S G T : ℝ) (Y n q : ℕ) [NeZero q] (p : ℕ → ℝ),
    w.GrowthScale ω S G → w.supportedSet ≤ T → 100 ≤ T → T ^ c ≤ S → w.HasVanishingLift ω Y (S ^ c)⁻¹ → n * Real.log (2 * Y) ≤ T →
    1 ≤ n → (n : ℝ) ≤ S → 1 ≤ p 0 → (∀ d < n, p d ≤ p (d + 1)) →
    (∀ d < n, (S * p (d + 1) / p d) ^ c ≤ p d) → (p n * S) ^ c ≤ Y → (p n * S) ^ c ≤ ω.Λ →
    (Y : ℝ) ^ n * (p n * S) ^ c ≤ q → (q : ℝ) ≤ Real.exp T → w.SizeParams ω S n (fun _ : Unit => q) →
    ∑ d ∈ Finset.range n, p (d + 1) * T ^ c ≤ G →
    w.Has2 ω S n (fun (_ : Nat.Primes) (_ : Unit) =>
        ∑ d ∈ Finset.range n, glue2 (d + 1) (Set.Ioc (p d) (p (d + 1))))
      β (fun _ => q) (∑ d ∈ Finset.range n, p (d + 1) * T ^ c + S ^ 30) (n / T + 1 / S) := by
  obtain ⟨c, hc⟩ := hW
  refine ⟨c, ?_⟩
  intro w ω β S G T Y n q hqPos p hreg hCLarge hT hTS hThin hNormY hn1 hnS hp0 hmono hStep hTerm hHyp hAuxBound hQLeT hConstantCase2 hG
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have key : ∀ k d, d + k ≤ n → p d ≤ p (d + k) := by
    intro k
    induction k with
    | zero => intro d _; simp
    | succ k ih =>
      intro d hd
      calc p d ≤ p (d + k) := ih d (by omega)
        _ ≤ p (d + k + 1) := hmono (d + k) (by omega)
  have hPLeLast : ∀ d ≤ n, p d ≤ p n := by
    intro d hd
    have := key (n - d) d (by omega)
    rwa [Nat.add_sub_cancel' hd] at this
  have hOneLeP : ∀ d ≤ n, 1 ≤ p d := by
    intro d hd
    have := key d 0 (by omega)
    simp only [zero_add] at this
    linarith
  set s := (Finset.range n).filter (fun d => p d < p (d + 1)) with hsDef2
  have hSSubsetRange : s ⊆ Finset.range n := Finset.filter_subset _ _
  have hCardSLeN : s.card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
  set a : ℕ → Nat.Primes → Unit → ℕ → ℝ → ℝ≥0 := fun d _ _ => glue2 (d + 1) (Set.Ioc (p d) (p (d + 1)))
    with hAEq6
  have hTPowPos : (0 : ℝ) < T ^ c := pow_pos hTPos c
  have hScaledPNonneg : ∀ d ∈ Finset.range n, 0 ≤ p (d + 1) * T ^ c := by
    intro d hd
    have := hOneLeP (d + 1) (by simp at hd; omega)
    positivity
  have hMemAllAux := log_bound_of_sizeParams2 (by linarith) hConstantCase2.toBase5
  have hSubsetSumCondition : ∀ t ⊆ Finset.range n, HasUniformProfileBounds ω S n (∑ d ∈ t, a d) := by
    intro t ht
    refine ⟨fun P _ => ⟨fun α => ?_, fun α m μ => ?_⟩, by simp; linarith, hMemAllAux⟩
    · have : (∑ d ∈ t, a d) P α = ∑ d ∈ t, glue2 (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
        simp [hAEq6, Finset.sum_apply]
      rw [this]
      exact decreasing_sum_glue t _ _ (fun d hd => by have := ht hd; simp at this; omega)
        (fun d _ => measurableSet_Ioc)
    · have h1 : ((∑ d ∈ t, a d) P α m μ : ℝ) ≤ t.card := by
        have : (∑ d ∈ t, a d) P α m μ ≤ ∑ _d ∈ t, (1 : ℝ≥0) := by
          simp only [Finset.sum_apply, hAEq6]
          exact Finset.sum_le_sum fun d _ => glue_le_one2 _ _ _ _
        have h2 : ((∑ _d ∈ t, (1 : ℝ≥0) : ℝ≥0) : ℝ) = t.card := by simp
        exact (NNReal.coe_le_coe.mpr this).trans h2.le
      have : (t.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_card ht).trans (by simp)
      linarith
  have hTermCondition : ∀ d ∈ s, HasUniformProfileBounds ω S n (a d) := by
    intro d hd
    have := hSubsetSumCondition {d} (by simpa using hSSubsetRange hd)
    simpa using this
  have hTermEstimate : ∀ d ∈ s, w.Has2 ω S n (a d) β (fun _ => q) (p (d + 1) * T ^ c) T⁻¹ := by
    intro d hd
    have hdn : d < n := by simpa using hSSubsetRange hd
    have hlt : p d < p (d + 1) := (Finset.mem_filter.mp hd).2
    have hhi : p (d + 1) ≤ p n := hPLeLast (d + 1) (by omega)
    have hScaledPPowLe : (p (d + 1) * S) ^ c ≤ (p n * S) ^ c :=
      pow_le_pow_left₀ (by have := hOneLeP (d + 1) (by omega); positivity)
        (mul_le_mul_of_nonneg_right hhi hS0) c
    have hYPowNonneg : (0 : ℝ) ≤ (Y : ℝ) ^ n := by positivity
    exact hc w ω β S G T (p d) (p (d + 1)) Y n (d + 1) q hreg hCLarge hT hTS hThin hNormY (by omega) (by omega)
      (hOneLeP d (by omega)) (hStep d hdn) hlt (hScaledPPowLe.trans hTerm) (hScaledPPowLe.trans hHyp)
      ((mul_le_mul_of_nonneg_left hScaledPPowLe hYPowNonneg).trans hAuxBound) hQLeT
  have hSumSLeRange : ∑ d ∈ s, p (d + 1) * T ^ c ≤ ∑ d ∈ Finset.range n, p (d + 1) * T ^ c :=
    Finset.sum_le_sum_of_subset_of_nonneg hSSubsetRange (fun d hd _ => hScaledPNonneg d hd)
  have hInvTLeOne : T⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hsum := ZeroEstimates.Field.Quantitative2.Setup2.Has2.sum2 hreg s ((by exact_mod_cast hCardSLeN : (s.card : ℝ) ≤ n).trans hnS) hTermCondition
    (hSubsetSumCondition s hSSubsetRange) hConstantCase2 (B := fun d => p (d + 1) * T ^ c) (e := fun _ => T⁻¹)
    (fun d hd => (Finset.single_le_sum hScaledPNonneg (hSSubsetRange hd)).trans hG) (hSumSLeRange.trans hG)
    (fun _ _ => hInvTLeOne) hTermEstimate
  have hIntervalSumEq : (fun (_ : Nat.Primes) (_ : Unit) =>
      ∑ d ∈ Finset.range n, glue2 (d + 1) (Set.Ioc (p d) (p (d + 1)))) = ∑ d ∈ s, a d := by
    funext P α
    simp only [Finset.sum_apply, hAEq6, hsDef2]
    symm
    refine Finset.sum_filter_of_ne fun d _ hTermNeZero => ?_
    by_contra hlt
    apply hTermNeZero
    rw [Set.Ioc_eq_empty hlt, glue_empty]
  rw [hIntervalSumEq]
  refine has_mono_bounds hsum (by linarith) ?_
  have : ∑ _d ∈ s, T⁻¹ ≤ (n : ℝ) / T := by
    rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCardSLeN) (inv_nonneg.mpr hTPos.le)
  linarith

end ZeroEstimates.Field.Quantitative2
