/- Reading edition
Bounds sums of Frobenius evaluation defects over arithmetic progression shifts by joint
terms, and deduces a shift whose integrated defect is at most the average bound.
-/

module
public import P.ZeroEstimates.S.ShearMatrixAndLocalFiberInfimum
public import P.ZeroEstimates.R.ReducedSaturatedFiltrationInvariants
public import P.ZeroEstimates.S.ShiftDiscrepancySumBounds
public import P.AuxiliaryBounds.S.SupportFiltrationStepExtremes
public import P.ZeroEstimates.L.LocalEvaluationDefectBounds
public import P.ZeroEstimates.R.ReductionJetDefectProperties
public import P.AuxiliaryBounds.F.FrobeniusTruncatedPairingBound
public import P.ZeroEstimates.I.IntegratedDefectProperties

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
open MeasureTheory
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

namespace IntegralModelData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓)

theorem sum_defect_le_joint {ι : O →+* algClosureZMod P} {upperThreshold : FiniteRankModel.{0} (algClosureZMod P)} (Z : ReductionData6 B ι upperThreshold) {k : ℕ}
    (D : Data2 M k) (u : O) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) (a : ℝ) :
    ∑ i : Fin q, B.frobeniusEvaluationDefect (D.supportFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      2 * q ^ 2 * (Set.Ioc (-(D.degree2 : ℝ)) D.degree2).indicator 1 a +
        2 * R * Z.localDefect2 (D.supportFiltration.step a) ((ι u : algClosureZMod P) : OnePoint (algClosureZMod P)) q := by
  have : Infinite 𝔽 := Infinite.of_injective (Nat.cast : ℕ → 𝔽) Nat.cast_injective
  have hE : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
  by_cases ha : a ∈ Set.Ioc (-(D.degree2 : ℝ)) D.degree2
  · rw [Set.indicator_of_mem ha, hE]
    have h := B.sum_frobenius_defect_le Z (D.supportFiltration.deg a) u hq (2 * R)
    push_cast at h ⊢
    have hr := growthRate_le_one B.mass_eq_one (D.supportFiltration.step a)
    have hTwoQSqNonneg : (0 : ℝ) ≤ 2 * q ^ 2 := by positivity
    simp only [Pi.one_apply, mul_one]
    nlinarith
  · rw [Set.indicator_of_notMem ha, mul_zero, zero_add]
    have hOrderNonneg9 := Z.local_defect_nonneg (D.supportFiltration.deg a) ((ι u : algClosureZMod P) : OnePoint (algClosureZMod P)) q
    have hsum : ∑ i : Fin q, B.frobeniusEvaluationDefect (D.supportFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) = 0 := by
      rcases le_or_gt a (-(D.degree2 : ℝ)) with h1 | h1
      · rw [step_eq_top_of_le_neg3 D h1]
        exact Finset.sum_eq_zero fun i _ => B.evaluationDefect_const_top _ _
      · have h2 : (D.degree2 : ℝ) < a := by
          by_contra h3
          exact ha ⟨h1, not_lt.1 h3⟩
        rw [step_eq_bot_of_lt D h2]
        exact Finset.sum_eq_zero fun i _ => B.evaluationDefect_const_bot _ _
    rw [hsum]
    positivity

theorem exists_shift_integral_defect_le {ι : O →+* algClosureZMod P} {upperThreshold : FiniteRankModel.{0} (algClosureZMod P)} (Z : ReductionData6 B ι upperThreshold) {k : ℕ}
    (D : Data2 M k) (u : O) {q : ℕ} (hq : 1 ≤ q) (R : ℕ) :
    ∃ i : Fin q, ∫ a, B.frobeniusEvaluationDefect (D.supportFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      (4 * q ^ 2 * D.degree2 + 2 * R * Z.filtrationDefect D.supportFiltration ((ι u : algClosureZMod P) : OnePoint (algClosureZMod P)) q) / q := by
  have hQRealPos : (0 : ℝ) < q := by exact_mod_cast hq
  have hint : ∀ i : Fin q, Integrable fun a =>
      B.frobeniusEvaluationDefect (D.supportFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) :=
    fun i => B.evaluationDefect_integrable D.supportFiltration _ _
  have hIndicatorIntegrable : Integrable ((Set.Ioc (-(D.degree2 : ℝ)) D.degree2).indicator (1 : ℝ → ℝ)) :=
    (continuous_one.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have hind : Integrable fun a : ℝ => 2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.degree2 : ℝ)) D.degree2).indicator 1 a :=
    hIndicatorIntegrable.const_mul _
  have hOrderNonneg9 : Integrable fun a : ℝ =>
      2 * (R : ℝ) * Z.localDefect2 (D.supportFiltration.step a) ((ι u : algClosureZMod P) : OnePoint (algClosureZMod P)) q :=
    (Z.integrable_jetDefect D.supportFiltration _ _).const_mul _
  have hsum : ∑ i : Fin q, ∫ a, B.frobeniusEvaluationDefect (D.supportFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)) ≤
      4 * q ^ 2 * D.degree2 + 2 * R * Z.filtrationDefect D.supportFiltration ((ι u : algClosureZMod P) : OnePoint (algClosureZMod P)) q := by
    rw [← integral_finsetSum _ fun i _ => hint i]
    calc ∫ a, ∑ i : Fin q, B.frobeniusEvaluationDefect (D.supportFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ))
        ≤ ∫ a, (2 * (q : ℝ) ^ 2 * (Set.Ioc (-(D.degree2 : ℝ)) D.degree2).indicator 1 a +
            2 * R * Z.localDefect2 (D.supportFiltration.step a) ((ι u : algClosureZMod P) : OnePoint (algClosureZMod P)) q) :=
          integral_mono (integrable_finsetSum _ fun i _ => hint i) (hind.add hOrderNonneg9)
            fun a => B.sum_defect_le_joint Z D u hq R a
      _ = 4 * q ^ 2 * D.degree2 + 2 * R * Z.filtrationDefect D.supportFiltration ((ι u : algClosureZMod P) : OnePoint (algClosureZMod P)) q := by
          rw [integral_add hind hOrderNonneg9, integral_const_mul, integral_const_mul,
            integral_indicator_one measurableSet_Ioc,
            Real.volume_real_Ioc_of_le (by have : (0 : ℝ) ≤ D.degree2 := Nat.cast_nonneg _; linarith),
            ReductionData6.filtrationDefect]
          ring
  have hUnivFinQNonempty : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le hUnivFinQNonempty (f := fun i : Fin q =>
      ∫ a, B.frobeniusEvaluationDefect (D.supportFiltration.step a) (u + ((P : ℕ) : O) * ((i : ℕ) : O)) (2 * (R : ℝ)))
    (g := fun _ => (4 * q ^ 2 * D.degree2 + 2 * R * Z.filtrationDefect D.supportFiltration ((ι u : algClosureZMod P) : OnePoint (algClosureZMod P)) q) / q) (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_div_cancel₀ _ hQRealPos.ne']
      exact hsum)
  exact ⟨i, hi⟩

end IntegralModelData
end ZeroEstimates.Field
