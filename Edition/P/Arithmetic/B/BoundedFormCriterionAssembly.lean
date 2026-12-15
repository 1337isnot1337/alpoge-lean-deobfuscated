/- Reading edition
Shows the empty system has trivial weight and admissibility, then combines big forms,
regular independent powers and subfield construction to prove the bounded form criterion.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace bounded_form_criterion2

theorem empty_system_regular_iff {L K : Type} [Field L] [Field K] [Algebra L K] (X : ImportedModel L K)
    {p m : ℕ} (O : ValuationSubring K) (ω : PluriForm2 L K p m) :
    (WeightedEquationSystem.empty X).IsAdaptedPluriForm O ω ↔ IsRegularOn2 L p m (O : Set K) ω := by
  classical
  constructor
  · rintro ⟨t, c, z, optMap, hOpt, hc, rfl⟩
    have hnone : ∀ a e i, optMap a e i = none := fun a e i => by
      rcases optMap a e i with _ | j
      · rfl
      · exact j.elim0
    have hz : ∀ a e i, O.valuation (z a e i) = 1 := fun a e i => by
      have h := hOpt a e i
      rw [hnone] at h
      exact h
    have hc' : ∀ a, O.valuation (c a) ≤ 1 := fun a => by
      have h := hc a
      simpa [hnone, WeightedEquationSystem.empty] using h
    refine ⟨t, fun a => c a / ∏ e, ∏ i, z a e i, z, fun a => ?_, fun a e i => ?_, rfl⟩
    · rw [SetLike.mem_coe, ← ValuationSubring.valuation_le_one_iff]
      simp [map_div₀, map_prod, hz, hc']
    · rw [SetLike.mem_coe, ← ValuationSubring.valuation_le_one_iff, hz]
  · rintro ⟨t, c, z, hc, hz, rfl⟩
    let z' : Fin t → Fin m → Fin p → K := fun a e i =>
      if O.valuation (z a e i) = 1 then z a e i else 1 + z a e i
    have hz' : ∀ a e i, O.valuation (z' a e i) = 1 := by
      intro a e i
      simp only [z']
      split_ifs with h
      · exact h
      · have hle : O.valuation (z a e i) ≤ 1 :=
          (ValuationSubring.valuation_le_one_iff _ _).2 (hz a e i)
        exact Valuation.map_one_add_of_lt _ (lt_of_le_of_ne hle h)
    have hD : ∀ a e, wedgeD2 L p (z' a e) = wedgeD2 L p (z a e) := by
      intro a e
      unfold wedgeD2
      congr 1
      funext i
      simp only [z']
      split_ifs <;> simp
    have hNonzero : ∀ a, (∏ e, ∏ i, z' a e i) ≠ 0 := by
      intro a
      refine Finset.prod_ne_zero_iff.2 fun e _ => Finset.prod_ne_zero_iff.2 fun i _ => ?_
      intro h0
      have h1 := hz' a e i
      rw [h0, map_zero] at h1
      exact zero_ne_one h1
    have hc' : ∀ a, O.valuation (c a) ≤ 1 := fun a =>
      (ValuationSubring.valuation_le_one_iff _ _).2 (hc a)
    refine ⟨t, fun a => c a * ∏ e, ∏ i, z' a e i, z', fun _ _ _ => none, fun a e i => hz' a e i,
      fun a => ?_, ?_⟩
    · simp [WeightedEquationSystem.empty, map_mul, map_prod, hz', hc']
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_div_assoc, div_self (hNonzero a), mul_one]
      simp only [hD]

theorem empty_system_weight_eq_one {L K : Type} [Field L] [Field K] [Algebra L K] (X : ImportedModel L K) :
    orbifoldWeight (WeightedEquationSystem.empty X) = 1 := by
  funext O
  simp [orbifoldWeight, WeightedEquationSystem.empty]

theorem empty_system_admissible2 (hP : ExistsLocalParametersAtClosedPoint) {L K : Type} [Field L] [CharZero L] [Field K]
    [Algebra L K] (X : ImportedModel L K) (n : ℕ) (hn : HasTrdeg2 L K n) (hX : IsSmoothModel X) :
    IsAdmissibleSystem (WeightedEquationSystem.empty X) n := by
  refine ⟨hn, hX, fun j => j.elim0, fun b q hq => ?_⟩
  obtain ⟨z, hz⟩ := hP L K X n b q hn hX hq
  exact ⟨z, fun j => j.elim0, ⟨hz, fun j => j.elim0, fun j => j.elim0⟩⟩

theorem big_forms_give_regular_powers (hExists34 : SmoothRefinementExists) (hP : ExistsLocalParametersAtClosedPoint) (hT : ModelHasFiniteTrdeg)
    (hEmptyBounded : EmptySystemFormsBounded) (hLocalGlobal : LocalGlobalCriteriaAgree) (hWeightedCriterion : WeightedFormCriterion) {L K : Type} [Field L]
    [CharZero L] [Field K] [Algebra L K] (X₀ : ImportedModel L K) (E : IntermediateField L K)
    (hE : HasBigBoundedForms E) :
    ∃ (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), 0 < p ∧
      IndependentRatios2 L p m (fun i => scaledWedgePower L m τ (f i)) ∧ ∀ i (O : ValuationSubring K),
        (∀ a : L, algebraMap L K a ∈ O) → IsRegularOn2 L p m (O : Set K) (scaledWedgePower L m τ (f i)) := by
  obtain ⟨X, hX, -⟩ := hExists34 L K X₀
  obtain ⟨n, hn⟩ := hT L K ⟨X₀⟩
  have hXStep := empty_system_admissible2 hP X n hn hX
  have hB := hEmptyBounded L K X E hE
  obtain ⟨hBase79, p, -, hpSpec, -⟩ := id hB
  obtain ⟨m, τ, f, hSol⟩ := ((hWeightedCriterion L K X (WeightedEquationSystem.empty X) n hXStep).2 E p hBase79 hpSpec).1 hB
  have hF := (hLocalGlobal L K X (WeightedEquationSystem.empty X) n p m _ _ hXStep).1 hSol
  exact ⟨p, m, _, _, hF.1, hF.2.1, fun i O hO => (empty_system_regular_iff X O _).1 (hF.2.2 i O hO)⟩

theorem regular_powers_give_subfield (hR : independenceBaseChange) (hFixed6 : SubfieldFormsWeightedBounded) (hConstruct7 : IntermediateModelForPluriFormData)
    {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K] (X₀ : ImportedModel L K) (p m : ℕ)
    (τ : Fin p → K) (f : Fin (p + 1) → K) (hp : 0 < p)
    (hind : IndependentRatios2 L p m (fun i => scaledWedgePower L m τ (f i)))
    (hreg : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
      IsRegularOn2 L p m (O : Set K) (scaledWedgePower L m τ (f i))) :
    ∃ E : IntermediateField L K, IsRelAlgClosed E ∧ HasBigBoundedForms E := by
  have hAllEmptySol : ∀ X : ImportedModel L K, (WeightedEquationSystem.empty X).HasIndependentRegularPowers m τ f := fun X =>
    ⟨hp, hind, fun i O hO => (empty_system_regular_iff X O _).2 (hreg i O hO)⟩
  obtain ⟨E, τ₀, f₀, hBase79, hconn, hbasis, hτ, hf⟩ := hConstruct7 L K X₀ (WeightedEquationSystem.empty X₀) p m τ f (hAllEmptySol X₀)
  have e1 : (fun a => (τ₀ a : K)) = τ := funext hτ
  have e2 : (fun i => (f₀ i : K)) = f := funext hf
  refine ⟨E, hconn, hBase79, p, hp, ⟨τ₀, hbasis⟩, fun X' Y _ _ _ =>
    ⟨m, fun i => scaledWedgePower L m τ₀ (f₀ i), ?_, fun i => ?_⟩⟩
  · refine (hR L K E p m τ₀ f₀ hbasis.1).2 ?_
    have hMapCastEq : (fun i => scaledWedgePower L m (fun a => (τ₀ a : K)) (f₀ i : K)) =
        fun i => scaledWedgePower L m τ (f i) := by
      funext i
      rw [e1, hf]
    rw [hMapCastEq]
    exact hind
  · have hF : (WeightedEquationSystem.empty X').HasIndependentRegularPowers m (fun a => (τ₀ a : K)) (fun i => (f₀ i : K)) := by
      rw [e1, e2]
      exact hAllEmptySol X'
    have h := hFixed6 L K X' (WeightedEquationSystem.empty X') p m E Y τ₀ f₀ ⟨τ₀, hbasis⟩ hF i
    rw [empty_system_weight_eq_one] at h
    exact h

end bounded_form_criterion2

open bounded_form_criterion2 in
theorem bounded_form_criterion2 : BoundedCriterionStep := by
  intro hExists34 hP hT hR hFixed6 hConstruct7 hEmptyBounded hLocalGlobal hWeightedCriterion L K _ _ _ _ hNonzero
  obtain ⟨X₀⟩ := hNonzero
  have hA := fun E hE => big_forms_give_regular_powers hExists34 hP hT hEmptyBounded hLocalGlobal hWeightedCriterion X₀ E hE
  have hB := fun p m τ f hp hind hreg => regular_powers_give_subfield hR hFixed6 hConstruct7 X₀ p m τ f hp hind hreg
  refine ⟨⟨fun hs hF => ?_, fun hAll E _ hg => hAll (hA E hg)⟩, ⟨fun hs E hg => ?_, fun h E _ => h E⟩⟩
  · obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hF
    obtain ⟨E, hc, hg⟩ := hB p m τ f hp hind hreg
    exact hs E hc hg
  · obtain ⟨p, m, τ, f, hp, hind, hreg⟩ := hA E hg
    obtain ⟨E', hc, hg'⟩ := hB p m τ f hp hind hreg
    exact hs E' hc hg'

end ArithmeticCore.PluriformRegularity
