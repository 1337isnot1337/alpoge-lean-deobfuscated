/- Reading edition
Defines the normalized residue size of an element at a place, proving it is nonzero,
multiplicative and compatible with valuation comparisons, then assembles the local length
reduction.
-/

import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas
import P.SurfaceInequalities.M.MinimalOrderDivisorOfSectionTuples
import P.SurfaceInequalities.M.MeanValueClosureProperties

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace LocalData

open Inter

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] [IsCurveFunctionField Ω F] {t : Ω}

def normalizedLeadingValue (b : Valuation Ω ℝ≥0) (P : Place5 Ω F) (g : F) : ℝ≥0 := b (P.val (g / P.uniformizer5 ^ P.order3 g))

variable (hC : FunctionFieldInputs) {b : Valuation Ω ℝ≥0} {P : Place5 Ω F}
include hC

theorem routedValue_ne_zero {g : F} (hg : g ≠ 0) : normalizedLeadingValue b P g ≠ 0 := (map_ne_zero b).2 (divide_uniformizer_power_unit hC P hg).2.2

theorem routedValue_mul {g g' : F} (hg : g ≠ 0) (hg' : g' ≠ 0) : normalizedLeadingValue b P (g * g') = normalizedLeadingValue b P g * normalizedLeadingValue b P g' := by
  unfold normalizedLeadingValue
  rw [hC.existence3 Ω F P g g' hg hg', zpow_add₀ (P.uniformizer_ne_zero4 hC.valNeZero), mul_div_mul_comm,
    P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (Or.inr (divide_uniformizer_power_unit hC P hg).2.1.ge)
      (Or.inr (divide_uniformizer_power_unit hC P hg').2.1.ge), map_mul]

theorem hasFiniteDegreeSteps_leadingValue (hm : MeanValueAxioms L t) {ι : Type} [Fintype ι] {s : ι → F} (hs : s ≠ 0) (P : Place5 Ω F) :
    IsAdmissiblePlaceFunction fun b : NormalizedPlace L t => size2 (localizationAt s P b.1) := by
  obtain ⟨i, hi, h⟩ := exists_attains_low hs P
  simp only [localizationAt, sup_univ_eq_sup_filter_ne_zero _ fun i => P.val (s i / P.uniformizer5 ^ low s P)]
  exact finiteDegreeSteps_finset_sup hm _ _ ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h ▸ (divide_uniformizer_power_unit hC P hi).2.2⟩⟩
    fun j hj => (Finset.mem_filter.1 hj).2

variable {V : ValuationSubring K} (hV : ∀ a : F, algebraMap F K a ∈ V ↔ P.OrderAtLeast3 0 a ∧ b (P.val a) ≤ 1)
include hV

theorem le {a g : F} (hg : g ≠ 0) (h : V.valuation (algebraMap F K a) ≤ V.valuation (algebraMap F K g)) :
    P.OrderAtLeast3 (P.order3 g) a ∧ b (P.val (a / P.uniformizer5 ^ P.order3 g)) ≤ normalizedLeadingValue b P g := by
  obtain ⟨h1, h2⟩ := (hV (a / g)).1 ((V.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_div₀]
    exact div_le_one_of_le₀ h zero_le'))
  refine ⟨by simpa [hg] using P.bounded_mul67 hC.existence3 h1 (b := g) (Or.inr le_rfl), ?_⟩
  rw [← div_mul_div_cancel₀ hg, P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul h1
    (Or.inr (divide_uniformizer_power_unit hC P hg).2.1.ge), map_mul]
  exact mul_le_of_le_one_left' h2

theorem eq {g g' : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (h : V.valuation (algebraMap F K g) = V.valuation (algebraMap F K g')) :
    P.order3 g = P.order3 g' ∧ normalizedLeadingValue b P g = normalizedLeadingValue b P g' := by
  obtain ⟨a1, a2⟩ := le hC hV hg' h.le
  obtain ⟨hUpperTail7, hLowerTail⟩ := le hC hV hg h.ge
  have e : P.order3 g = P.order3 g' := le_antisymm ((P.upperTail_iff_of_ne_zero hg').1 hUpperTail7) ((P.upperTail_iff_of_ne_zero hg).1 a1)
  exact ⟨e, le_antisymm (by rwa [← e] at a2) (by rwa [e] at hLowerTail)⟩

theorem top [IsAlgClosed K] {S : Finset F} (hS : HasNonzero2 S) : ∃ g, g ≠ 0 ∧ V.valuation (algebraMap F K g) = divisorValue (finsetDivisor K S) V ∧
    P.order3 g = -divisorOfFinset Ω S P ∧ normalizedLeadingValue b P g = localizationAt (fun s : S => (s : F)) P b := by
  obtain ⟨g, hg, e⟩ := exists_valuation_eq_budget_valClosure (K := K) hS V
  have h0 : g ≠ 0 := fun h => budget_ne_zero (finsetDivisor K S) V (by simp [← e, h])
  have h1 := fun s : S => le hC hV h0 (e ▸ valuation_le_budget_valClosure hS V s.2)
  have h2 : P.order3 g = low (fun s : S => (s : F)) P := by
    obtain ⟨i, hi, h⟩ := exists_attains_low hS.coe_ne_zero2 P
    exact le_antisymm (h ▸ (P.upperTail_iff_of_ne_zero hi).1 (h1 i).1) (low_le_order (s := fun s : S => (s : F)) P (i := ⟨g, hg⟩) h0)
  refine ⟨g, h0, e, by rw [divisorOfFinset, divisor_apply_eq_neg_low hC hS.coe_ne_zero2, neg_neg, h2], ?_⟩
  rw [localizationAt, ← h2, normalizedLeadingValue]
  exact le_antisymm (Finset.le_sup (f := fun s : S => b (P.val (s / P.uniformizer5 ^ P.order3 g))) (Finset.mem_univ (⟨g, hg⟩ : S)))
    (Finset.sup_le fun s _ => (h1 s).2)

end LocalData

theorem local_data_exists : LocalDataReduction := by
  intro ⟨hC, hA⟩ hRings _ hK L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy
  have := hx.closed
  have hm := hA.mean L Ω t ht
  obtain ⟨b₀, -⟩ := hRings L Ω t ht ⊤ fun _ => trivial
  choose V v1 v2 using hK L Ω K t x ht hx F
  have hD : ∀ N : RationalDivisor K, IsPrincipalDifference L Ω F N → ∃ S T : Finset F, HasNonzero2 S ∧ HasNonzero2 T ∧ MutuallyComparable L Ω N (finsetDivisor K S - finsetDivisor K T) := fun _ h => h
  choose! S T hS hT hN using hD
  have ex : ∀ N, IsPrincipalDifference L Ω F N → ∀ P b, ∃ g, g ≠ 0 ∧ (V P b).valuation (algebraMap F K g) = divisorValue N (V P b) ∧
      P.order3 g = -(divisorOfFinset Ω (S N) - divisorOfFinset Ω (T N)) P ∧ LocalData.normalizedLeadingValue b.1 P g =
        localizationAt (fun s : S N => (s : F)) P b.1 / localizationAt (fun s : T N => (s : F)) P b.1 := fun N h P b => by
    obtain ⟨g, a0, a1, a2, a3⟩ := LocalData.top hC (v2 P b) (hS N h)
    obtain ⟨g', hgSpec17, hUpperTail7, hLowerTail, hRest24⟩ := LocalData.top hC (v2 P b) (hT N h)
    refine ⟨g / g', div_ne_zero a0 hgSpec17, by rw [hN N h _ (v1 P b).over, budget_sub, map_div₀, map_div₀, a1, hUpperTail7], ?_, ?_⟩
    · rw [P.order_div9 hC.existence3 a0 hgSpec17, a2, hLowerTail, Finsupp.sub_apply]
      ring
    · rw [← a3, ← hRest24, eq_div_iff (LocalData.routedValue_ne_zero hC hgSpec17), ← LocalData.routedValue_mul hC (div_ne_zero a0 hgSpec17) hgSpec17, div_mul_cancel₀ _ hgSpec17]
  refine ⟨fun N => divisorOfFinset Ω (S N) - divisorOfFinset Ω (T N),
    fun N P b => localizationAt (fun s : S N => (s : F)) P b.1 / localizationAt (fun s : T N => (s : F)) P b.1, fun N N' N'' h h' e => ?_,
    fun R hR => ?_, fun N h P => ⟨fun b => ?_, ?_⟩, fun N h => ?_, fun N h b a ha => ?_⟩
  · suffices key : ∀ P b, _ ∧ _ from
      ⟨Finsupp.ext fun P => (key P b₀).1, funext fun P => funext fun b => (key P b).2⟩
    intro P b
    obtain ⟨g, a0, a1, a2, a3⟩ := ex N h P b
    obtain ⟨g', hgSpec17, hUpperTail7, hLowerTail, hRest24⟩ := ex N' h' P b
    obtain ⟨g'', c0, c1, c2, hBound⟩ := ex N'' ((h.add h').congr e) P b
    have := LocalData.eq hC (v2 P b) c0 (mul_ne_zero a0 hgSpec17) (by
      rw [c1, e _ (v1 P b).over, divisorValue_add, map_mul, map_mul, a1, hUpperTail7])
    rw [hC.existence3 Ω F P _ _ a0 hgSpec17, LocalData.routedValue_mul hC a0 hgSpec17, a2, a3, hLowerTail, hRest24, c2, hBound, ← neg_add, neg_inj] at this
    exact this
  · suffices key : ∀ P b, _ ∧ _ from
      ⟨Finsupp.ext fun P => (key P b₀).1, fun P b => (key P b).2⟩
    intro P b
    obtain ⟨g, a0, a1, a2, a3⟩ := LocalData.top hC (v2 P b) hR
    obtain ⟨g', hgSpec17, hUpperTail7, hLowerTail, hRest24⟩ := ex _ (towerSubmodules_valClosure hR) P b
    have := LocalData.eq hC (v2 P b) hgSpec17 a0 (hUpperTail7.trans a1.symm)
    rw [a2, a3, hLowerTail, hRest24, neg_inj] at this
    exact this
  · obtain ⟨g, a0, -, -, a3⟩ := ex N h P b
    exact ⟨_, (Inter.divide_uniformizer_power_unit hC P a0).2.2, a3⟩
  · have := hm.map₂ (· - ·) _ _ (by simp) (LocalData.hasFiniteDegreeSteps_leadingValue hC hm (hS N h).coe_ne_zero2 P) (LocalData.hasFiniteDegreeSteps_leadingValue hC hm (hT N h).coe_ne_zero2 P)
    refine (congrArg IsAdmissiblePlaceFunction (funext fun b => ?_)).mp this
    beta_reduce
    rw [div_eq_mul_inv, neg_log_mul (Inter.compare_ne_zero hC (hS N h).coe_ne_zero2 P _)
      (inv_ne_zero (Inter.compare_ne_zero hC (hT N h).coe_ne_zero2 P _)), neg_log_inv, sub_eq_add_neg]
  · rw [scaledIntersection, LinearlyEquivalent.right hB (hN N h).toMvPolynomial3, map_sub, mul_sub, Divisor2.degree_sub, Int.cast_sub]
    exact congrArg₂ _ (hB.saturated_of_lift_base F y hy _ _ (hS N h).coe_ne_zero2).fibre (hB.saturated_of_lift_base F y hy _ _ (hT N h).coe_ne_zero2).fibre
  · suffices key : ∀ P, _ ∧ _ from
      ⟨(hC.spaceMono Ω F _ _).2 fun P => (key P).1, fun P => (key P).2⟩
    intro P
    obtain ⟨g, a0, a1, a2, a3⟩ := ex N h P b
    have := LocalData.le hC (v2 P b) a0 (le_of_le_of_eq (ha _ (v1 P b)) a1.symm)
    rw [a3, a2, zpow_neg, div_inv_eq_mul] at this
    exact this

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
