/- Reading edition
Rewrites finite sums over the zero places of a function as sums over an explicit
enumeration and bounds their number by degree. It proves that the degree bound and such
sums of definable weights are definable. The name `hRadius3` is a morphism between
models, not a radius.
-/

import P.Vojta.D.DefinabilityOfGenusViaDifferentials
noncomputable section
namespace ArithmeticCore.Vojta.ZeroDivisorSums
open ValuedFunctionFields
set_option linter.unusedSectionVars false

theorem finsum_zeros_eq_sum {K : Type} [Field K] [Algebra ℂ K] {f : K} {m : ℕ} (Qs : Fin m → Place5 ℂ K)
    (hinj : ∀ i j, Qs i = Qs j → i = j) (hz : ∀ P, P.OrderAtLeast3 1 f ↔ ∃ i, Qs i = P) (ψ : Place5 ℂ K → ℂ) :
    ∑ᶠ (y) (_ : y.OrderAtLeast3 1 f), ψ y = ∑ i, ψ (Qs i) := by
  have hS : {y : Place5 ℂ K | y.OrderAtLeast3 1 f} = Set.range Qs := Set.ext hz
  have hi : Function.Injective Qs := by
    intro i j h
    exact hinj i j h
  calc ∑ᶠ (y) (_ : y.OrderAtLeast3 1 f), ψ y = ∑ᶠ y ∈ {y : Place5 ℂ K | y.OrderAtLeast3 1 f}, ψ y := rfl
    _ = ∑ᶠ y ∈ Set.range Qs, ψ y := by rw [hS]
    _ = ∑ᶠ i, ψ (Qs i) := finsum_mem_range hi
    _ = ∑ i, ψ (Qs i) := finsum_eq_sum_of_fintype _

theorem finsum_zeros_iff_exists_enum (pl : degreeAxiomsHold) {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K] {f : K} {e : ℕ}
    (hf : f ≠ 0) (he : functionDegree ℂ f ≤ e) (ψ : Place5 ℂ K → ℂ) (a : ℂ) :
    a = ∑ᶠ (y) (_ : y.OrderAtLeast3 1 f), ψ y ↔ ∃ m ≤ e, ∃ Qs : Fin m → Place5 ℂ K,
      (∀ i j, Qs i = Qs j → i = j) ∧ (∀ P, P.OrderAtLeast3 1 f ↔ ∃ i, Qs i = P) ∧ a = ∑ i, ψ (Qs i) := by
  constructor
  · rintro rfl
    obtain ⟨hfin, hcard, -⟩ := (pl ℂ K).zeros f hf
    have hz : ∀ P, P.OrderAtLeast3 1 f ↔ ∃ i, (hfin.toFinset.equivFin.symm i : Place5 ℂ K) = P := by
      intro P
      constructor
      · intro hP
        exact ⟨hfin.toFinset.equivFin ⟨P, hfin.mem_toFinset.2 hP⟩, by simp⟩
      · rintro ⟨i, rfl⟩
        exact hfin.mem_toFinset.1 (hfin.toFinset.equivFin.symm i).2
    have hinj : ∀ i j, (hfin.toFinset.equivFin.symm i : Place5 ℂ K) = hfin.toFinset.equivFin.symm j →
        i = j := fun i j h => hfin.toFinset.equivFin.symm.injective (Subtype.ext h)
    have hm : hfin.toFinset.card ≤ e := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact hcard.trans he
    exact ⟨_, hm, _, hinj, hz, finsum_zeros_eq_sum _ hinj hz ψ⟩
  · rintro ⟨m, -, Qs, hinj, hz, rfl⟩
    exact (finsum_zeros_eq_sum Qs hinj hz ψ).symm

variable {Γ : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField} {φ : ∀ π x, (C π x).K}

theorem definable_degree_le (L : FunctionFieldInputs) (dl : DefinableLogic) (pl : degreeAxiomsHold) (fd : frameDifferentialAxiomsHold) (kl : DefinableFieldArithmetic)
    (pb : DefinablePlaces) {e : Γ.P → ℕ} (hc : UniformlyFilteredDefinable Γ C) (hGrowth : ShiftChainCondition e) (hφ : definableFunctionFamily Γ C φ) :
    UniformlyDefinable Γ fun π x => functionDegree ℂ (φ π x) ≤ e π := by
  refine UniformlyDefinable.congr ?_ fun π x => (pl ℂ (C π x).K).list (φ π x) (e π)
  refine pb.ex (W := fun π => Fin (e π)) hc (IsAdmissible8.fin hGrowth) fun Γ' ρ Qs hQs => ?_
  refine definable_forall_place dl pb (hc.pull ρ) fun Γ'' ρ' P hP => ?_
  refine dl.existsIndex (IsAdmissible8.fin (hGrowth.comp (ρ'.trans ρ).components2)).finset fun model4 modelMap A => ?_
  refine dl.and (dl.forallIndex (IsAdmissible8.fin (hGrowth.comp ((modelMap.trans ρ').trans ρ).components2)) fun targetModel2 targetMap i =>
    dl.imp (dl.pure _) (definable_place_eq fd dl kl pb ((hc.pull ρ).pull ((targetMap.trans modelMap).trans ρ'))
      (hQs.pullback4 ((targetMap.trans modelMap).trans ρ') i) (hP.pull (targetMap.trans modelMap)))) ?_
  exact definable_ge_family L dl fd kl pb ((hc.pull ρ).pull (modelMap.trans ρ'))
    (ShiftChainCondition.int_neg2 (ShiftChainCondition.natCast_int (ShiftChainCondition.of_le2 (hGrowth.comp ((modelMap.trans ρ').trans ρ).components2)
      fun π => (Finset.card_le_univ _).trans_eq (Fintype.card_fin _))))
    (hP.pull modelMap) ((hφ.pull ρ).pull (modelMap.trans ρ'))

theorem definable_finsum_over_zeros (L : FunctionFieldInputs) (dl : DefinableLogic) (complexFns : DefinableComplexFunctions) (pl : degreeAxiomsHold) (fd : frameDifferentialAxiomsHold)
    (kl : DefinableFieldArithmetic) (pb : DefinablePlaces) {ψ : ∀ π x, Place5 ℂ (C π x).K → ℂ} (hc : UniformlyFilteredDefinable Γ C) (hφ : definableFunctionFamily Γ C φ)
    (h0 : ∀ π x, φ π x ≠ 0)
    (hψ : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) Q, definablePlaceFamily Γ' (ρ.pullback5 C) Q →
      IsDefinableValue Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) :
    IsDefinableValue Γ fun π x => ∑ᶠ (y : Place5 ℂ (C π x).K) (_ : y.OrderAtLeast3 1 (φ π x)), ψ π x y := by
  obtain ⟨e, hGrowth, he⟩ := hφ.1
  refine complexFns.graph fun Γ' ρ a ha => ?_
  refine UniformlyDefinable.congr ?_ fun π x => finsum_zeros_iff_exists_enum pl (h0 _ _) (he _ _) _ (a π x)
  refine dl.existsBoundedNat (hGrowth.comp ρ.components2) fun hGammaEntry2 hLane m tm => ?_
  have hPull := hc.pull (hLane.trans ρ)
  refine pb.ex (W := fun π => Fin (m π)) hPull (IsAdmissible8.fin tm) fun model4 modelMap Qs hQs => ?_
  have hc3 := hPull.pull modelMap
  refine dl.and ?_ (dl.and ?_ ?_)
  · refine dl.forallIndex (IsAdmissible8.fin (tm.comp modelMap.components2)) fun targetModel2 targetMap i => ?_
    refine dl.forallIndex (IsAdmissible8.fin (tm.comp (targetMap.trans modelMap).components2)) fun submodel hRadius3 j => ?_
    exact dl.imp (definable_place_eq fd dl kl pb (hc3.pull (hRadius3.trans targetMap)) (hQs.pullback4 (hRadius3.trans targetMap) fun π => i (hRadius3.par π))
      (hQs.pullback4 (hRadius3.trans targetMap) j)) (dl.pure _)
  · refine definable_forall_place dl pb hc3 fun targetModel2 targetMap P hP => ?_
    exact dl.iff (pb.zero (hc3.pull targetMap) hP ((hφ.pull (hLane.trans ρ)).pull (targetMap.trans modelMap)))
      (dl.existsIndex (IsAdmissible8.fin (tm.comp (targetMap.trans modelMap).components2)) fun submodel hRadius3 i =>
        definable_place_eq fd dl kl pb (hc3.pull (hRadius3.trans targetMap)) (hQs.pullback4 (hRadius3.trans targetMap) i) (hP.pull hRadius3))
  · exact complexFns.eq (ha.pull (modelMap.trans hLane))
      (complexFns.sum (ShiftChainCondition.of_le2 (tm.comp modelMap.components2) fun π => (Finset.card_univ.trans (Fintype.card_fin _)).le)
        fun targetModel2 targetMap i _ => hψ targetModel2 (((targetMap.trans modelMap).trans hLane).trans ρ) _ (hQs.pullback4 targetMap i))

end ArithmeticCore.Vojta.ZeroDivisorSums
