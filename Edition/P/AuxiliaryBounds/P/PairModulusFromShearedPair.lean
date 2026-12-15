/- Reading edition
Supplies the two-element index equivalence with a sum of two singletons and combines
regular growth with shear compatibility of an integer pair to obtain the single-modulus
conclusion.
-/

module
public import P.AuxiliaryBounds.S.ShearPairMidpointAveraging
public import P.AuxiliaryBounds.I.IntegerWeightedApproxDrop
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone AuxiliaryTheory.PrimeCoordinates.Locality
namespace TwoProfileCone

def finTwoEquivSumUnit : Fin 2 ≃ Unit ⊕ Unit where
  toFun i := if i = 0 then Sum.inl () else Sum.inr ()
  invFun := Sum.elim (fun _ => 0) fun _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl

theorem pairToSingleModulus_of_shear (w : Setup2) {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ} {V : Fin 2 → SampleDomain → ℤ}
    {q multiplier3 : ℕ} [NeZero q] (hR : shearCompatiblePair ω S n V q multiplier3) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    pairToSingleModulus w ω S G n V q := by
  obtain ⟨⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, hRRest⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, hRegAux, hRegBound, hΛ⟩ := id hreg
  have hSNonempty : ω.S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h1 := ω.weightSum3
    rw [hem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P₀, hP₀⟩ := hSNonempty
  have hDivisorNeZero : multiplier3 ≠ 0 := by
    rintro rfl
    exact (hRRest P₀ hP₀).1 (dvd_zero _)
  have hLocVZero : Loc (V 0) := by
    rw [hV0]
    exact hU.1.comp fun x => (x.val : ℤ)
  have hLocVOne : Loc (V 1) := by
    have hL := ((hLocVZero.rename2 g).pair2 hLocVZero).comp fun p : ℤ × ℤ => (p.1 - p.2) / (multiplier3 : ℤ)
    convert hL using 1
    funext o
    have h1 := congrFun hg0 o
    simp only [Function.comp_apply, pair2] at h1 ⊢
    rw [h1, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by exact_mod_cast hDivisorNeZero)]
  have hCLeS : ∀ m μ, ((c m μ : ℝ≥0) : ℝ) ≤ S := fun m μ => (NNReal.coe_le_coe.2 (hca m μ)).trans (haS m μ)
  have hab : ∀ α, IsDecreasingProfile n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have hPairLeS : ∀ α m μ, ((![a, c] α m μ : ℝ≥0) : ℝ) ≤ S := by
    intro α m μ
    fin_cases α
    · exact haS m μ
    · exact hCLeS m μ
  have hst : HasUniformProfileBounds ω S n (fun _ => ![a, c]) :=
    ⟨fun P _ => ⟨hab, hPairLeS⟩, by norm_num <;> linarith, hn⟩
  have hReindexedLimit := Setup2.HasWeightedApprox.reindex3 hst h finTwoEquivSumUnit
  have hReindexedPairEq : (fun P => (fun _ : Nat.Primes => ![a, c]) P ∘ finTwoEquivSumUnit.symm) =
      fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c := by
    funext P x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  have hReindexedVEq : V ∘ finTwoEquivSumUnit.symm = Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1 := by
    funext x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  rw [hReindexedPairEq, hReindexedVEq] at hReindexedLimit
  have hExistsIndepE : ∀ P ∈ ω.S, ∃ E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 (tau2 S) E V ∧ Indep (E 1) (pair2 (V 0) (E 0)) :=
    fun P hP => (hRRest P hP).2
  have hNondegeneratePair : ∀ {m : ℕ} [NeZero m] {E : Fin 2 → SampleDomain → ZMod m}, (Uniform2 fun o α => E α o) →
      Uniform2 (E 0) ∧ Uniform2 (E 1) := by
    intro m _ E hE
    have h1 := hE.comp (uniform_fibers_equiv (piFinTwoEquiv fun _ => ZMod m))
    have h2 : Uniform2 (pair2 (E 0) (E 1)) := by
      convert h1 using 1
      funext o
      rfl
    exact ⟨(nondegenerate_pair_iff.1 h2).1, (nondegenerate_pair_iff.1 h2).2.1⟩
  have hNondegenerateUnit : ∀ {m : ℕ} [NeZero m] {Z : SampleDomain → ZMod m}, Uniform2 Z → Uniform2 fun o (_ : Unit) => Z o := by
    intro m _ Z hZNondegenerate
    exact hZNondegenerate.comp (uniform_fibers_equiv (Equiv.funUnique Unit (ZMod m)).symm)
  have hSumFamily : ShiftChainCondition ω S n (fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c)
      (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) := by
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [hLocVZero, hLocVOne], by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := hExistsIndepE P hP
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [ha, hc],
      fun x m μ => by rcases x with ⟨⟩ | ⟨⟩; exacts [haS m μ, hCLeS m μ], hn P hP,
      Sum.elim (fun _ => E 0) (fun _ => E 1), ?_, ?_⟩
    · have h1 := hE.1.comp (uniform_fibers_equiv (finTwoEquivSumUnit.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
  have hsub : ShiftChainCondition ω S n (fun _ _ => a) fun _ : Unit => V 0 := by
    refine ⟨fun _ => hLocVZero, by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := hExistsIndepE P hP
    exact ⟨fun _ => ha, fun _ m μ => haS m μ, hn P hP, fun _ => E 0, hNondegenerateUnit (hNondegeneratePair hE.1).1, fun _ => hE.2 0⟩
  have hind : ∀ P ∈ ω.S, ∃ (E : Unit → SampleDomain → ZMod ((P : ℕ) ^ n)) (E' : Unit → SampleDomain → ZMod ((P : ℕ) ^ n)),
      Bounds5 (tau2 S) (Sum.elim E E') (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) ∧
        Indep (fun o α => E' α o) (pair2 (fun o (α : Unit) => (fun _ : Unit => V 0) α o) fun o α => E α o) := by
    intro P hP
    obtain ⟨E, hE, hI⟩ := hExistsIndepE P hP
    refine ⟨fun _ => E 0, fun _ => E 1, ⟨?_, ?_⟩, ?_⟩
    · have h1 := hE.1.comp (uniform_fibers_equiv (finTwoEquivSumUnit.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
    · exact hI.mono (determined_comp (E 1) fun x _ => x)
        (determined_comp (pair2 (V 0) (E 0)) fun p => ((fun _ => p.1 : Unit → ℤ), (fun _ => p.2 : Unit → ZMod _)))
  have hDroppedLimit := Setup2.HasWeightedApprox.drop hreg hSumFamily hsub hind
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ S) 50; linarith) (by linarith) hReindexedLimit
  have hX : Uniform2 fun o (_ : Unit) => U o := hNondegenerateUnit hU
  have hVZeroEq : (fun _ : Unit => V 0) = fun α : Unit => lift2 ((fun _ : Unit => U) α) := by
    funext _
    exact hV0
  rw [hVZeroEq] at hDroppedLimit
  have hUnitFamily : HasUniformProfileBounds ω S n (fun _ _ => a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0) :=
    ⟨fun P _ => ⟨fun _ => ha, fun _ m μ => haS m μ⟩, by norm_num <;> linarith, hn⟩
  exact Setup2.has_of_integer_lift_approx hUnitFamily hX hDroppedLimit

end TwoProfileCone
end ZeroEstimates
