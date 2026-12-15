/- Reading edition
Shows a shear-compatible pair of lifts yields the single-modulus pair property whenever
n·log P ≤ S for every prime in the weighting.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldBranchingData
public import P.AuxiliaryBounds.W.WeightedApproxDropAndExtract
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
public import P.AuxiliaryBounds.P.PairModulusFromShearedPair
public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone AuxiliaryTheory.PrimeCoordinates.Locality ZeroEstimates.Field
namespace TwoProfileCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem pairToSingleModulus_of_shear (w : Setup2 L) {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {V : Fin 2 → SampleDomain → 𝓞 L} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.shearCompatiblePair ω S n V β q)
    (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.pairToSingleModulus ω S G n V β q := by
  obtain ⟨hloc, ⟨U, hU, hV0⟩, -, hRelation⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hQ, hω, -⟩ := id hreg
  obtain ⟨hS, hQAux, hQBound, hΛ⟩ := id hQ
  have hLocZero : Loc (V 0) := hloc 0
  have hLocOne : Loc (V 1) := hloc 1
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
  have hReindexed := Setup2.HasWeightedApprox.reindex3 hst h ZeroEstimates.TwoProfileCone.finTwoEquivSumUnit
  have hPairReindexEq : (fun P => (fun _ : Nat.Primes => ![a, c]) P ∘ ZeroEstimates.TwoProfileCone.finTwoEquivSumUnit.symm) =
      fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c := by
    funext P x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  have hVReindexEq : V ∘ ZeroEstimates.TwoProfileCone.finTwoEquivSumUnit.symm = Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1 := by
    funext x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  rw [hPairReindexEq, hVReindexEq] at hReindexed
  have hNondegeneratePair : ∀ {m : ℕ} [NeZero m] {E : Fin 2 → SampleDomain → ZMod m}, (Uniform2 fun o α => E α o) →
      Uniform2 (E 0) ∧ Uniform2 (E 1) := by
    intro m _ E hE
    have h1 := hE.comp (uniform_fibers_equiv (piFinTwoEquiv fun _ => ZMod m))
    have h2 : Uniform2 (pair2 (E 0) (E 1)) := by
      convert h1 using 1
      funext o
      rfl
    exact ⟨(nondegenerate_pair_iff.1 h2).1, (nondegenerate_pair_iff.1 h2).2.1⟩
  have hUnitNondeg : ∀ {Γ : Type} [Fintype Γ] {Z : SampleDomain → Γ}, Uniform2 Z → Uniform2 fun o (_ : Unit) => Z o := by
    intro Γ _ Z hZNondeg
    exact hZNondeg.comp (uniform_fibers_equiv (Equiv.funUnique Unit Γ).symm)
  have hSumFamily : w.ShiftChainCondition ω S n (fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c)
      (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) := by
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [hLocZero, hLocOne], by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := hRelation P hP
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [ha, hc],
      fun x m μ => by rcases x with ⟨⟩ | ⟨⟩; exacts [haS m μ, hCLeS m μ], hn P hP,
      Sum.elim (fun _ => E 0) (fun _ => E 1), ?_, ?_⟩
    · have h1 := hE.1.comp (uniform_fibers_equiv (ZeroEstimates.TwoProfileCone.finTwoEquivSumUnit.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
  have hsub : w.ShiftChainCondition ω S n (fun _ _ => a) fun _ : Unit => V 0 := by
    refine ⟨fun _ => hLocZero, by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := hRelation P hP
    exact ⟨fun _ => ha, fun _ m μ => haS m μ, hn P hP, fun _ => E 0, hUnitNondeg (hNondegeneratePair hE.1).1, fun _ => hE.2 0⟩
  have hind : ∀ P ∈ ω.S, ∃ (E : Unit → SampleDomain → ZMod ((P : ℕ) ^ n)) (E' : Unit → SampleDomain → ZMod ((P : ℕ) ^ n)),
      w.Bounds5 P n (tau2 S) (Sum.elim E E') (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) ∧
        Indep (fun o α => E' α o) (pair2 (fun o (α : Unit) => (fun _ : Unit => V 0) α o) fun o α => E α o) := by
    intro P hP
    obtain ⟨E, hE, hI⟩ := hRelation P hP
    refine ⟨fun _ => E 0, fun _ => E 1, ⟨?_, ?_⟩, ?_⟩
    · have h1 := hE.1.comp (uniform_fibers_equiv (ZeroEstimates.TwoProfileCone.finTwoEquivSumUnit.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
    · exact hI.mono (determined_comp (E 1) fun x _ => x)
        (determined_comp (pair2 (V 0) (E 0)) fun p => ((fun _ => p.1 : Unit → 𝓞 L), (fun _ => p.2 : Unit → ZMod _)))
  have hDroppedLimit := Setup2.HasWeightedApprox.drop hreg hSumFamily hsub hind
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ S) 50; linarith) (by linarith) hReindexed
  have hX : Uniform2 fun o (_ : Unit) => U o := hUnitNondeg hU
  have hVZeroEq : (fun _ : Unit => V 0) = fun α : Unit => w.galoisIntegerLift β ((fun _ : Unit => U) α) := by
    funext _
    exact hV0
  rw [hVZeroEq] at hDroppedLimit
  have hUnitFamily : HasUniformProfileBounds ω S n (fun _ _ => a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0) :=
    ⟨fun P _ => ⟨fun _ => ha, fun _ m μ => haS m μ⟩, by norm_num <;> linarith, hn⟩
  exact Setup2.has_of_integer_lift_approx hUnitFamily hω hX hDroppedLimit

end TwoProfileCone
end ZeroEstimates.Field.Quantitative2
