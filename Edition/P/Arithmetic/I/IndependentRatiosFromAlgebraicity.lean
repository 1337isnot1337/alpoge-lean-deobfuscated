/- Reading edition
Uses atlas hypotheses and algebraicity over the section ratio field to extract
algebraically independent ratios of positive-degree sections indexed by the variety
dimension.
-/

module
public import P.Arithmetic.D.DivisorSectionsAndTheirRatioField
public import P.Arithmetic.A.AtlasTranscendenceAndFiniteGeneration

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.BigByReduction
open ArithmeticCore.Complete2 ArithmeticCore.Complete2.Variety2 ArithmeticCore.V Module

variable {k : Type} [Field k] {V : Variety2 k}

variable [NumberField k]

theorem exists_indep_ratios_of_algebraic (hE : FiniteAtlasExistence) (hD : DualBasisAndAlgebraicRelations) (A : V.Divisor2)
    (h : Algebra.IsAlgebraic (sectionRatioField A) V.K) :
    ∃ (m : Fin V.dim → ℕ) (s s' : Fin V.dim → V.K),
      (∀ i, 0 < m i ∧ A.PoleOrderAtMost (m i) (s i) ∧ A.PoleOrderAtMost (m i) (s' i) ∧ s' i ≠ 0) ∧
        AlgebraicIndependent k fun i => s i / s' i := by
  obtain ⟨_, _, 𝒜, -, -⟩ := hE k V Empty Empty.elim
  have hτ := atlas_is_transcendence_basis hD 𝒜
  let S : Set V.K :=
    {f | ∃ m, 0 < m ∧ ∃ s s', A.PoleOrderAtMost m s ∧ A.PoleOrderAtMost m s' ∧ s' ≠ 0 ∧ f = s / s'}
  have hK : Algebra.IsAlgebraic (Algebra.adjoin k S) V.K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp h
  obtain ⟨u, hScaleBound7, hu⟩ := exists_isTranscendenceBasis_subset (R := k) S
  obtain ⟨e⟩ := Cardinal.eq.mp (hτ.cardinalMk_eq hu)
  choose m hm s s' hs hs' h0 he using fun i => hScaleBound7 (e i).2
  refine ⟨m, s, s', fun i => ⟨hm i, hs i, hs' i, h0 i⟩, ?_⟩
  have hFun : (fun i => s i / s' i) = ((↑) : u → V.K) ∘ e := funext fun i => (he i).symm
  rw [hFun]
  exact hu.1.comp e e.injective

end ArithmeticCore.Complete2.BigByReduction
