/- Reading edition
Shows that the box bound predicate for a family is preserved when the family is reindexed
along an equivalence of finite index types.
-/

module
public import P.Zeta.C.ConjugateBoxSumApproximation
public import P.ZeroEstimates.G.GramBoxIdentitiesForFixedPolar
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
namespace ZetaTheory.ParameterEstimates.BoxBoundReindex

open ZeroEstimates ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZeroEstimates.Field
open scoped NNReal

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem boxBound_of_equiv {w : Setup2 L} {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    (e : σ ≃ τ) {sc : InfiniteDepthScaling} {q : τ → ℕ} [∀ β, NeZero (q β)] {a : τ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (J : ∀ β, w.VanishingWeightsFamily sc (q β) (a β)) {R D ε : ℝ} (h : conjugateBoxSumApprox w (fun α => J (e α)) R D ε) :
    conjugateBoxSumApprox w J R D ε := by
  classical
  intro X hX
  have hX' : Uniform2 fun o (α : σ) => X (e α) o :=
    nondegenerate_comp_equiv hX (Equiv.piCongrLeft' (fun β => ResidueVector w.D (q β)) e.symm)
  have hReindexEq : w.combinedConjugateBoxSum J X = w.combinedConjugateBoxSum (fun α => J (e α)) (fun α => X (e α)) := by
    have : w.W.IsDense := w.toExt.isDense
    obtain ⟨hXPointwiseNondeg, hXI⟩ := (nondegenerate_family_iff (E := X)).mp hX
    have hPlainLimit := Setup2.generator_sums_fixed_and_polar w J X hXPointwiseNondeg
    obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hXI (x := fun β => w.sumVanishingWeights (J β) (X β))
      fun β => ⟨(hPlainLimit.1 β).2, (hPlainLimit.1 β).1⟩
    have hEmbeddingBound := boxSum_map hK e.toEmbedding Finset.univ
      (u := fun β => w.sumVanishingWeights (J β) (X β)) fun i _ => hmem i
    rw [Finset.map_univ_equiv] at hEmbeddingBound
    unfold Setup2.combinedConjugateBoxSum
    exact hEmbeddingBound
  rw [hReindexEq, ← Fintype.card_congr e]
  exact h _ hX'

end ZetaTheory.ParameterEstimates.BoxBoundReindex
