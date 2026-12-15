/- Reading edition
Shows that evaluating a doubly stacked family of vanishing weight systems at a
nondegenerate configuration agrees with the direct pairing of the weight systems indexed
by product coordinates.
-/

module
public import P.Zeta.P.ProfileFramesAndLiftedInputs
public import P.Zeta.G.GradedFamilyConstructions
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.StackedWeights

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone AuxiliaryTheory.PrimeCoordinates.Locality

theorem stack_stack_eval_eq_pairing {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {τ : Type} [Fintype τ] [DecidableEq τ] {q : τ → ℕ}
    [∀ α, NeZero (q α)] (N : ℕ) {a : τ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.VanishingWeights sc (q α) (a α))
    (X : SampleDomain → ∀ k : τ × Fin N, ZMod (q k.1)) (hX : Uniform2 X) :
    (StructuralData.stack fun _ : Fin N => StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o i α => X o (α, i)) =
      w.stackedOutput N J (fun k ω => X ω k) := by
  obtain ⟨hU, hI⟩ := (nondegenerate_family_iff (E := fun k ω => X ω k)).mp hX
  have hx : ∀ k : τ × Fin N, InFixedPolar ((J k.1).toRationalApproximantFamily.toStructuralData.Y fun ω => X ω k) ∧
      Invariant2 (fun ω => X ω k) ((J k.1).toRationalApproximantFamily.toStructuralData.Y fun ω => X ω k) := fun k =>
    ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((J k.1).toRationalApproximantFamily.toStructuralData.mean _ (hU k)), (J k.1).toRationalApproximantFamily.toStructuralData.fix _ (hU k)⟩
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hI hx
  have hp := hK.finsetBoxSum_prod hmem
  have hc := hK.cone_sum_comm (s := Finset.univ) (t := Finset.univ)
    (u := fun (α : τ) (i : Fin N) => (J α).toRationalApproximantFamily.toStructuralData.Y fun ω => X ω (α, i))
    (fun α _ i _ => hmem (α, i))
  exact (hp.trans hc).symm

end ZetaTheory.SieveParams.Sieve.StackedWeights

end
