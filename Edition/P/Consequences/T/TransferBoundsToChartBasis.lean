/- Reading edition
Transfers an algebraicity bound from auxiliary field parameters to a transcendence basis
of chart coordinates using three iterations of the growth function.
-/

module
public import P.Consequences.U.UniformBoundsForArithmeticPointActions
public import P.Consequences.I.IteratedGrowthLiftBounds
public import P.Consequences.B.BoundedChartArithmetic
public import P.Vojta.A.ArithmeticAndEvaluationBoundProjections
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformFrameExistenceStatement
open ArithmeticCore.V.Vojta

theorem alg_of_size_over_chart_basis {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) {S : ProductCompatibility} {g : ℕ} {θ : S.k}
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hbasis : IsTranscendenceBasis S.E fun t : T => ξ t)
    {C : IntermediateField S.E Ω} (Γ : S.DifferentialBasisData (G g) θ P o ξ C) {x : C} (hx : AlgOfSize2 (G (G g)) Γ.u x) :
    AlgOfSize2 (G^[3] g) (fun t : T => ξ t) (algebraMap C Ω x) := by
  have hL : Size2.BoxEstimates G := hT.1
  let E : IndependentParameterField :=
    { K := Ω
      τ := Fin Γ.a ⊕ Γ.T
      y := Sum.elim (fun i => algebraMap C Ω (Γ.u i)) (fun t : Γ.T => ξ t)
      indep := Γ.basis.1 }
  have hcard := Γ.card
  have hTCard : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_card (Finset.subset_univ Γ.T)
  have hTCard2 : T.card ≤ S.r + 1 := by simpa using Finset.card_le_card (Finset.subset_univ T)
  have hGIterStep : G g + 1 ≤ G (G g) := hG.add_le_iterate 1 (G g)
  have hGraded : E.StructuralData (G (G g)) fun o : Option T => o.elim (algebraMap C Ω x) fun t : T => ξ t := by
    refine ⟨?_, ?_, fun o => ?_⟩
    · simp only [E, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      omega
    · simp only [Fintype.card_option, Fintype.card_coe]
      omega
    · rcases o with _ | t
      · exact SubgroupDecompositionReduction.algOfSize_algebraMap_sum_elim (fun t : Γ.T => ξ t) hx
      · exact (Γ.size t).mono (by omega)
  have hNotIndep : ¬ AlgebraicIndependent ℚ fun o : Option T => o.elim (algebraMap C Ω x) fun t : T => ξ t := by
    intro hind
    have hE := (AlgebraicIndependent.option_iff.1 ((S.algebraic_independent_iff_rat _).2 hind)).2
    exact hE (hbasis.isAlgebraic.isAlgebraic _)
  exact hL.dependent E (G (G g)) (Option T) _ hGraded hNotIndep

end ArithmeticResults.LogCotangent2.UniformFrameExistenceStatement
