/- Reading edition
Shows eventual properties follow from universal ones and finite conjunctions, then
combines a statement off finitely many places with statements at those places into all
places.
-/

module
public import P.AbelianHeights.T.ThetaChartPlaceStatements
public import P.AbelianHeights.C.CommonNumberFieldExtensions

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound
open NumberField IsDedekindDomain

private theorem eventually_of_forall {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop}
    (h : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], P L' K') :
    Eventually2 L K P :=
  ⟨L, inferInstance, inferInstance, RingHom.id L, fun L' K' _ _ _ _ _ _ _ => h L' K'⟩

private theorem eventually_finset_forall {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]
    {ι : Type} (S : Finset ι)
    (Q : ι → ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop)
    (h : ∀ i ∈ S, Eventually2 L K (Q i)) :
    Eventually2 L K fun L' K' _ _ _ _ _ => ∀ i ∈ S, Q i L' K' := by
  classical
  induction S using Finset.induction_on with
  | empty => exact eventually_of_forall fun _ _ _ _ _ _ _ i hi => by simp at hi
  | @insert i S _ ih =>
    obtain ⟨L₁, _, _, a, hL⟩ :=
      (h i (Finset.mem_insert_self i S)).and7 (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
    refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb k hk => ?_⟩
    obtain ⟨h₁, h₂⟩ := hL L' K' b hb
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact h₁
    · exact h₂ k hk

public theorem eventually_combine_places : eventuallyCombineExceptions := by
  intro L K _ _ _ _ P S h₀ hS
  obtain ⟨L₁, _, _, a, hL⟩ := h₀.and7 (eventually_finset_forall S
    (fun w L' K' _ _ _ _ _ => ∀ j : L →+* L',
      (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) →
      ∀ w' : HeightOneSpectrum (𝓞 L'), @IsAbovePlace2 L L' _ _ _ _ j.toAlgebra w w' → P L' K' j w') hS)
  refine ⟨L₁, inferInstance, inferInstance, a, fun L' K' _ _ _ _ _ b hb j hj w' => ?_⟩
  obtain ⟨h₁, h₂⟩ := hL L' K' b hb
  by_cases hw : ∃ w ∈ S, @IsAbovePlace2 L L' _ _ _ _ j.toAlgebra w w'
  · obtain ⟨w, hwMem13, hww'⟩ := hw
    exact h₂ w hwMem13 j hj w' hww'
  · exact h₁ j hj w' fun w hwMem13 hww' => hw ⟨w, hwMem13, hww'⟩

end ArithmeticCore.AbelianHeights2.Neron2.thetaFormIdealBound
