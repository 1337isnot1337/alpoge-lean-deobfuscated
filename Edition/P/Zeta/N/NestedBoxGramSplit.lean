/- Reading edition
Shows that for a nondegenerate triple of box coordinates, a nested sum pairs with the
combined evaluation to give its squared norm, and that this norm equals the norm at the
first coordinate.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.T.ThreeLevelErrorAssembly
public import P.Zeta.I.IndependentSumGram
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

variable {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem split {Q₂ Q smallModulus : ℕ} [NeZero Q₂] [NeZero Q] [NeZero smallModulus]
    (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂)) (y₀ : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus))
    (y₁ : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q)) (A : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q₂)
    (B' : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => Q) (Z : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => smallModulus)
    (hU : Uniform2 fun o => (A o, (B' o, Z o))) :
    pairing2 (y.Y A ⊞₂ (y₀.Y Z ⊞₂ partitionValue w.A.toEquivariantModel B')) (y.Y A ⊞₂ y₁.Y (fun o => liftAdd (B' o) (Z o))) = norm2 (y.Y A) ^ 2 + pairing2 (y₀.Y Z ⊞₂ partitionValue w.A.toEquivariantModel B') (y₁.Y (fun o => liftAdd (B' o) (Z o))) ∧
      pairing2 (y.Y A ⊞₂ (y₀.Y Z ⊞₂ partitionValue w.A.toEquivariantModel B')) (y.Y A) = norm2 (y.Y A) ^ 2 ∧
      pairing2 (y.Y (fun o => liftAdd (A o) (liftAdd (B' o) (Z o))) ⊞₂ (y₀.Y Z ⊞₂ partitionValue w.A.toEquivariantModel B')) (y.Y (fun o => liftAdd (A o) (liftAdd (B' o) (Z o)))) = norm2 (y.Y (fun o => liftAdd (A o) (liftAdd (B' o) (Z o)))) ^ 2 ∧
      norm2 (y.Y (fun o => liftAdd (A o) (liftAdd (B' o) (Z o)))) = norm2 (y.Y A) := by
  obtain ⟨hA, hV, hI⟩ := nondegenerate_pair_iff.1 hU
  obtain ⟨hB, hZNondeg, -⟩ := nondegenerate_pair_iff.1 hV
  have hBZNondeg : Uniform2 fun o => liftAdd (B' o) (Z o) :=
    nondegenerate_add_comp (A := B') (V := Z) hV fun z α => ((z α).val : ZMod Q)
  have hU' : Uniform2 fun o => (liftAdd (A o) (liftAdd (B' o) (Z o)), (B' o, Z o)) := by
    refine Uniform2.of_same_fibers hU fun ω ω' => ?_
    constructor
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨by rw [h1, h2, h3], h2, h3⟩
    · intro h
      simp only [Prod.mk.injEq] at h ⊢
      obtain ⟨h1, h2, h3⟩ := h
      refine ⟨?_, h2, h3⟩
      funext α
      have := congrFun h1 α
      simp only [liftAdd] at this
      rw [h2, h3] at this
      exact add_right_cancel this
  obtain ⟨hA', -, hI'⟩ := nondegenerate_pair_iff.1 hU'
  have hZDetByPair : determinedBy Z (fun o => (B' o, Z o)) := fun ω ω' h => congrArg Prod.snd h
  have hBDetByPair : determinedBy B' (fun o => (B' o, Z o)) := fun ω ω' h => congrArg Prod.fst h
  have hBZDetByPair : determinedBy (fun o => liftAdd (B' o) (Z o)) (fun o => (B' o, Z o)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [h.1, h.2]
  have hs : Invariant2 (fun o => (B' o, Z o)) (y₀.Y Z ⊞₂ partitionValue w.A.toEquivariantModel B') :=
    (stabilizer_fixed_closed_subcone _).1.box _ (_root_.ZetaTheory.PrimePowerApproximation.IndependentSums.fixed_by_stabilizer_of_determined_by hZDetByPair (y₀.fix Z hZNondeg)) _ (_root_.ZetaTheory.PrimePowerApproximation.IndependentSums.fixed_by_stabilizer_of_determined_by hBDetByPair (partitionElement_fixedByStabilizer hB.1))
  have ht : Invariant2 (fun o => (B' o, Z o)) (y₁.Y fun o => liftAdd (B' o) (Z o)) :=
    _root_.ZetaTheory.PrimePowerApproximation.IndependentSums.fixed_by_stabilizer_of_determined_by hBZDetByPair (y₁.fix _ hBZNondeg)
  have h0 : Invariant2 (fun o => (B' o, Z o)) (0 : w.A.M.F) := (stabilizer_fixed_closed_subcone _).1.zero
  have n746359 : InFixedPolar (y.Y A) := polar_of_mean_zero_of_dimensionProduct w.A.prod (y.mean A hA)
  have hSelfBoxPolar : InFixedPolar (y.Y A ⊞₂ y.Y A) := polar_of_mean_zero_of_dimensionProduct w.A.prod (by rw [Filtration2.degree_box, y.mean A hA, add_zero])
  have hYMean : InFixedPolar (y.Y fun o => liftAdd (A o) (liftAdd (B' o) (Z o))) := polar_of_mean_zero_of_dimensionProduct w.A.prod (y.mean _ hA')
  have hNestedBoxPolar : InFixedPolar ((y.Y fun o => liftAdd (A o) (liftAdd (B' o) (Z o))) ⊞₂
      (y.Y fun o => liftAdd (A o) (liftAdd (B' o) (Z o)))) :=
    polar_of_mean_zero_of_dimensionProduct w.A.prod (by rw [Filtration2.degree_box, y.mean _ hA', add_zero])
  have hFixA := y.fix A hA
  have hFixFull := y.fix _ hA'
  refine ⟨?_, ?_, ?_, normFromZero_eq_of_nondegenerate y _ _ hA' hA⟩
  · rw [(indep_product_formulas hI n746359 n746359 hSelfBoxPolar hFixA hFixA hs ht).2.1, inner_self]
  · have := (indep_product_formulas hI n746359 n746359 hSelfBoxPolar hFixA hFixA hs h0).2.1
    rwa [box_zero, inner_comm _ (0 : w.A.M.F), gram_zero_left4, add_zero, inner_self] at this
  · have := (indep_product_formulas hI' hYMean hYMean hNestedBoxPolar hFixFull hFixFull hs h0).2.1
    rwa [box_zero, inner_comm _ (0 : w.A.M.F), gram_zero_left4, add_zero, inner_self] at this

end ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance
