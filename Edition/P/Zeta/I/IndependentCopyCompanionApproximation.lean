/- Reading edition
Constructs a companion approximation modulo P²ʳ jointly nondegenerate with the base and
remaining copies, with disagreement bounded by τ/8.
-/

module
public import P.Zeta.C.ConfigurationDepthProfileBounds
public import P.Zeta.L.LowDigitResidueCoupling
public import P.Zeta.M.ModulusAssemblyAndReductionHelpers
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameEstimates2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def swapFirstTwoEquiv (α β γ : Type) : α × β × γ ≃ β × α × γ :=
  (Equiv.prodAssoc α β γ).symm.trans ((Equiv.prodCongr (Equiv.prodComm α β) (Equiv.refl γ)).trans
    (Equiv.prodAssoc β α γ))

theorem gram_le_of_joint_nondegeneracy : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame, ∀ j : Fin F.M,
    ∃ Ê : SampleDomain → ResidueVector E.w.D (E.P ^ (2 * F.r)),
      Uniform2 (fun ω => ((fun _ : Unit => Ê ω), (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.coords3 i.1 ω))) ∧
      prob (fun ω => Ê ω ≠ E.upper_companion (2 * F.r) (E.addLiftedResidues F.X (F.coords3 j)) ω) ≤ E.sc.τ / 8 := by
  obtain ⟨c₁, hFirstBound⟩ := exists_low_digits_coupling (L := L)
  obtain ⟨c₂, hAuxBound⟩ := nat_add_lift_and_low_digits_error_le (L := L)
  obtain ⟨c₃, hSizeBound⟩ := exists_const_size_conditions (L := L)
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE F j
  obtain ⟨-, hSizeComponent, -, -⟩ := hSizeBound E (withinBounds.mono (by simp) hE) F
  have hs₁ : E.P ^ (2 * F.r) * E.Υ ^ 2 ≤ F.q₁ := (hSizeComponent F.q₁ (by simp)).2.1
  let e : ResidueVector E.w.D F.q × (Fin F.M → ResidueVector E.w.D F.q₁) ≃
      ResidueVector E.w.D F.q₁ × (ResidueVector E.w.D F.q × ({i : Fin F.M // i ≠ j} → ResidueVector E.w.D F.q₁)) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.piSplitAt j fun _ => ResidueVector E.w.D F.q₁)).trans
      (swapFirstTwoEquiv _ _ _)
  have hSplitNondegenerate : Uniform2 (fun ω => (F.coords3 j ω, (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.coords3 i.1 ω))) := Locality.nondegenerate_comp_equiv F.exists_uniform_multiplier_of_lifts e
  obtain ⟨xCoord, hxCoord, hSplitProperty⟩ := hFirstBound E (withinBounds.mono (by simp) hE) (2 * F.r) F.q₁ (F.coords3 j) (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.coords3 i.1 ω)) hSplitNondegenerate hs₁
  let e₂ : ResidueVector E.w.D F.q₁ × (ResidueVector E.w.D F.q × ({i : Fin F.M // i ≠ j} → ResidueVector E.w.D F.q₁)) ≃
      (ResidueVector E.w.D F.q × ResidueVector E.w.D F.q₁) × ({i : Fin F.M // i ≠ j} → ResidueVector E.w.D F.q₁) :=
    (swapFirstTwoEquiv _ _ _).trans (Equiv.prodAssoc _ _ _).symm
  have hNondegPair6 : Uniform2 (fun ω => (F.X ω, F.coords3 j ω)) :=
    Locality.nondegenerate_fst_of_pair (E := fun ω => (F.X ω, F.coords3 j ω))
      (E' := fun ω => fun i : {i : Fin F.M // i ≠ j} => F.coords3 i.1 ω) (Locality.nondegenerate_comp_equiv hSplitNondegenerate e₂)
  have hq : F.q₁ * E.Υ ≤ F.q := by
    rw [F.q₁_eq]
    exact Nat.div_mul_le_self _ _
  have hAuxEstimate := (hAuxBound E (withinBounds.mono (by simp) hE) (2 * F.r) F.q F.q₁ F.X (F.coords3 j) hNondegPair6 hq).2
  let κ : ResidueVector E.w.D F.q × ({i : Fin F.M // i ≠ j} → ResidueVector E.w.D F.q₁) → ResidueVector E.w.D (E.P ^ (2 * F.r)) :=
    fun v d => (((v.1 d).val : ℤ) : ZMod (E.P ^ (2 * F.r)))
  have hres : (fun ω => xCoord ω + E.upper_companion (2 * F.r) F.X ω) = fun ω => xCoord ω + κ (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.coords3 i.1 ω) := by
    funext ω
    congr 1
    funext d
    exact ModulusAssembly.upper_companion_eq E (2 * F.r) F.X ω d
  refine ⟨fun ω => xCoord ω + E.upper_companion (2 * F.r) F.X ω, ?_, ?_⟩
  · have h1 := Uniform2.pair_add_function_of_snd (E := xCoord) (E' := fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.coords3 i.1 ω)) hxCoord κ
    have h2 : Uniform2 (pair2 (fun ω => xCoord ω + E.upper_companion (2 * F.r) F.X ω)
        (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.coords3 i.1 ω))) := by
      rw [hres]
      exact h1
    exact Locality.nondegenerate_comp_equiv h2 (Equiv.prodCongr (Equiv.funUnique Unit _).symm (Equiv.refl _))
  · have hτ : 0 ≤ E.sc.τ := E.sc.tauPos.le
    refine (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.event_measure_le_add_of_imp_or (B := fun ω => xCoord ω ≠ E.upper_companion (2 * F.r) (F.coords3 j) ω)
      (C := fun ω => E.upper_companion (2 * F.r) (E.addLiftedResidues F.X (F.coords3 j)) ω ≠
        E.upper_companion (2 * F.r) F.X ω + E.upper_companion (2 * F.r) (F.coords3 j) ω) fun ω hB hC hA => hA ?_).trans ?_
    · linarith [hSplitProperty, hAuxEstimate]
    · rw [not_not] at hB hC
      beta_reduce
      rw [hB, hC, add_comm]

end ZetaTheory.ZeroDensityData2.CopyFrameEstimates2

end
