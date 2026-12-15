/- Reading edition
Defines mutually inverse transformations adding or subtracting a distinguished coordinate
on a selected subset and proves a common flat cone exists for suitable gathered families.
-/

module

public import P.Zeta.P.PairExtensionGatherAndReduction
public import P.ZeroEstimates.N.NondegenerateCoordinatePairs

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.SelectedCoordinateShears
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def addBaseOn {D μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) (v : ∀ i, ResidueVector D (q i)) :
    ∀ i, ResidueVector D (q i)
  | none => v none
  | some k => if k ∈ S then v (some k) + fun j => (((v none j).val : ℕ) : ZMod (q (some k))) else v (some k)

def subBaseOn {D μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) (v : ∀ i, ResidueVector D (q i)) :
    ∀ i, ResidueVector D (q i)
  | none => v none
  | some k => if k ∈ S then v (some k) - fun j => (((v none j).val : ℕ) : ZMod (q (some k))) else v (some k)

def addBaseOnEquiv (D : Type) {μ : Type} [DecidableEq μ] (S : Finset μ) (q : Option μ → ℕ) :
    (∀ i, ResidueVector D (q i)) ≃ (∀ i, ResidueVector D (q i)) where
  toFun := addBaseOn S q
  invFun := subBaseOn S q
  left_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => by_cases hk : k ∈ S <;> simp [addBaseOn, subBaseOn, hk]
  right_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => by_cases hk : k ∈ S <;> simp [addBaseOn, subBaseOn, hk]

theorem gather_family_has_common_flat_cone (E : ZeroDensityData2 L) {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} (a : ν → GaloisWeightFamily L)
    (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (hF : ∀ i, E.SizeParams m (a i) (q i))
    (hU : E.jointlyNondegenerate X) : MixedLift.HasCommonFlatCone Finset.univ fun i => E.ℛ.evalOrZero (a i) (q i) (X i) := by
  have := E.w.isDense
  obtain ⟨hUFirst, hUSecond⟩ := (nondegenerate_family_iff (E := fun i => X i)).1 hU
  have hN : ∀ i, InFixedPolar (E.ℛ.evalOrZero (a i) (q i) (X i)) ∧ Invariant2 (X i) (E.ℛ.evalOrZero (a i) (q i) (X i)) := fun i =>
    ⟨E.ℛ.outputNode _ (PairExtension.shift_chain_of_integer_lifts E (hF i)) (hF i).2.2.2.2 (hUFirst i),
      E.ℛ.fix _ (PairExtension.shift_chain_of_integer_lifts E (hF i)) (hF i).2.2.2.2 (hUFirst i)⟩
  let Z : ν → SampleDomain → (Σ i, ResidueVector E.w.D (q i)) := fun i ω => ⟨i, X i ω⟩
  have hfix : ∀ i, Invariant2 (Z i) (E.ℛ.evalOrZero (a i) (q i) (X i)) := by
    intro i g hg
    apply (hN i).2 g
    funext ω
    have h1 := congrFun hg ω
    exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2
  have hXUniv : mutuallyIndep fun i : (Finset.univ : Finset ν) => X i.1 := by
    refine ⟨fun i => hUSecond.1 i.1, fun cc => ?_⟩
    have h1 := hUSecond.2 (fun i => cc ⟨i, Finset.mem_univ i⟩)
    have e1 : (fun ω => ∀ α : (Finset.univ : Finset ν), X α.1 ω = cc α) =
        fun ω => ∀ i, X i ω = cc ⟨i, Finset.mem_univ i⟩ := by
      funext ω
      exact propext ⟨fun h i => h ⟨i, Finset.mem_univ i⟩, fun h α => h α.1⟩
    rw [e1, h1]
    exact (Fintype.prod_equiv (Equiv.subtypeUnivEquiv (fun i => Finset.mem_univ i))
      (fun α => prob fun ω => X α.1 ω = cc α) _ (fun α => rfl)).symm
  have hZUniv : mutuallyIndep fun i : (Finset.univ : Finset ν) => Z i :=
    ZeroEstimates.mutuallyIndep_comp hXUniv (fun α x => (⟨α.1, x⟩ : Σ i, ResidueVector E.w.D (q i)))
  exact MixedLift.hasCommonFlatCone_of_indep hZUniv (fun i _ => ⟨(hN i).1, hfix i⟩)

end ZetaTheory.ZeroDensityData2.SelectedCoordinateShears

end
