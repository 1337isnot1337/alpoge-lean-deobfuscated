/- Reading edition
Shows that unit-indexed families inherit nondegeneracy, near-residue bounds, and cone
values. Lifts commute with renamings, and both near-residue and permutation-encoding
predicates are preserved under renaming.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
public import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.AuxiliaryBounds.N.NondegeneratePairToolkit
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.RenamingEquivariance2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nondegenerate_unit_family2 {Γ : Type} [Fintype Γ] {E : SampleDomain → Γ} (h : Uniform2 E) : Uniform2 fun o (_ : Unit) => E o := by
  have h' := Locality.nondegenerate_comp_equiv h (Equiv.funUnique Unit Γ).symm
  convert h' using 1
  funext o u
  rfl

theorem bounds_of_nearResidues {w : Setup2 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} {V : SampleDomain → 𝓞 L} (h : w.nearResidues P n τ E V) :
    w.Bounds5 P n τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨nondegenerate_unit_family2 h.1, fun _ => h.2⟩

theorem cone_unit_family_eq (w : ZeroEstimates.Setup2) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : Unit → SampleDomain → ZMod ((P : ℕ) ^ n)) : w.coneSum2 P n (fun _ : Unit => a) E = w.cone2 P n a (E ()) := by
  unfold ZeroEstimates.Setup2.coneSum2 coneSum
  simp [Finset.univ_unique, box_zero]

theorem cone_unit_const_eq (w : ZeroEstimates.Setup2) (P : Nat.Primes) (n : ℕ) (a : ℕ → ℝ → ℝ≥0)
    (E : SampleDomain → ZMod ((P : ℕ) ^ n)) : w.coneSum2 P n (fun _ : Unit => a) (fun _ => E) = w.cone2 P n a E := by
  simp [ZeroEstimates.Setup2.coneSum2, coneSum, box_zero]

theorem lift_eq_reduce_of_mem (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (y : w.W.M.F) :
    w.reduce2 P y = w.restrictValue (w.primePoint P hP) y := by
  unfold Setup2.reduce2
  rw [dif_pos hP]
  rfl

theorem lift_smul_comm (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (g : RenamingGroup) (y : w.W.M.F) :
    w.reduce2 P (g • y) = g • w.reduce2 P y := by
  rw [lift_eq_reduce_of_mem w hP, lift_eq_reduce_of_mem w hP]
  exact LocalExpansionData.reduce_action _ _ g y

theorem nearResidues_rename_inv {w : Setup2 L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} {V : SampleDomain → 𝓞 L} (hV : Loc V) (g : RenamingGroup)
    (h : w.nearResidues P n τ E (rename2 g V)) : w.nearResidues P n τ (rename2 g⁻¹ E) V := by
  refine ⟨h.1.rename2 g⁻¹, ?_⟩
  have hA : Loc fun o => E o ≠ w.primePowerReduction P n (rename2 g V o) := by
    obtain ⟨I, hI⟩ := h.1.1
    obtain ⟨J, hDependsJ⟩ := hV.rename2 g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E o = E o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : rename2 g V o = rename2 g V o' :=
      hDependsJ fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun o => rename2 g⁻¹ E o ≠ w.primePowerReduction P n (V o)) = rename2 g⁻¹ (fun o => E o ≠ w.primePowerReduction P n (rename2 g V o)) := by
    conv_lhs => rw [← Locality.rename_rename_inv g⁻¹ V, inv_inv]
    rfl
  rw [e, prob_rename g⁻¹ hA]
  exact h.2

theorem encodesPermutation_rename (w : Setup2 L) {ω : PrimeWeights2} (hω : w.Support2 ω) {n : ℕ} {a : ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, IsDecreasingProfile n a) {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : SampleDomain → ResidueVector w.D q} (hX : Uniform2 X)
    {x : w.W.M.F} {e τ ε : ℝ} (h : w.EncodesPermutation ω n a β X x e τ ε) (g : RenamingGroup) :
    w.EncodesPermutation ω n a β (rename2 g X) (g • x) e τ ε := by
  have hV : Loc (w.galoisIntegerLift β X) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun o o' ho => by
      have h' : X o = X o' := hI ho
      simp only [Setup2.galoisIntegerLift, h']⟩
  refine PrimeWeights2.ForMostGoodPrimes.mono ω h le_rfl fun P hP hQ E hE => ?_
  have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
  have hSp : P ∈ w.SubFamily := hω (Finset.mem_coe.2 hP)
  have hInvAction : w.nearResidues P n τ (rename2 g⁻¹ E) (w.galoisIntegerLift β X) := nearResidues_rename_inv hV g hE
  have hU : Uniform2 fun o (_ : Unit) => rename2 g⁻¹ E o := nondegenerate_unit_family2 hInvAction.1
  have hm := w.toBase5.smul_conePoint_eq_rename P h7 (fun _ : Unit => ha P hP) g hU
  rw [cone_unit_family_eq, cone_unit_family_eq] at hm
  simp only [Locality.rename_rename_inv] at hm
  rw [lift_smul_comm w hSp, ← hm]
  calc _ = dist (w.reduce2 P x) (w.toBase5.cone2 P n a (rename2 g⁻¹ E)) := _root_.dist_smul g _ _
    _ ≤ e := hQ _ hInvAction

end ZeroEstimates.Field.Quantitative2.RenamingEquivariance2
