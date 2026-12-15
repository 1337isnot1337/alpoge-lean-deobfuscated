/- Reading edition
Proves that nondegeneracy transfers between two maps into finite types of equal
cardinality whenever the two maps induce identical fiber equivalence relations on points.
-/

module

public import P.Zeta.A.AdjacentStepIndexDecomposition
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination

@[expose] public section

noncomputable section
namespace ZetaTheory.ZeroDensityData2.Auxiliary28.AdjacentStep
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem nondegenerate_of_same_fibers {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Uniform2 Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : Uniform2 Z' := by
  choose g hg using hDataZ.surjective
  have hZ' : Z' = (fun x => Z' (g x)) ∘ Z := funext fun ω => ((h _ _).1 (hg (Z ω))).symm
  have hinj : Function.Injective fun x => Z' (g x) := fun x y hxy =>
    calc x = Z (g x) := (hg x).symm
      _ = Z (g y) := (h _ _).2 hxy
      _ = y := hg y
  rw [hZ']
  exact DigitPartitions.nondegenerate_comp_bijective hDataZ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hc⟩)

end ZetaTheory.ZeroDensityData2.Auxiliary28.AdjacentStep

end
