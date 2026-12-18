/- Reading edition
For finite indices over an infinite field of prime characteristic p, constructs Witt
duality data independent of D and the target algebra. Every Witt representation
vanishing on terms with some level-k slot degree ≥ p^(D+k+1) then admits a lift.
-/

module
public import P.CoordinateModels.D.DualProjectionForProductElement
public import P.CoordinateModels.L.LiftsOfBoundedWittRepresentations

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

theorem exists_wittDualityData_and_lift (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (K : Type) [Field K]
    [CharP K p] [Infinite K] : ∃ π e, WittDualityData p dep K π e ∧ ∀ (E : Type) [Ring E] [Algebra K E] (D : ℕ)
      (t : WittMultiIndex (slotLengths dep) →₀ E), IsWittRepresentation p K t → (∀ I (β : CoordIndex dep),
          p ^ (D + β.1.2 + 1) ≤ slotDegree p I β → t I = 0) →
      ∃ ϱ ν, Lift p K D t e ϱ ν := by
  obtain ⟨c, hc⟩ := exists_witt_character_sequence (p := p)
  obtain ⟨π, hπ⟩ := exists_dual_projection (dep := dep) hc K
  exact ⟨π, _, hπ, fun E _ _ D t ht hVanish => nonempty_lift_int hc D ht hVanish⟩

end AuxiliaryTheory.CoordinateModels.WittPolynomials
