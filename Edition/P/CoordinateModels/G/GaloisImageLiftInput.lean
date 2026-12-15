/- Reading edition
States that duality data exist over infinite fields of characteristic p, and every graded
representation vanishing beyond prescribed slot degrees admits a lift.
-/

module
public import P.CoordinateModels.D.DualProjectionExistence
public import P.CoordinateModels.W.WittCharacterPolynomialLiftExistence

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

theorem galois_image_input_of_components (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (K : Type) [Field K] [CharP K p] [Infinite K] : ∃ π e, WittDualityData p dep K π e ∧ ∀ (E : Type) [Ring E]
      [Algebra K E] (D : ℕ) (t : WittMultiIndex (slotLengths dep) →₀ E), IsWittRepresentation p K t → (∀ I (β : CoordIndex dep),
        p ^ (D + β.1.2 + 1) ≤ slotDegree p I β → t I = 0) → ∃ ϱ ν, Lift p K D t e ϱ ν := by
  obtain ⟨c, hc⟩ := exists_witt_character_sequence (p := p)
  exact (exists_dual_projection (dep := dep) hc K).imp fun π hπ =>
    ⟨integerCharacterPolynomial p dep c K, hπ, fun E _ _ D t ht hMem => nonempty_lift_int hc D ht hMem⟩

end AuxiliaryTheory.CoordinateModels.WittPolynomials
