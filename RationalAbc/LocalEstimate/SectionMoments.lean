import RationalAbc.LocalEstimate.SectionSpecialization
import RationalAbc.IntegralMoment

/-!
# The first moment from a terminal section count

Project 11, P.M07097:46–55, P.M24916:55–61 and P.M35098:96–98.
Sum the dimension jumps of the section spaces. At order 2R, the
constraint matrix has as many rows as columns. If it is onto, the
length of the section space is the length of the constraint box.

Assume the jump formula at every order and terminal surjectivity.
Comparing moments uses preservation of the total value and the
lengths of the box and of the reduced output steps.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel.Sub
open Preliminary.Exchange.ProjectiveInterpolation

variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {G : ValuedSpace.{0} ℚ}
  {R : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The dimension count at the last order does not require an
inverse matrix. Surjectivity makes the image of the graph matrix full. -/
theorem terminal_length (Λ : M.Sub κ) (t : Matrix κ (Fin (2 * R)) K)
    (card : Fintype.card κ = 2 * R) (onto : (⊤ : M.Sub (Fin (2 * R))).map t = ⊤) :
    subspaceLength (M := M) (Λ.comap2 t) = subspaceLength Λ := by
  have rank := length_graphDomain t Λ
  rw [graphMatrix, map_blockSum_fromCols, onto, top_sup_eq, length_top, Fintype.card_fin, card] at rank
  exact (add_left_cancel rank).symm

theorem moment_eq_box (Λ : M.Sub κ) (t : ∀ e, Matrix κ (Fin e) K)
    (card : Fintype.card κ = 2 * R) (onto : (⊤ : M.Sub (Fin (2 * R))).map (t (2 * R)) = ⊤)
    {x : LatticeFiltration (M.Sub Unit)} (hx : IntegralLevels x R)
    (jump : ∀ j : ℕ, val (x.step (R - j)) =
      subspaceLength (M := M) (Λ.comap2 (t (j + 1))) - subspaceLength (M := M) (Λ.comap2 (t j))) :
    x.firstMoment + R * M.totalValue = subspaceLength Λ := by
  have zero : subspaceLength (M := M) (Λ.comap2 (t 0)) = 0 := by
    have le := (length_strictMono (M := M)).monotone
      (le_top : Λ.comap2 (t 0) ≤ (⊤ : M.Sub (Fin 0)))
    rw [length_top, Fintype.card_fin, Nat.cast_zero, zero_mul] at le
    exact le_antisymm le ENNReal.toReal_nonneg
  exact (moment_of_dimensions hx (fun e => subspaceLength (M := M) (Λ.comap2 (t e))) zero jump).trans
    (terminal_length Λ (t (2 * R)) card onto)

/-- Use integral levels, step agreement at every real level and equal total values. -/
theorem FieldReduction.moment (D : FieldReduction G M)
    {y₀ : LatticeFiltration (G.Sub Unit)} {y : LatticeFiltration (M.Sub Unit)}
    (h₀ : IntegralLevels y₀ R) (h : IntegralLevels y R)
    (steps : ∀ a, D.red Unit (y₀.step a) = y.step a) :
    y.firstMoment = y₀.firstMoment := by
  have eq : y.firstMoment + R * M.totalValue = y₀.firstMoment + R * G.totalValue := by
    rw [← totalValue_unit (M := M), ← totalValue_unit (M := G), h.firstMoment_sum, h₀.firstMoment_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← steps, val_eq_dim, val_eq_dim, D.length]
  rw [D.same] at eq
  exact add_right_cancel eq

omit [DecidableEq κ] in
/-- The second count is stated directly on the reduction of Λ.
The application identifies that space with the new constraint box. -/
theorem FieldReduction.equal_moments (D : FieldReduction G M)
    {y₀ : LatticeFiltration (G.Sub Unit)} {x y : LatticeFiltration (M.Sub Unit)}
    (h₀ : IntegralLevels y₀ R) (h : IntegralLevels y R)
    (steps : ∀ a, D.red Unit (y₀.step a) = y.step a) (Λ : G.Sub κ)
    (below : y₀.firstMoment + R * G.totalValue = subspaceLength Λ)
    (above : x.firstMoment + R * M.totalValue = subspaceLength (D.red κ Λ)) :
    x.firstMoment = y.firstMoment := by
  rw [D.moment h₀ h steps]
  rw [D.length] at above
  rw [D.same] at below
  exact add_right_cancel (above.trans below.symm)

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
