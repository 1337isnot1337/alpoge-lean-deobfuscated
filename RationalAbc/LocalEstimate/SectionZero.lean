import RationalAbc.LocalEstimate.SectionComparison
import RationalAbc.LocalEstimate.SectionDegree

/-!
# Evaluating the section at zero

Project 11, P.M88585:15–46. Order e means e coefficients. Assume zero
is off the nodes. Multiplication by X then identifies the sections of
order e with those of order e+1 vanishing at zero. The tail projection
is its inverse on this subspace. Using the height law for the tail
bounds the degree increase by 2·wordError(2e+1), bypassing the archive's
division and splitting argument. Evaluation at zero also has entries
bounded by one, giving a defect at most 2·wordError(e+2).
-/

noncomputable section
open scoped ENNReal
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open LinearSystems LinearSystems.ValuedSpace LinearSystems.SubmoduleModel.Sub Polynomial
open Preliminary.Exchange.ProjectiveInterpolation.JetSteps

variable {G : ValuedSpace.{0} ℚ} {D : DegreeData G} {k ρ e : ℕ} {N : Fin k → ℤ}

theorem drop_initial_zero (e : ℕ) :
    selectionMatrix ℚ (Fin.succ : Fin e → Fin (e + 1)) * multiply (X : ℚ[X]) e (e + 1) = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single i.succ (fun a _ h => by simp [selectionMatrix, h])
    (by simp)]
  simp only [selectionMatrix, if_true, one_mul, multiply, Fin.val_succ, coeff_X_mul,
    coeff_X_pow, Fin.val_inj, Matrix.one_apply]

namespace AffineJet
variable (E : AffineJet G N ρ 0)

/-- Coefficients of a section of degree strictly below e. -/
abbrev space (e : ℕ) : G.Sub (Fin e) :=
  (cutBox N ρ E.z).comap2 ((rows N ρ e).map (Int.castRingHom ℚ))

/-- The subspace of sections of order e+1 vanishing at zero. -/
abbrev vanish (e : ℕ) : G.Sub (Fin (e + 1)) :=
  E.space (e + 1) ⊓ comap2 ((valueRow 0 (e + 1)).map (Int.castRingHom ℚ)) ⊥

theorem vanish_eq (away : ∀ v, ((0 : ℤ) : ℚ) ≠ (N v : ℚ)) (e : ℕ) :
    E.vanish e = (E.space e).map (multiply (X : ℚ[X]) e (e + 1)) := by
  unfold vanish space
  rw [valueRow_cast, evaluation_kernel,
    ← constraints_eq N ρ E.z E.cover E.levels (e + 1), ← constraints_eq N ρ E.z E.cover E.levels e,
    inf_comm, ← map_comap_eq2, divide_constraints N ρ _ E.z E.cover away]
  simp only [Int.cast_zero, map_zero, sub_zero]

theorem tail_exact (away : ∀ v, ((0 : ℤ) : ℚ) ≠ (N v : ℚ)) (e : ℕ) :
    let t := selectionMatrix ℚ (Fin.succ : Fin e → Fin (e + 1))
    (E.vanish e).map t = E.space e ∧ E.vanish e ⊓ comap2 t ⊥ = ⊥ := by
  dsimp only
  rw [E.vanish_eq away]
  constructor
  · rw [SubmoduleModel.Sub.map_map, drop_initial_zero, map_one2]
  · refine le_bot_iff.1 fun x hx => mem_bot2.mpr ?_
    obtain ⟨mem, ker⟩ := mem_inf2.mp hx
    obtain ⟨u, _, rfl⟩ := mem_map2.mp mem
    rw [mem_comap2, mem_bot2, ← matrixAction_mul_apply, drop_initial_zero, matrixAction_one_apply] at ker
    rw [ker, map_zero]

theorem shift_degree (law : D.Laws) (adm : D.admissible (cutBox N ρ E.z))
    (away : ∀ v, ((0 : ℤ) : ℚ) ≠ (N v : ℚ)) (e : ℕ) :
    D.degree (E.vanish e) ≤ D.degree (E.space e) + 2 * wordError (2 * e + 1) := by
  have h := (DegreeData.projection_bound law (rows N ρ (e + 1)) adm).1
  have hk : D.admissible (E.vanish e) := law.kernel (valueRow 0 (e + 1)) _ h
  let t := selectionMatrix ℤ (Fin.succ : Fin e → Fin (e + 1))
  have ht : ∀ j i, |(t j i : ℝ)| ≤ 1 := by
    intro j i
    by_cases eq : i = j.succ <;> simp [t, selectionMatrix, eq]
  have cap := law.height t _ hk 1 one_pos ht
  have bound := (DegreeData.finite_bound law t hk ∅).trans cap
  obtain ⟨image, kernel⟩ := E.tail_exact away e
  unfold t at bound
  rw [selection_map, image, kernel, law.bottom, Finset.sum_empty, Real.log_one, mul_zero,
    Fintype.card_fin, Fintype.card_fin, show e + 1 + e = 2 * e + 1 by omega] at bound
  linarith

theorem zero_defect (law : D.Laws) (adm : D.admissible (cutBox N ρ E.z)) (e : ℕ) :
    D.defect (valueRow 0 (e + 1)) (E.space (e + 1)) ≤ 2 * wordError (e + 1 + 1) := by
  have h := (DegreeData.projection_bound law (rows N ρ (e + 1)) adm).1
  have ht : ∀ j i, |(valueRow 0 (e + 1) j i : ℝ)| ≤ 1 := by
    intro j i
    rcases Nat.eq_zero_or_pos i.val with z | pos
    · simp [valueRow, z]
    · simp [valueRow, pos.ne']
  simpa only [Real.log_one, mul_zero, zero_add, Fintype.card_fin, Fintype.card_unit]
    using law.height (valueRow 0 (e + 1)) _ h 1 one_pos ht

end AffineJet
end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
