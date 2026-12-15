import RationalAbc.LocalEstimate.JetPullback

/-!
# Pulling back the denominator and the evaluated jets

With common radius R, homogenize to twice R times the node count.
The ordinary degree can be lower when ∞ is a node. Each linear factor
changes by a nonzero scalar. Their product changes by one scalar
independent of the query. We can cancel this number in a subspace
even when the value of the denominator at the query is zero.

For the expression of P.M91655 lines 28–35 we prove one inclusion.
JetCovariance uses the inverse matrix for the reverse inclusion.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial Matrix RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

private theorem denominator_data (N : Finset (OnePoint K)) (σ : OnePoint K → OnePoint K) (R : ℕ) :
    (denominator N σ R).natDegree ≤ 2 * (N.card * R) ∧
    ∀ p : K × K, homogeneousAt p (2 * (N.card * R)) (denominator N σ R) =
      ∏ v ∈ N, (nodeMatrix (σ v) 0 0 * p.1 + nodeMatrix (σ v) 0 1 * p.2) ^ (2 * R) := by
  classical
  induction N using Finset.induction_on with
  | empty => simp [denominator, homogeneousAt_sum]
  | @insert v N hv ih =>
    have prod : denominator (insert v N) σ R =
        linearForm (nodeMatrix (σ v)) 0 ^ (2 * R) * denominator N σ R := Finset.prod_insert hv
    rw [prod, Finset.card_insert_of_notMem hv, show 2 * ((N.card + 1) * R) = 2 * R + 2 * (N.card * R) by ring]
    have h := degree_linearForm_pow (nodeMatrix (σ v)) 0 (2 * R)
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add h ih.1), fun p => ?_⟩
    rw [homogeneousAt_mul p h ih.1, homogeneousAt_linearForm_pow, ih.2, Finset.prod_insert hv]

variable {g : Matrix (Fin 2) (Fin 2) K} {σ τ : OnePoint K → OnePoint K}
  (h : Moves g σ τ) (N : Finset (OnePoint K)) (R : ℕ)
  (z : OnePoint K → LatticeFiltration (M.Sub Unit))

include h in
theorem Moves.denominator_scalar :
    ∃ c : K, c ≠ 0 ∧ ∀ p, homogeneousAt (onPair g p) (2 * (N.card * R)) (denominator N τ R) =
      c * homogeneousAt p (2 * (N.card * R)) (denominator N σ R) := by
  choose H zero nz factor using h.local_matrix
  refine ⟨∏ v ∈ N, (H v 0 0) ^ (2 * R), Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (nz v), fun p => ?_⟩
  rw [(denominator_data N τ R).2, (denominator_data N σ R).2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have row (j : Fin 2) : nodeMatrix (τ v) 0 0 * g 0 j + nodeMatrix (τ v) 0 1 * g 1 j =
      H v 0 0 * nodeMatrix (σ v) 0 j := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, zero v] using congrFun₂ (factor v) 0 j
  rw [← mul_pow]
  apply congrArg (fun x : K => x ^ (2 * R))
  simp only [onPair]
  linear_combination p.1 * row 0 + p.2 * row 1

private theorem evaluation_scale (p : K × K) (c : K) (e : ℕ) :
    evaluation (c • p) e = c ^ (e - 1) • evaluation p e := by
  ext u j
  simp only [evaluation, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, Matrix.smul_apply]
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (show (j : ℕ) ≤ e - 1 by omega)]

variable [Infinite K]
include h

theorem Moves.pull_coefficients (e : ℕ) :
    (coefficients N τ R ⊥ (fun v => (z v).step) e).map (changeMatrix g e) ≤
      coefficients N σ R ⊥ (fun v => (z v).step) e := by
  let d := N.card * R
  let m := min e (2 * d + 1)
  let A := span N τ R ⊥ (fun v => (z v).step) m (e + 2 * d)
  obtain ⟨c, hc, eq⟩ := h.denominator_scalar N R
  have comm := change_multiply g e (denominator_data N τ R).1 (denominator_data N σ R).1 c eq
  have inc := Sub.map_mono2 (changeMatrix g (e + 2 * d))
    (Sub.map_comap_le (multiply (denominator N τ R) e (e + 2 * d)) A)
  rw [Sub.map_map, comm, Sub.map_smul_of_isUnit hc.isUnit] at inc
  rw [coefficients, coefficients, ← Sub.map_le_iff_le_comap3, Sub.map_map]
  exact inc.trans (h.pull_span N R z (show m ≤ e + 2 * d from (min_le_left _ _).trans (Nat.le_add_right _ _)))

theorem Moves.pull_output (s : OnePoint K) (a : ℝ) :
    output N τ R ⊥ (fun v => (z v).step) s a ≤ output N σ R ⊥ (fun v => (z v).step) s a := by
  let e := (((N.card * R : ℕ) : ℤ) - ⌈a⌉ + 1).toNat
  obtain ⟨c, hc, eq⟩ := h.2 s
  have move : evaluation (representative (σ s)) e * changeMatrix g e =
      evaluation (onPair g (representative (σ s))) e := evaluation_changeMatrix g _ e
  have inc := Sub.map_mono2 (evaluation (representative (σ s)) e) (h.pull_coefficients N R z e)
  rw [Sub.map_map, move, eq, evaluation_scale, Sub.map_smul_of_isUnit (hc.isUnit.pow _)] at inc
  simpa only [output, sup_bot_eq] using inc

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
