import RationalAbc.LocalEstimate.JetSubstitution
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Tactic.LinearCombination

/-!
# How a projective coordinate change moves each node

The chosen vector for a projective point transforms up to a nonzero
scalar. In node coordinates that vector is sent to the second axis.
Thus the coordinate change in these local frames is lower triangular.
JetDenominator will use the entry H 0 0 to scale the node factor.
For a GL₂ action we prove Moves after mapping both points and matrix
entries by a field endomorphism. JetCovariance uses inverse Frobenius.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial Matrix
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps

variable {K : Type} [Field K]

-- Project 11 · P.M86677 · lines 41–42 and 47–49
theorem det_nodeMatrix (s : OnePoint K) : (nodeMatrix s).det = 1 := by
  cases s <;> simp [nodeMatrix]

theorem vanishes_at_node (v s : OnePoint K) :
    nodeMatrix v 0 0 * (representative s).1 + nodeMatrix v 0 1 * (representative s).2 = 0 ↔ v = s := by
  cases v <;> cases s <;> simp [nodeMatrix, representative, add_neg_eq_zero, eq_comm]

-- Project 11 · P.M86677 · lines 55–69
theorem move_representative [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) :
    ∃ c : K, c ≠ 0 ∧ onPair γ.1 (representative s) = c • representative (γ • s) := by
  have det : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by simpa [Matrix.det_fin_two] using γ.det_ne_zero
  unfold onPair
  cases s with
  | infty =>
    rw [OnePoint.smul_infty_eq_ite]
    split_ifs with h
    · exact ⟨γ 0 0, fun h' => det (by simp [h, h']), by simp [representative, h]⟩
    · exact ⟨γ 1 0, h, by simp [representative, mul_div_cancel₀ _ h]⟩
  | coe a =>
    rw [OnePoint.smul_some_eq_ite]
    split_ifs with h
    · refine ⟨γ 0 0 * a + γ 0 1, fun h' => det ?_, by simp [representative, h]⟩
      linear_combination γ 0 0 * h - γ 1 0 * h'
    · exact ⟨γ 1 0 * a + γ 1 1, h, by simp [representative, mul_div_cancel₀ _ h]⟩

private theorem triangular {A : Matrix (Fin 2) (Fin 2) K} {s : OnePoint K}
    (det : A.det ≠ 0) (zero : A 0 0 * (representative s).1 + A 0 1 * (representative s).2 = 0) :
    ∃ H : Matrix (Fin 2) (Fin 2) K, H 0 1 = 0 ∧ H 0 0 ≠ 0 ∧ A = H * nodeMatrix s := by
  rw [Matrix.det_fin_two] at det
  cases s with
  | infty =>
    change A 0 0 * 1 + A 0 1 * 0 = 0 at zero
    simp only [mul_one, mul_zero, add_zero] at zero
    refine ⟨!![A 0 1, 0; A 1 1, -A 1 0], rfl, fun h => det ?_, ?_⟩
    · change A 0 1 = 0 at h
      simp [zero, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nodeMatrix, Matrix.mul_apply, Fin.sum_univ_two, zero]
  | coe t =>
    change A 0 0 * t + A 0 1 * 1 = 0 at zero
    have eq : A 0 1 = -(A 0 0 * t) := by rw [eq_neg_iff_add_eq_zero, add_comm]; simpa using zero
    refine ⟨!![A 0 0, 0; A 1 0, A 1 0 * t + A 1 1], rfl, fun h => det ?_, ?_⟩
    · change A 0 0 = 0 at h
      simp [eq, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nodeMatrix, Matrix.mul_apply, Fin.sum_univ_two, eq] <;> ring

/-- Invertible g sends each representative of σ v to a nonzero multiple of that of τ v. -/
def Moves (g : Matrix (Fin 2) (Fin 2) K) (σ τ : OnePoint K → OnePoint K) : Prop :=
  g.det ≠ 0 ∧ ∀ v, ∃ c : K, c ≠ 0 ∧ onPair g (representative (σ v)) = c • representative (τ v)

theorem Moves.local_matrix {g : Matrix (Fin 2) (Fin 2) K} {σ τ : OnePoint K → OnePoint K}
    (h : Moves g σ τ) (v : OnePoint K) :
    ∃ H : Matrix (Fin 2) (Fin 2) K, H 0 1 = 0 ∧ H 0 0 ≠ 0 ∧
      nodeMatrix (τ v) * g = H * nodeMatrix (σ v) := by
  refine triangular (by rw [det_mul, det_nodeMatrix, one_mul]; exact h.1) ?_
  obtain ⟨c, _, eq⟩ := h.2 v
  have zero := (vanishes_at_node (τ v) (τ v)).2 rfl
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  simp only [onPair, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at x y
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  linear_combination nodeMatrix (τ v) 0 0 * x + nodeMatrix (τ v) 0 1 * y + c * zero

theorem moves_map [DecidableEq K] (γ : GL (Fin 2) K) (φ : K →+* K) :
    Moves (γ.1.map φ) (OnePoint.map φ) (fun v => OnePoint.map φ (γ • v)) := by
  have rep (s : OnePoint K) : representative (OnePoint.map φ s) =
      (φ (representative s).1, φ (representative s).2) := by
    cases s <;> simp [representative]
  constructor
  · change (φ.mapMatrix γ.1).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff φ φ.injective).2 γ.det_ne_zero
  intro s
  obtain ⟨c, hc, eq⟩ := move_representative γ s
  refine ⟨φ c, (map_ne_zero_iff φ φ.injective).2 hc, ?_⟩
  have h := congrArg (Prod.map φ φ) eq
  rw [rep, rep]
  simpa [onPair, Prod.map, map_add, map_mul] using h

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
