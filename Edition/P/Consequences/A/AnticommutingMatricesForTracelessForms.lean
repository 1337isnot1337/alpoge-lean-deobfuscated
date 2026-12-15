/- Reading edition
For an anisotropic traceless J and p ≥ 5, constructs an invertible K anticommuting with J
such that 1 + K is invertible, non scalar, with nonzero trace and trace orthogonal to
multiples of J.
-/

module
public import P.Consequences.C.CentralizerOfAnisotropicTracelessMatrix

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private lemma natCast_ne_zero_of_lt {n : ℕ} (hn : 0 < n) (h : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => absurd (Nat.le_of_dvd hn hd) (by omega)

private lemma two_ne_zero_of_ne_two (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have h := (Fact.out : p.Prime).two_le
  exact_mod_cast natCast_ne_zero_of_lt (p := p) (n := 2) (by norm_num) (by omega)

private lemma entry_one_one_eq_neg (hIndexJ : IsAnisotropicTraceless J) : J 1 1 = -J 0 0 := by
  have h := hIndexJ.1
  rw [Matrix.trace_fin_two] at h
  linear_combination h

private lemma offdiag_product_ne_zero (hIndexJ : IsAnisotropicTraceless J) : J 0 1 * J 1 0 ≠ 0 := by
  intro h0
  apply hIndexJ.2 (J 0 0)
  rw [Matrix.det_fin_two, entry_one_one_eq_neg hIndexJ]
  linear_combination -h0

private lemma one_apply_zero_one : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0 :=
  Matrix.one_apply_ne (by decide)

private lemma one_apply_one_zero : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 :=
  Matrix.one_apply_ne (by decide)

theorem IsAnisotropicTraceless.one_add_nondegenerate (hIndexJ : IsAnisotropicTraceless J) (hp : p ≠ 2) :
    (1 + J).det ≠ 0 ∧ (1 + J).trace ≠ 0 ∧ ¬ IsScalarMatrix (1 + J) := by
  have hEntryNeg := entry_one_one_eq_neg hIndexJ
  refine ⟨?_, ?_, ?_⟩
  · have e : (1 + J).det = 1 ^ 2 + J.det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, one_apply_zero_one, one_apply_one_zero, hEntryNeg]
      ring
    rw [e]
    exact hIndexJ.2 1
  · have e : (1 + J).trace = 2 := by
      rw [Matrix.trace_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, hEntryNeg]
      ring
    rw [e]
    exact two_ne_zero_of_ne_two hp
  · rintro ⟨s, hs⟩
    have e := congrFun (congrFun hs 0) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_zero_one, smul_eq_mul, mul_zero,
      zero_add] at e
    exact offdiag_product_ne_zero hIndexJ (by rw [e, zero_mul])

theorem IsAnisotropicTraceless.trace_adjugate_one_add_zero (hIndexJ : IsAnisotropicTraceless J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : α * J = -(J * α)) : (α.adjugate * (1 + J)).trace = 0 := by
  have hEntryNeg := entry_one_one_eq_neg hIndexJ
  have hEntry00 := congrFun (congrFun h 0) 0
  have hEntry01 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, hEntryNeg] at hEntry00 hEntry01
  have hTraceZero : α 0 0 + α 1 1 = 0 := by
    have e : J 0 1 * (α 0 0 + α 1 1) = 0 := by linear_combination hEntry01
    exact (mul_eq_zero.1 e).resolve_left (left_ne_zero_of_mul (offdiag_product_ne_zero hIndexJ))
  rw [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply_eq,
    one_apply_zero_one, one_apply_one_zero, hEntryNeg, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  linear_combination (1 + J 0 0) * hTraceZero - hEntry00

private lemma exists_anticommuting_of_param (hIndexJ : IsAnisotropicTraceless J) (h2 : (2 : ZMod p) ≠ 0) (t : ZMod p)
    (ht : t ≠ 0) (h1 : 1 + t ^ 2 * (J 0 1 * J 1 0) ≠ 0) :
    ∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K) ∧ (1 + K).det ≠ 0 ∧ (1 + K).trace ≠ 0 ∧
      ¬ IsScalarMatrix (1 + K) ∧ ∀ y : ZMod p, ((y • J).adjugate * (1 + K)).trace = 0 := by
  have hEntryNeg := entry_one_one_eq_neg hIndexJ
  have hbc := offdiag_product_ne_zero hIndexJ
  refine ⟨!![0, t * J 0 1; -(t * J 1 0), 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (!![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
        t ^ 2 * (J 0 1 * J 1 0) := by
      rw [Matrix.det_fin_two_of]
      ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero 2 ht) hbc
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hEntryNeg] <;> ring
  · have e : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
        1 + t ^ 2 * (J 0 1 * J 1 0) := by
      rw [Matrix.det_fin_two]
      simp
      ring
    rw [e]
    exact h1
  · have e : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).trace = 2 := by
      rw [Matrix.trace_fin_two]
      simp
      norm_num
    rw [e]
    exact h2
  · rintro ⟨s, hs⟩
    have e := congrFun (congrFun hs 0) 1
    have e1 : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = t * J 0 1 := by
      simp
    have e2 : (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) 0 1 = 0 := by
      simp
    rw [e1, e2] at e
    exact mul_ne_zero ht (left_ne_zero_of_mul hbc) e
  · intro y
    rw [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hEntryNeg]
    ring

theorem IsAnisotropicTraceless.exists_anticommuting_witness (hIndexJ : IsAnisotropicTraceless J) (hp : 5 ≤ p) :
    ∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K) ∧ (1 + K).det ≠ 0 ∧ (1 + K).trace ≠ 0 ∧
      ¬ IsScalarMatrix (1 + K) ∧ ∀ y : ZMod p, ((y • J).adjugate * (1 + K)).trace = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_ne_two (by omega)
  by_cases h1 : 1 + J 0 1 * J 1 0 = 0
  · refine exists_anticommuting_of_param hIndexJ h2 2 h2 ?_
    intro h0
    have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_lt (by norm_num) (by omega)
    apply h3
    push_cast
    linear_combination 4 * h1 - h0
  · exact exists_anticommuting_of_param hIndexJ h2 1 one_ne_zero (by rwa [one_pow, one_mul])

end ArithmeticResults.DegreeTheory
