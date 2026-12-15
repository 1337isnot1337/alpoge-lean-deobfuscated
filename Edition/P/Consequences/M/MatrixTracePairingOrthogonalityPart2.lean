/- Reading edition
Establishes symmetry, bilinearity and nondegeneracy of the trace-adjugate pairing on
two-by-two matrices modulo p and evaluates its additive character sum.
-/

module
public import P.Consequences.E.ExtendedPeriodWeightsAndCoefficientBounds

@[expose] public section

namespace ArithmeticResults

open Matrix

variable {p : ℕ} [Fact p.Prime]

theorem trace_pairing_eq_entries (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    traceAdjugatePairing X Y = X 0 0 * Y 1 1 - X 0 1 * Y 1 0 - X 1 0 * Y 0 1 + X 1 1 * Y 0 0 := by
  unfold traceAdjugatePairing
  rw [Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem trace_pairing_symm (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : traceAdjugatePairing X Y = traceAdjugatePairing Y X := by
  rw [trace_pairing_eq_entries, trace_pairing_eq_entries]
  ring

theorem trace_pairing_add_left (X X' Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    traceAdjugatePairing (X + X') Y = traceAdjugatePairing X Y + traceAdjugatePairing X' Y := by
  simp only [trace_pairing_eq_entries, Matrix.add_apply]
  ring

theorem trace_pairing_add_right (X Y Y' : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    traceAdjugatePairing X (Y + Y') = traceAdjugatePairing X Y + traceAdjugatePairing X Y' := by
  simp only [trace_pairing_eq_entries, Matrix.add_apply]
  ring

theorem trace_pairing_smul_right (c : ZMod p) (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    traceAdjugatePairing X (c • Y) = c * traceAdjugatePairing X Y := by
  simp only [trace_pairing_eq_entries, Matrix.smul_apply, smul_eq_mul]
  ring

theorem trace_pairing_zero_right (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : traceAdjugatePairing X 0 = 0 := by
  simp [trace_pairing_eq_entries]

theorem exists_trace_pairing_ne_zero {W : Matrix (Fin 2) (Fin 2) (ZMod p)} (hW : W ≠ 0) :
    ∃ Y, traceAdjugatePairing Y W ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  apply hW
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [trace_pairing_eq_entries] using h !![0, 0; 0, 1]
  · simpa [trace_pairing_eq_entries] using h !![0, 0; 1, 0]
  · simpa [trace_pairing_eq_entries] using h !![0, 1; 0, 0]
  · simpa [trace_pairing_eq_entries] using h !![1, 0; 0, 0]

theorem sum_char_trace_pairing (W : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∑ Y, ZMod.stdAddChar (traceAdjugatePairing Y W) = if W = 0 then (p : ℂ) ^ 4 else 0 := by
  split_ifs with hW
  · subst hW
    simp only [trace_pairing_zero_right, AddChar.map_zero_eq_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    change ((Fintype.card (Fin 2 → Fin 2 → ZMod p) : ℕ) : ℂ) = _
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    ring
  · have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    obtain ⟨Y₀, hWAuxiliary⟩ := exists_trace_pairing_ne_zero hW
    let f : Matrix (Fin 2) (Fin 2) (ZMod p) →+ ZMod p :=
      { toFun := fun Y => traceAdjugatePairing Y W
        map_zero' := by rw [trace_pairing_symm, trace_pairing_zero_right]
        map_add' := fun Y Y' => trace_pairing_add_left Y Y' W }
    have hψ : ZMod.stdAddChar.compAddMonoidHom f ≠ 1 := by
      intro h
      have h1 := congrArg (fun ψ : AddChar _ ℂ => ψ Y₀) h
      simp only [AddChar.compAddMonoidHom_apply, AddChar.one_apply] at h1
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h1
      exact hWAuxiliary (ZMod.injective_stdAddChar h1)
    exact AddChar.sum_eq_zero_of_ne_one hψ

end ArithmeticResults
