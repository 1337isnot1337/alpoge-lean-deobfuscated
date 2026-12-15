/- Reading edition
Defines explicit transfer parameters for separable integer polynomials and derives
polynomial height transfer over the rationals from the number field transfer statement.
-/

module
public import P.Consequences.R.RecursiveAbcGapPrincipleBounds

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

def polynomialTransferDenominator (e H n : ℕ) : ℕ := descentAbcPrecisionIndex e (e, H + 1, n)

def polynomialTransferConstant (e H n : ℕ) : ℕ := descentGapErrorBound e (e, H + 1, n)

theorem number_field_polynomial_transfer : NumberFieldPolynomialTransfer polynomialTransferDenominator polynomialTransferConstant := by
  intro f hf H n hH F _ _ B hB
  have hQ : RationalPolynomialSize (f.map (Int.castRingHom ℚ)) f.natDegree (H + 1) :=
    ((integral_size_of_int_polynomial f hH).mono le_rfl (Nat.le_succ H)).to_rational_polynomial_size (Nat.le_add_left 1 H)
  have hk : nonrationalRootCount (f.map (Int.castRingHom ℚ)) ≤ f.natDegree :=
    (nonrational_root_count_le_natDegree hf).trans (natDegree_map_le)
  exact gap_principle_of_abc_by_descent f.natDegree (f.natDegree, H + 1, n) _ hf hk hQ F B hB

theorem height_transfer_of_number_field {D C : ℕ → ℕ → ℕ → ℕ} (h : NumberFieldPolynomialTransfer D C) (f : ℤ[X])
    (hf : (f.map (Int.castRingHom ℚ)).Separable) : PolynomialHeightTransfer (f.map (Int.castRingHom ℚ)) := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  set H : ℕ := ∑ i ∈ f.support, (f.coeff i).natAbs
  have hH : ∀ i, |f.coeff i| ≤ (H : ℤ) := by
    intro i
    rw [Int.abs_eq_natAbs]
    by_cases hi : i ∈ f.support
    · exact_mod_cast Finset.single_le_sum (f := fun j => (f.coeff j).natAbs) (fun _ _ => Nat.zero_le _) hi
    · simp only [Polynomial.mem_support_iff, not_not] at hi
      simp [hi]
  refine ⟨1 / ((D f.natDegree H n : ℝ) + 1), by positivity, C f.natDegree H n, ?_⟩
  intro F _ _ B hB
  exact gap_principle_at_mono_epsilon hn.le (h f hf H n hH F B hB)

end ArithmeticResults
