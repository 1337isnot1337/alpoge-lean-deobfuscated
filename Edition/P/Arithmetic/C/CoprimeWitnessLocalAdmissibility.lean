/- Reading edition
Derives local admissibility from witnesses coprime to each prime whose polynomial values
avoid divisibility by that prime’s square.
-/

module
public import P.Arithmetic.P.PolynomialValueReductionStatements

@[expose] public section

namespace ArithmeticCore.PolynomialValues2
open Polynomial

private theorem prime_not_dvd_of_isCoprime {a : ℤ} {l : ℕ} (hl : l.Prime) (h : IsCoprime a l) : ¬ (l : ℤ) ∣ a := by
  intro hdvd
  have hu : IsUnit (l : ℤ) := h.isUnit_of_dvd' hdvd dvd_rfl
  exact hl.ne_one (Nat.isUnit_iff.mp (Int.ofNat_isUnit.mp hu))

theorem local_admissibility_of_coprime : LocalAdmissibilityOfCoprimeWitnesses := by
  intro f h l hl
  obtain ⟨a, hcop, hsq⟩ := h l hl
  exact ⟨a, prime_not_dvd_of_isCoprime hl hcop, hsq⟩

end ArithmeticCore.PolynomialValues2
