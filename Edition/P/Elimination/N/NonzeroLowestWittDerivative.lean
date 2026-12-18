/- Reading edition
Over an algebraically closed field of characteristic p, each irreducible Witt polynomial
has a nonzero level-zero first derivative. Otherwise it would be a pth power.
-/

import P.Elimination.W.WittEliminationAndGridExtensionAssembly
import P.CoordinateModels.W.WittTerminalCoordinateElimination

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private theorem exists_pth_root_of_dvd_exponents {p : ℕ} [Fact p.Prime] {σ K : Type} [Field K] [CharP K p] [PerfectRing K p]
    (F : MvPolynomial σ K) (h : ∀ a ∈ F.support, ∀ v, p ∣ a v) : ∃ G : MvPolynomial σ K, G ^ p = F := by
  classical
  refine ⟨∑ a ∈ F.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) ((frobeniusEquiv K p).symm (F.coeff a)),
    ?_⟩
  rw [sum_pow_char]
  conv_rhs => rw [F.as_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : p • a.mapRange (· / p) (Nat.zero_div p) = a := by
    ext v
    simp [Nat.mul_div_cancel' (h a ha v)]
  rw [monomial_pow, ha', ← frobenius_def, frobenius_apply_frobeniusEquiv_symm]

theorem nonzeroLevelZeroDerivative : IrreducibleBaseDerivativeNonzero := by
  intro p _ K _ _ _ r n F hF
  by_contra h
  push Not at h
  have hD : ∀ v : CoordIndex (constantDepth r n), D p K (single v 1) F = 0 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have h0 : 0 < constantDepth r n l := by dsimp only at hj; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (Fact.out : p.Prime).ne_zero)
    have hz : D p K (single (⟨(l, 0), h0⟩ : CoordIndex (constantDepth r n)) 1) F = 0 := h _ rfl
    rw [← PolynomialElimination.D_zero_pow_prime_pow_eq_D_single l h0 j hj, hk, pow_succ, Module.End.mul_apply]
    erw [hz, map_zero]
  have hdvd : ∀ a ∈ F.support, ∀ v, p ∣ a v := fun a ha v =>
    PolynomialElimination.dvd_exponent_of_pderiv_eq_zero (pderiv_eq_zero_of_slot_diff_eq_zero (p := p) (fun u _ => hD u) v rfl) ha
  obtain ⟨G, rfl⟩ := exists_pth_root_of_dvd_exponents F hdvd
  exact not_irreducible_pow (Fact.out : p.Prime).one_lt.ne' hF

end ArithmeticCore.PolynomialElimination
