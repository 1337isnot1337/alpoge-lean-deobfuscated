/- Reading edition
Computes the evaluation of a Frobenius lift from the zeroth Witt coefficient and proves
nonvanishing for powers of variables evaluated at units.
-/

import P.NumberFields.B.BinaryFormRadicalReductionStatementsPart3

noncomputable section
namespace ArithmeticCore.NumberFields.CoordDual
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

namespace FrobeniusPowerNonvanishing

theorem ev_frobenius_X {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {m : ℕ} (ζ : CoordinateFamily p ι K) (x : ι) :
    ev K (fun _ : ι => m + 1) ζ (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X x)) = (ζ x).coeff 0 ^ p ^ m := by
  have : (wittVariables p (fun _ : ι => m + 1) K x).coeff 0 = X ⟨(x, 0), Nat.succ_pos m⟩ := by
    simp [wittVariables, WittVector.coeff_mk]
  rw [wittFrobeniusSubstitution, aeval_X, this, map_pow]
  exact congrArg (· ^ p ^ m) (ev_X (K := K) (dep := fun _ : ι => m + 1) ζ ⟨(x, 0), Nat.succ_pos m⟩)

theorem coeff_zero_ne_zero_of_isUnit2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {w : WittVector p K} (hw : IsUnit w) :
    w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

end FrobeniusPowerNonvanishing

theorem frobenius_power_eval_ne_zero : FrobeniusPowerNonvanishing := by
  intro p _ ι n z a E hn ha
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [map_pow, map_pow, FrobeniusPowerNonvanishing.ev_frobenius_X]
  exact pow_ne_zero _ (pow_ne_zero _ (FrobeniusPowerNonvanishing.coeff_zero_ne_zero_of_isUnit2 ha))

end ArithmeticCore.NumberFields.CoordDual
