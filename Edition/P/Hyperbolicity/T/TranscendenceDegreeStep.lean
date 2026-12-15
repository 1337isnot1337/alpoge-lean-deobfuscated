/- Reading edition
Assembles a step for a model with transcendence basis by writing n as m plus one and using
a polynomial algebra structure, from hypotheses defined elsewhere.
-/

import P.Hyperbolicity.A.AlgebraicImplicationsForValuativeBounds
import P.Hyperbolicity.T.TranscendenceBasisIntegralDenominators
import P.Hyperbolicity.T.TraceDualSectionCountBound

open ArithmeticCore.V.SchemeSetting2 MvPolynomial ArithmeticCore.Hyperbolic2.TraceSectionBounds

namespace ArithmeticCore.Hyperbolic2

theorem transcendence_basis_step : TerminalConsequenceStep := by
  intro hBase k K _ _ _ _ n Y ξ hn hξ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let : Algebra (MvPolynomial (Fin (m + 1)) k) K := (aeval ξ).toRingHom.toAlgebra
  have hφ : ∀ p, algebraMap (MvPolynomial (Fin (m + 1)) k) K p = aeval ξ p := fun _ => rfl
  have hinj := algebra_map_injective_of_independent hξ.1 hφ
  let : Algebra (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin (m + 1)) k)
      (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    IsScalarTower.of_algebraMap_eq fun p => (IsFractionRing.lift_algebraMap hinj p).symm
  have : FiniteDimensional (FractionRing (MvPolynomial (Fin (m + 1)) k)) K :=
    finite_dimensional_of_trans_basis hξ hφ Y
  have : CharZero K := (RingHom.charZero_iff (algebraMap k K).injective).1 inferInstance
  have : CharZero (FractionRing (MvPolynomial (Fin (m + 1)) k)) :=
    (RingHom.charZero_iff (algebraMap (FractionRing (MvPolynomial (Fin (m + 1)) k)) K).injective).2
      inferInstance
  have : Algebra.IsSeparable (FractionRing (MvPolynomial (Fin (m + 1)) k)) K := inferInstance
  obtain ⟨h, hHNonzero, hhx⟩ := exists_common_integral_denominator2 hξ hφ Y
  refine ⟨fun E => ?_, ?_⟩
  · have hPowerWitness : ∀ b, ∃ J, TraceSectionBounds.Dominated k ξ J
        (algebraMap (MvPolynomial (Fin (m + 1)) k) K h ^ E * Y.x b ^ E) := fun b =>
      exists_tuple_bound_of_integral hBase hξ.1 hφ (by rw [← mul_pow]; exact (hhx b).pow E)
    choose J hPowerWitness using hPowerWitness
    exact ⟨Finset.univ.sup J, algebraMap (MvPolynomial (Fin (m + 1)) k) K h ^ E,
      pow_ne_zero _ ((map_ne_zero_iff _ hinj).2 hHNonzero),
      fun b => (hPowerWitness b).mono (Finset.le_sup (Finset.mem_univ b))⟩
  · obtain ⟨ι, _, bv, Δ, hΔ, hBasisSpec, hDeltaSpec⟩ := exists_integral_trace_denominator (A := MvPolynomial (Fin (m + 1)) k)
      (F := FractionRing (MvPolynomial (Fin (m + 1)) k)) (K := K)
    have hC : ∀ a, ∃ J, TraceSectionBounds.Dominated k ξ J (bv a) := fun a =>
      exists_tuple_bound_of_integral hBase hξ.1 hφ (hBasisSpec a)
    choose C0 hBound95 using hC
    refine ⟨Fintype.card ι * (Finset.univ.sup C0 + 1) ^ m, fun E j i r s h0 hBound hs => ?_⟩
    have key := section_count_bound_of_trace_dual (F := FractionRing (MvPolynomial (Fin (m + 1)) k)) hBase hξ.1 hφ
      bv Δ hΔ hDeltaSpec (C0 := Finset.univ.sup C0)
      (fun a => (hBound95 a).mono (Finset.le_sup (Finset.mem_univ a))) Y h hHNonzero hhx s h0 hBound hs
    refine key.trans ?_
    set S := Finset.univ.sup C0
    have h1 : j + i + S + 1 ≤ (S + 1) * (j + i + 1) := by nlinarith
    have h2 : (j + i + S + 1) ^ m ≤ (S + 1) ^ m * (j + i + 1) ^ m := by
      rw [← mul_pow]
      exact Nat.pow_le_pow_left h1 m
    rw [Nat.add_sub_cancel]
    calc Fintype.card ι * (i * (j + i + S + 1) ^ m)
        ≤ Fintype.card ι * (i * ((S + 1) ^ m * (j + i + 1) ^ m)) := by gcongr
      _ = Fintype.card ι * (S + 1) ^ m * i * (j + i + 1) ^ m := by ring

end ArithmeticCore.Hyperbolic2
