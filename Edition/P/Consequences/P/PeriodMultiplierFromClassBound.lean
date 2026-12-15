/- Reading edition
Proves the period multiplier statement from a period class bound by extracting a suitable
multiplier for the given curve and form and scaling the resulting constant by sixty.
-/

module
public import P.Consequences.E.ExplicitModularPeriodAndDegreeBounds
public import P.Consequences.P.PeriodHomomorphismOfCongruenceSubgroup

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem period_multiplier_of_period_class_bound_proof : PeriodMultiplierOfPeriodClassBound := by
  intro C hC hScaleExists hEichler2 W L M f a hΔ hL hM hIntegralScale hCoeffs2
  obtain ⟨m, hm1, hmLower, hm⟩ := hScaleExists W M f a hM hIntegralScale hCoeffs2
  have hconst := (hEichler2 M f a hM hCoeffs2).2.2.1
  obtain ⟨t, htLower, hSumLe2, ht⟩ := PeriodModularSymbolBound.exists_torsion_multiple_of_period (eichlerIntegral a) (Gamma1 M) L.lattice
    (fun γ hγ => hconst γ (Gamma1_in_Gamma0 M hγ)) (C * log (2 * M))
    (fun t δ hδ hinj => hC W L M M f a hΔ hL hM dvd_rfl hIntegralScale hCoeffs2 t δ hδ hinj)
  refine ⟨m * t, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_, ?_⟩
  · have hm' : (m : ℝ) ≤ 60 := by exact_mod_cast hmLower
    have hPos12 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    push_cast
    nlinarith
  · intro γ hγ τ
    obtain ⟨γ', hγ', h⟩ := hm γ hγ
    have key := ht γ' hγ' τ
    rw [← h] at key
    push_cast
    convert key using 1
    ring

end ArithmeticResults
