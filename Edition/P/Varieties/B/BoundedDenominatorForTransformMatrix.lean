/- Reading edition
Shows that when local conditions hold and the transformed form has bounded height, the
transforming matrix admits a positive denominator bounded in terms of the degree,
discriminant and height.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.V.ValuationIntegralityAndHeightScaling

set_option autoImplicit false
open MvPolynomial
namespace ProjectiveVarieties2.E

theorem exists_bounded_denominator_transform : DirectionsIncluded → ArithmeticToolkit → GoodModelControlledApprox → ControlledMoveIntegrality → ControlledApproxBound → IntegralConjugatorBound := by
  rintro o hAddClosure hMapEq qs ⟨G, cG, hc⟩
  refine ⟨fun σ => G σ + (σ + 1) * (σ + 1) + 2, ((hAddClosure.addClosure _ _).2 ((hAddClosure.addClosure _ _).2 cG ((hAddClosure.addClosure _ _).2 Computable.succ Computable.succ).2.1).1 (Computable.const 2)).1, ?_⟩
  intro σ s N n d a b K _ _ F hσ a0 hF hFin M g H H1 fa hH
  obtain ⟨hF', e⟩ := ((o.combineInputs s N n d a b K F).1 hF).1 g
  obtain ⟨D, hDegLe, hD, hBound⟩ := hc σ s N n d a b K _ hσ a0 hF' H H1 hH
  obtain ⟨α, hα⟩ := ne_zero_iff.1 hF'.ne
  obtain ⟨m, y, m0, hm, hy, em⟩ := HeightLemma.norm2 hα (hH α).1 H1 (hH α).2 le_rfl
  refine ⟨D ^ (a * (n + 1) + b + 1) * m, by positivity, ?_, fun O hO => ?_⟩
  · have B := fun c c' k => hAddClosure.heightBound19 c c' _ (Module.finrank ℚ K) k H H (Module.finrank_pos (R := ℚ) (M := K)) H1
    have H0 := zero_le_one.trans H1
    have l1 := (pow_le_pow_left₀ D.cast_nonneg hD (a * (n + 1) + b + 1)).trans (B _ 0 _).2.2.2.2.1
    have hLe := hm.trans ((pow_le_pow_left₀ H0 (B 0 0 0).1 _).trans (B 0 0 0).2.2.2.2.2.1)
    have n1 : a * (n + 1) ≤ σ * (σ + 1) := Nat.mul_le_mul (by omega) (by omega)
    have hSuccSq : (σ + 1) * (σ + 1) = σ * (σ + 1) + (σ + 1) := Nat.succ_mul _ _
    have hIndexLe : G σ + (a * (n + 1) + b + 1) + (0 + 1) + 1 ≤ G σ + (σ + 1) * (σ + 1) + 2 := by omega
    rw [Nat.cast_mul, Nat.cast_pow]
    exact ((mul_le_mul l1 hLe m.cast_nonneg (H0.trans (B _ 0 0).1)).trans (B _ _ 0).2.2.2.1).trans ((B _ _ 0).2.2.1 hIndexLe le_rfl le_rfl)
  replace fa := fa O hO
  have hSat := ((o.sat N O _).2.2.2.2.2.2 K O.subtype).2.2.2.2 n d a b fa.2
  rw [(o.closure N K K O O (RingHom.id _) _ fun _ => rfl).1, defectIdeal, (o.sat N K _).2.1] at hSat
  obtain ⟨t, ht⟩ := qs N n d a b K O D (defectIdeal d F) g hFin (natCast_mem O D) hSat (hMapEq s N n d a b K O F fa) (e ▸ hBound O)
  have e0 := mul_ne_zero s.succ_ne_zero hF.pos.ne'
  have h1 := (o.linearSubst4 s N K F).2.2.2.2.2.2.2.2.1 O.toSubring ((t : K) • g.val) fa.1.1 (fun i j => (ht i j).1) α
  rw [((o.linearSubst4 s N K F).2.2.2.1 d hF.isMultihomogeneous_action).2.1, coeff_C_mul] at h1
  have h2 : (t : K) * m ∈ O := HeightLemma.low O e0 t.ne_zero (natCast_mem O m) (by
    rw [em, ← mul_assoc]
    exact mul_mem h1 (HeightLemma.int O hy))
  obtain ⟨β, hβ⟩ := fa.1.2
  have h3 := (o.linearSubst4 s N K (linearSubst4 g.val F)).2.2.2.2.2.2.2.2.1 O.toSubring
    (((D : K) ^ (a * (n + 1) + b + 1) * (t : K)⁻¹) • (g⁻¹).val) (fun γ => HeightLemma.int O (hH γ).1) (fun i j => (ht i j).2) β
  rw [((o.linearSubst4 s N K _).2.2.2.1 d hF'.isMultihomogeneous_action).2.1, (o.linearSubst4 s N K F).2.1, g.mul_inv, (o.linearSubst4 s N K F).1, coeff_C_mul] at h3
  have h4 := HeightLemma.mem_of_pow_mul_unit_mem O e0 hβ h3
  have t0 := t.ne_zero
  refine fun i j => ⟨?_, ?_⟩
  · convert mul_mem (natCast_mem O m) (mul_mem h4 (ht i j).1) using 1
    push_cast
    field_simp
  · convert mul_mem h2 (ht i j).2 using 1
    generalize (g⁻¹).val i j = w
    push_cast
    field_simp

end ProjectiveVarieties2.E
