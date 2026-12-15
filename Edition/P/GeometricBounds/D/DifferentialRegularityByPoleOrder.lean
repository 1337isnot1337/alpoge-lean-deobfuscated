/- Reading edition
Computes orders of derivatives and polynomial evaluations at monic poles to characterize
when a represented differential has no negative Laurent coefficients.
-/

import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs
import P.GeometricBounds.L.LaurentPoleOrderToolkit

noncomputable section

open Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials
open Genus2 LaurentBasics

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {D : ℂ[X]}

private theorem deriv_order_of_monic_pole {y : ℂ⸨X⸩} (hk : 0 < k) (hy : IsMonicPole k y) :
    laurentDerivative y ≠ 0 ∧ (laurentDerivative y).order = -((k : ℤ) + 1) := by
  have hc : ∀ j : ℤ, (laurentDerivative y).coeff j = (j + 1) • y.coeff (j + 1) := fun j => by
    simp [laurentDerivative, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  have h1 : (laurentDerivative y).coeff (-((k : ℤ) + 1)) ≠ 0 := by
    rw [hc, show -((k : ℤ) + 1) + 1 = -k by ring, hy.1]
    simpa using hk.ne'
  exact ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1,
    order_eq_of_coeff_ne_zero (fun j hj => by rw [hc, hy.2 _ (by omega), smul_zero]) h1⟩

private theorem aeval_order_of_monic_pole {y : ℂ⸨X⸩} (hk : 0 < k) (hy : IsMonicPole k y) (hD : D ≠ 0) :
    aeval y D ≠ 0 ∧ (aeval y D).order = -((D.natDegree * k : ℕ) : ℤ) := by
  have hPowRange : ∀ i ∈ Finset.range (D.natDegree + 1), IsMonicPole (i * k) (y ^ i) := fun i _ => hy.pow i
  have hlt : ∀ i ∈ Finset.range (D.natDegree + 1), D.natDegree * k < i * k → D.coeff i = 0 := fun i _ hi =>
    coeff_eq_zero_of_natDegree_lt (lt_of_mul_lt_mul_right hi k.zero_le)
  have h1 : (aeval y D).coeff (-((D.natDegree * k : ℕ) : ℤ)) ≠ 0 := by
    rw [aeval_eq_sum_range2 y D.natDegree.lt_succ_self, coeff_sum_smul_of_max_weight (w := fun i => i * k)
      (fun i _ j _ hij => Nat.eq_of_mul_eq_mul_right hk hij) hPowRange (Finset.self_mem_range_succ _) hlt]
    exact mt leadingCoeff_eq_zero.1 hD
  refine ⟨HahnSeries.ne_zero_of_coeff_ne_zero h1, order_eq_of_coeff_ne_zero ?_ h1⟩
  rw [aeval_eq_sum_range2 y D.natDegree.lt_succ_self]
  exact poleOrderLe_sum_of_coeff_vanish (w := fun i => i * k) hPowRange fun i hi h => hlt i hi (by exact_mod_cast h)

theorem RepresentsDifferential.projector_eq_zero_of_radius_lt {ω : ℂ⸨X⸩} (h : RepresentsDifferential φ 0 D ω) (hk : 0 < k) (hφ : IsMonicPole k φ.1) : ω = 0 := by
  have h2 := h.2
  rw [coe_aeval2, ZeroMemClass.coe_zero, zero_mul] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (aeval_order_of_monic_pole hk hφ h.1).1

theorem RepresentsDifferential.neg_coeff_eq_zero_iff_degree_bound {ω : ℂ⸨X⸩} (h : RepresentsDifferential φ a D ω) (hk : 0 < k) (hφ : IsMonicPole k φ.1) (ha : a ≠ 0) {n : ℕ}
    (hn : a.1.order = -n) : (∀ j < 0, ω.coeff j = 0) ↔ n + k < k * D.natDegree := by
  have h2 := h.2
  rw [coe_aeval2] at h2
  obtain ⟨hd, hd'⟩ := deriv_order_of_monic_pole hk hφ
  obtain ⟨he, hAux⟩ := aeval_order_of_monic_pole hk hφ h.1
  have ha' : a.1 ≠ 0 := fun e => ha (Subtype.ext e)
  have hω : ω ≠ 0 := fun e => mul_ne_zero ha' hd (by rw [h2, e, mul_zero])
  have ho := congrArg HahnSeries.order h2
  rw [HahnSeries.order_mul ha' hd, HahnSeries.order_mul he hω, hn, hd', hAux] at ho
  rw [← HahnSeries.le_order_iff_forall hω, mul_comm k]
  omega

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
