/- Reading edition
Uses separating complex specializations to descend filtration ring membership and
construct common Laurent series representatives for distinguished forms and their
numerators.
-/

import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs
import P.GeometricBounds.S.StandardFiltrationPolynomialDecomposition

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec)

variable {P R : Type} [CommRing R] {g : ℕ} {ρ : P → R →+* ℂ} {C : SaturatedFiltration R g}

theorem mem_ring_of_mem_specializations (cl : StandardFiltrationSpan) (hρ : ∀ r, (∀ p, ρ p r = 0) → r = 0) (hC : C.IsStandard) {y : R⸨X⸩}
    (hy : ∀ p, y.map (ρ p) ∈ (C.map (ρ p)).ring) : y ∈ C.ring := by
  obtain ⟨m, hm⟩ := exists_nat2 y
  have h : y = ∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j := by
    ext n
    refine sub_eq_zero.1 (hρ _ fun p => ?_)
    have h := (cl g ℂ _ ((cl g R C hC).2.2.2.2 ℂ (ρ p)).1).2.1 _ (hy p) m (hm.map (ρ p))
    have h' : laurentMap4 (ρ p) y = laurentMap4 (ρ p) (∑ j ∈ Finset.range (m + 1), y.coeff (-(j : ℤ)) • C.f j) := by
      simp only [map_sum, mapLattice_smul]
      exact h
    rw [map_sub, sub_eq_zero]
    exact congrArg (HahnSeries.coeff · n) h'
  rw [h]
  exact C.ring.sum_mem fun j _ => smul_mem4 _ (f_mem_ring5 C j)

theorem exists_eta_specializing_to_etaOfScale (C : SaturatedFiltration R g) (i : Fin g) : ∃ η : R⸨X⸩, ∀ ρ : R →+* ℂ, laurentMap4 ρ η = gapDifferential (C.map ρ) i := by
  refine ⟨HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun n => (if n + 1 = Nat.nth (· ∈ C.order_nonpos_and_gap_encard_eq) i then 1 else 0) -
    (C.f (n + 1)).coeff (-(Nat.nth (· ∈ C.order_nonpos_and_gap_encard_eq) i : ℕ))), fun ρ => ?_⟩
  ext n
  simp only [laurentMap_apply, HahnSeries.map_coeff, gapDifferential, PowerSeries.coeff_coe, apply_ite ρ, map_zero, map_one,
    PowerSeries.coeff_mk, map_sub]
  rfl

theorem map_lattice_single (ρ : R →+* ℂ) (n : ℤ) (c : R) : laurentMap4 ρ (HahnSeries.single n c) = HahnSeries.single n (ρ c) := by
  ext m
  rcases eq_or_ne m n with rfl | h
  · simp [laurentMap_apply]
  · simp [laurentMap_apply, h]

theorem exists_common_witt_numerator (cl : StandardFiltrationSpan) (hρ : ∀ r, (∀ p, ρ p r = 0) → r = 0) (hC : C.IsStandard) {k : ℕ}
    (hk : IsUnit (k : R)) (D : R[X]) (i : Fin g) (φ a : ∀ p, (C.map (ρ p)).ring)
    (hφ : ∀ p, (φ p).1 = HahnSeries.single (-(k : ℤ)) 1)
    (ha : ∀ p, RepresentsDifferential (φ p) (a p) (D.map (ρ p)) (gapDifferential (C.map (ρ p)) i)) :
    ∃ a₀ ∈ C.ring, ∀ p, (a p).1 = a₀.map (ρ p) := by
  obtain ⟨η, hη⟩ := exists_eta_specializing_to_etaOfScale C i
  obtain ⟨c, hc⟩ := hk.exists_right_inv
  have h : ∀ p, (a p).1 = laurentMap4 (ρ p)
      (aeval (HahnSeries.single (-(k : ℤ)) 1 : R⸨X⸩) D * η * HahnSeries.single (k + 1 : ℤ) (-c)) := fun p => by
    have hc' : (k : ℂ) * ρ p c = 1 := by rw [← map_natCast (ρ p), ← map_mul, hc, map_one]
    have hd : laurentDerivative (φ p).1 * HahnSeries.single (k + 1 : ℤ) (ρ p (-c)) = 1 := by
      rw [hφ, laurentDerivative, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single, HahnSeries.single_mul_single]
      simp [hc']
    rw [map_mul, map_mul, laurentMap_aeval3, map_lattice_single, map_lattice_single, map_one, hη, ← hφ p, ← coe_aeval2, ← (ha p).2,
      mul_assoc, hd, mul_one]
  exact ⟨_, mem_ring_of_mem_specializations cl hρ hC fun p => (h p).subst (a p).2, h⟩

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
