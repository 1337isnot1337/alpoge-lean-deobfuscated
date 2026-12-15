/- Reading edition
Defines the subalgebra of formal power series inside Laurent series, characterizes
membership by vanishing negative coefficients, relates constant coefficients to polynomial
evaluation, and proves invertibility for series with unit constant term.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.PowerSeriesSubalgebra

variable {R : Type} [CommRing R]

def powerSeriesSubalgebra (R : Type) [CommRing R] : Subalgebra R R⸨X⸩ where
  toSubsemiring := (HahnSeries.ofPowerSeries ℤ R).rangeS
  algebraMap_mem' r := ⟨PowerSeries.C r, by
    rw [Genus2.algebraMap_eq_single_zero, HahnSeries.ofPowerSeries_C]; rfl⟩

theorem mem_powerSeriesSubalgebra_iff {y : R⸨X⸩} : y ∈ powerSeriesSubalgebra R ↔ ∀ n < 0, y.coeff n = 0 := by
  constructor
  · rintro ⟨p, rfl⟩ n hn
    simp [PowerSeries.coeff_coe, hn]
  · intro hy
    refine ⟨PowerSeries.mk fun m => y.coeff m, ?_⟩
    ext n
    rw [PowerSeries.coeff_coe]
    split_ifs with h
    · exact (hy n h).symm
    · rw [PowerSeries.coeff_mk]
      congr 1
      omega

private lemma coe_coeff_zero_eq_constantCoeff (p : PowerSeries R) : ((p : PowerSeries R) : R⸨X⸩).coeff 0 = PowerSeries.constantCoeff p := by
  simp [PowerSeries.coeff_coe]

private lemma exists_powerSeries_of_mem {y : R⸨X⸩} (hy : y ∈ powerSeriesSubalgebra R) : ∃ p : PowerSeries R, (p : R⸨X⸩) = y := hy

theorem mul_coeff_zero_of_mem {x y : R⸨X⸩} (hx : x ∈ powerSeriesSubalgebra R) (hy : y ∈ powerSeriesSubalgebra R) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨p, rfl⟩ := exists_powerSeries_of_mem hx
  obtain ⟨q, rfl⟩ := exists_powerSeries_of_mem hy
  rw [← PowerSeries.coe_mul, coe_coeff_zero_eq_constantCoeff, coe_coeff_zero_eq_constantCoeff, coe_coeff_zero_eq_constantCoeff, map_mul]

private lemma aeval_coe_powerSeries {σ : Type} (P : MvPolynomial σ R) (p : σ → PowerSeries R) :
    aeval (fun i => ((p i : PowerSeries R) : R⸨X⸩)) P = ((aeval p P : PowerSeries R) : R⸨X⸩) := by
  rw [aeval_def, aeval_def, MvPolynomial.eval₂_comp_left]
  rfl

private lemma exists_powerSeries_family_of_mem {σ : Type} {v : σ → R⸨X⸩} (hWitness : ∀ i, v i ∈ powerSeriesSubalgebra R) :
    ∃ p : σ → PowerSeries R, (fun i => ((p i : PowerSeries R) : R⸨X⸩)) = v := by
  choose p hp using fun i => exists_powerSeries_of_mem (hWitness i)
  exact ⟨p, funext hp⟩

theorem aeval_mem_powerSeriesSubalgebra {σ : Type} (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (hWitness : ∀ i, v i ∈ powerSeriesSubalgebra R) : aeval v P ∈ powerSeriesSubalgebra R := by
  obtain ⟨p, rfl⟩ := exists_powerSeries_family_of_mem hWitness
  rw [aeval_coe_powerSeries]
  exact ⟨_, rfl⟩

theorem aeval_coeff_zero_of_mem {σ : Type} (P : MvPolynomial σ R) (v : σ → R⸨X⸩)
    (hWitness : ∀ i, v i ∈ powerSeriesSubalgebra R) : (aeval v P).coeff 0 = eval (fun i => (v i).coeff 0) P := by
  obtain ⟨p, rfl⟩ := exists_powerSeries_family_of_mem hWitness
  simp only [aeval_coe_powerSeries, coe_coeff_zero_eq_constantCoeff]
  rw [aeval_def, MvPolynomial.eval₂_comp_left, eval]
  have h : PowerSeries.constantCoeff.comp (algebraMap R (PowerSeries R)) = RingHom.id R :=
    RingHom.ext fun r => by simp
  rw [h]
  rfl

theorem exists_inv_mem_of_isUnit_coeff_zero {y : R⸨X⸩} (hy : y ∈ powerSeriesSubalgebra R)
    (h : IsUnit (y.coeff 0)) : ∃ z ∈ powerSeriesSubalgebra R, y * z = 1 := by
  obtain ⟨p, rfl⟩ := exists_powerSeries_of_mem hy
  rw [coe_coeff_zero_eq_constantCoeff] at h
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr h
  refine ⟨((u⁻¹ : (PowerSeries R)ˣ) : PowerSeries R), ⟨_, rfl⟩, ?_⟩
  rw [← PowerSeries.coe_mul, ← hu, Units.mul_inv, map_one]

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.PowerSeriesSubalgebra
