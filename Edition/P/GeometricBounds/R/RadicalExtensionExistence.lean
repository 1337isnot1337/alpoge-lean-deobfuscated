/- Reading edition
Constructs a pure radical extension of degree n by adjoining a root of an irreducible
factor of Xⁿ − f, showing the factor has full degree when f is not a lower power.
-/

import P.GeometricBounds.C.CurveArithmeticStatementsAndAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace radical_extension_exists

theorem adjoin_root_pow_of_dvd_x_pow_sub_const {K : Type} [Field K] (n : ℕ) (f : K) (g : K[X]) (hdvd : g ∣ X ^ n - C f) :
    (AdjoinRoot.root g) ^ n = algebraMap K (AdjoinRoot g) f := by
  have h0 : aeval (AdjoinRoot.root g) (X ^ n - C f) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
  simpa [sub_eq_zero] using h0

theorem finrank_adjoin_root_of_irreducible_factor {K : Type} [Field K] (n : ℕ) (f : K) (hn : 0 < n) (hf : HasNoLowerEvenPowerRelation n f)
    (g : K[X]) (hg : Irreducible g) (hdvd : g ∣ X ^ n - C f) :
    finrank K (AdjoinRoot g) = n := by
  have := Fact.mk hg
  have hg0 : g ≠ 0 := hg.ne_zero
  have : FiniteDimensional K (AdjoinRoot g) := (AdjoinRoot.powerBasis hg0).finite
  have hle : finrank K (AdjoinRoot g) ≤ n := by
    rw [(AdjoinRoot.powerBasis hg0).finrank, AdjoinRoot.powerBasis_dim]
    have h := natDegree_le_of_dvd hdvd (X_pow_sub_C_ne_zero hn f)
    rwa [natDegree_X_pow_sub_C] at h
  have hpos : 0 < finrank K (AdjoinRoot g) := Module.finrank_pos
  by_contra hNonzero
  apply hf _ (Algebra.norm K (AdjoinRoot.root g)) hpos (lt_of_le_of_ne hle hNonzero)
  rw [mul_comm 2 n, pow_mul, ← map_pow, adjoin_root_pow_of_dvd_x_pow_sub_const n f g hdvd, Algebra.norm_algebraMap]
  ring

end radical_extension_exists

theorem radical_extension_exists : RadicalExtensionExistence := by
  intro K _ n f hn hf
  have hNonzero : (X ^ n - C f : K[X]) ≠ 0 := X_pow_sub_C_ne_zero hn f
  have hNotUnit : ¬ IsUnit (X ^ n - C f : K[X]) := by
    intro hu
    have h := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_pow_sub_C] at h
    omega
  obtain ⟨g, hg, hdvd⟩ := WfDvdMonoid.exists_irreducible_factor hNotUnit hNonzero
  have := Fact.mk hg
  exact ⟨AdjoinRoot g, inferInstance, inferInstance, AdjoinRoot.root g,
    radical_extension_exists.adjoin_root_pow_of_dvd_x_pow_sub_const n f g hdvd, IntermediateField.adjoin_root_eq_top g,
    radical_extension_exists.finrank_adjoin_root_of_irreducible_factor n f hn hf g hg hdvd⟩

end ArithmeticCore.MilnorWood2.Algebra3
