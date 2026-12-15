/- Reading edition
Derives the existence of a plane model with a chain rule Jacobian from a cell
decomposition, using derivatives of mapped series, products of series without negative
terms, and monic pole normalisation.
-/

import P.GeometricBounds.G.GenusDiskHeightProofSkeleton
import P.GeometricBounds.C.ChainRuleForLaurentAutomorphisms
import P.GeometricBounds.B.BirationalPlaneModelOfGenusAlgebra
import P.GeometricBounds.N.NormalizedAutomorphismFromCells

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace ArithmeticCore.MilnorWood2.Approximation3
open Genus2 Genus2.LaurentFiltrations

private def extendSeriesRingHom (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

private theorem derivative_map_algebraMap {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) :
    LaurentSeries.derivative E (y.map (algebraMap F E)) = (LaurentSeries.derivative F y).map (algebraMap F E) := by
  ext n; simp

private theorem coeff_mul_of_no_negative_terms {E : Type} [Field E] {x y : E⸨X⸩} (hx : ∀ n < 0, x.coeff n = 0)
    (hy : ∀ n < 0, y.coeff n = 0) : (∀ n < 0, (x * y).coeff n = 0) ∧ (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  by_cases hy0 : y = 0
  · subst hy0; simp
  have hxo : 0 ≤ x.order := by
    by_contra h
    exact HahnSeries.leadingCoeff_ne_zero.mpr hx0 (by rw [HahnSeries.leadingCoeff_eq]; exact hx _ (not_le.mp h))
  have hyo : 0 ≤ y.order := by
    by_contra h
    exact HahnSeries.leadingCoeff_ne_zero.mpr hy0 (by rw [HahnSeries.leadingCoeff_eq]; exact hy _ (not_le.mp h))
  have hmo := HahnSeries.order_mul hx0 hy0
  refine ⟨fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega), ?_⟩
  rcases hxo.lt_or_eq with h | h
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h, zero_mul]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega)
  rcases hyo.lt_or_eq with h' | h'
  · rw [HahnSeries.coeff_eq_zero_of_lt_order h', mul_zero]
    exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [hmo]; omega)
  have hc := HahnSeries.coeff_mul_order_add_order x y
  rw [← h, ← h', add_zero, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← h, ← h'] at hc
  exact hc

private theorem isMonicPole_of_order_leadingCoeff {E : Type} [Field E] {k : ℕ} {y : E⸨X⸩} (ho : y.order = -(k : ℤ))
    (hl : y.leadingCoeff = 1) : IsMonicPole k y := by
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)⟩
  rw [← ho, ← HahnSeries.leadingCoeff_eq, hl]

private theorem mem_adjoin_of_mem_span2 {E : Type} [Field E] {s : Set E⸨X⸩} {f : E⸨X⸩}
    (h : f ∈ Submodule.span E s) : f ∈ Algebra.adjoin E s := by
  induction h using Submodule.span_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact smul_mem_laurent_subalgebra _ a hx

theorem plane_model_from_cells : PlaneModelFromCells := by
  intro cells F E _ _ _ g A v ι μ hg hA hD
  obtain ⟨hμ, hι, hk⟩ := hD
  obtain ⟨Φ, hΦ, hPhiAux, C, hC, hCSpec⟩ := AuxiliaryBounds3.NormalizedAutomorphism.exists_normalized_automorphism cells hA ι (Units.mk0 μ hμ) hι
  have hSpanSub : ∀ f ∈ Submodule.span E (Set.range ι), f ∈ Algebra.adjoin E (Set.range ι) :=
    fun f hf => mem_adjoin_of_mem_span2 hf
  obtain ⟨y, hyA, hyo, hyLead, hyv⟩ := hk (2 * g) ⟨le_refl _, by omega⟩
  obtain ⟨z, hzAdjoinMem, hzEq, hzLead, hzValNe⟩ := hk (2 * g + 1) ⟨by omega, by omega⟩
  have hyPole : IsMonicPole (2 * g) y := isMonicPole_of_order_leadingCoeff hyo hyLead
  have hzPole : IsMonicPole (2 * g + 1) z := isMonicPole_of_order_leadingCoeff (by rw [hzEq]) hzLead
  have hyAdjoin : y ∈ Algebra.adjoin E (Set.range ι) := hSpanSub y hyA
  have hzAdjoin : z ∈ Algebra.adjoin E (Set.range ι) := hSpanSub z hzAdjoinMem
  set J := LaurentSeries.derivative E (Φ (single 1 1)) with hIndexJ
  refine ⟨(Φ : E⸨X⸩ →+* E⸨X⸩).comp (extendSeriesRingHom F E), J, y, z, fun a => hPhiAux a, fun f => ?_, fun m f hf => ?_,
    ⟨hyAdjoin, hzAdjoin, hyPole, hzPole, hyv, hzValNe, AuxiliaryBounds3.Birational2.adjoin_integral_and_birational cells.order_zero_constant_coeff.hMinimalVectors hg C hC hCSpec
      hyAdjoin hzAdjoin hyPole hzPole⟩⟩
  · show LaurentSeries.derivative E (Φ (f.map (algebraMap F E))) = Φ ((LaurentSeries.derivative F f).map _) * J
    rw [AuxiliaryBounds3.LaurentDerivativeCompatibility.derivative_map_chain_rule hΦ, derivative_map_algebraMap]
  · have hf' : ∀ n < 0, (f.map (algebraMap F E)).coeff n = 0 := fun n hn => by simp [hf n hn]
    obtain ⟨hXLow, hXZero⟩ := hΦ 0 _ hf'
    have hX : ∀ n < (1 : ℤ), (single 1 (1 : E) : E⸨X⸩).coeff n = 0 := fun n hn => by
      simp [show n ≠ 1 by omega]
    obtain ⟨hX1, hX2⟩ := hΦ 1 _ hX
    have hJCoeff : ∀ n, J.coeff n = ((n + 1 : ℤ) : E) * (Φ (single 1 1)).coeff (n + 1) := fun n => by
      rw [hIndexJ, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right, zsmul_eq_mul]
      simp only [Nat.cast_one]
    have hJNeg : ∀ n < 0, J.coeff n = 0 := fun n hn => by rw [hJCoeff, hX1 _ (by omega), mul_zero]
    have hJZero : J.coeff 0 = μ := by
      rw [hJCoeff, zero_add, hX2]; simp
    have hJPow : ∀ k : ℕ, (∀ n < 0, (J ^ k).coeff n = 0) ∧ (J ^ k).coeff 0 = μ ^ k := by
      intro k
      induction k with
      | zero => exact ⟨fun n hn => by simp [HahnSeries.coeff_one, show n ≠ 0 by omega], by simp [HahnSeries.coeff_one]⟩
      | succ k ih =>
        obtain ⟨h1, h2⟩ := coeff_mul_of_no_negative_terms ih.1 hJNeg
        exact ⟨by rw [pow_succ]; exact h1, by rw [pow_succ, h2, ih.2, hJZero, pow_succ]⟩
    obtain ⟨h1, h2⟩ := coeff_mul_of_no_negative_terms hXLow (hJPow m).1
    refine ⟨h1, ?_⟩
    show (Φ (f.map (algebraMap F E)) * J ^ m).coeff 0 = _
    rw [h2, hXZero, (hJPow m).2]
    simp [mul_comm]

end ArithmeticCore.MilnorWood2.Approximation3
