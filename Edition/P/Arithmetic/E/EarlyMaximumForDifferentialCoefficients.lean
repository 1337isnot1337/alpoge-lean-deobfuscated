/- Reading edition
Shows that when n + 1 is at least twice the genus, some index below n maximizes the
coefficient valuation of the Laurent expansion of φ divided by d f.
-/

import P.Arithmetic.L.LaurentCoefficientDualPairings

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V Module WithZero LaurentDualFunctionals
open scoped Classical LaurentSeries

namespace DifferentialCoefficientBounds
variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [hasGraphSizeBound K L] {W : ValuationSubring K}
  {f : L} {m : ℕ} {Q : Fin m → Place2 K L}

theorem exists_max_coeff_below_genus_bound (h : WithExpansionValuation) (hW : ∀ q : ℚ, (q : K) ∈ W) (ν : MarkedReductionData W f Q) (ht : ν.HasSimpleMarkedFibersAndDivisor) (i : Fin m)
    {J : L →ₐ[K] K⸨X⸩} (hIndexJ : IsCompatibleExpansion (Q i) (centerAt (Q i) f) J) {d : Derivation K L L} {C : Divisor3 K L} (hd : d ≠ 0)
    (hC : IsDerivationDivisor d C) {n : ℕ} (hn : 2 * genus2 K L ≤ n + 1) {φ : L} (hφ : φ ∈ combinedStageValue C) (h0 : φ ≠ 0) : ∃ j : Fin n, ∀ l,
      W.valuation ((J (φ / d f)).coeff l) ≤ W.valuation ((J (φ / d f)).coeff j) := by
  obtain ⟨-, -, hPointSpec, hPointBound, -⟩ := h.hExistsPoint K L W hW f m Q ν ht i
  have hTrace := derivation_ne_zero_of_transcendental3 hd ν.tr
  obtain ⟨a, ha⟩ := ((h.basic K L W hW).2.2.1 (ν.points9 i).1).2.1 (φ / d f)
  have a0 : a ≠ 0 := by rintro rfl; simp [h0, hTrace] at ha
  obtain ⟨z, hz⟩ : ∃ z, φ / d f = a • z := ⟨a⁻¹ • (φ / d f), by rw [smul_inv_smul₀ a0]⟩
  have hConstReduction : (ν.points9 i).1.V.valuation z = 1 := by
    rwa [hz, Algebra.smul_def, map_mul, mul_eq_left₀ (by simpa using a0)] at ha
  have hZMem : z ∈ combinedStageValue (C + principalDivisorOfFunction K (d f)) := by
    rw [← Submodule.smul_mem_iff _ a0, ← hz, div_eq_mul_inv]
    refine mul_mem_combinedStageValue hφ ((mem_riemann_roch_iff_effective (inv_ne_zero hTrace)).2 ?_)
    rw [← principal_divisor_mul (inv_ne_zero hTrace) hTrace, inv_mul_cancel₀ hTrace, principal_divisor_eq_zero_iff.2 ⟨1, map_one _⟩]
  have hVanish : ∀ P, isAboveMarked ν i P → (C + principalDivisorOfFunction K (d f)) P = 0 := fun P hP => by
    have := (deriv_uniformizer_ne_zero_and_val_eq hd P (hPointBound P hP).1).2
    rw [map_sub, d.map_algebraMap, sub_zero] at this
    rw [Finsupp.add_apply, hC P, principal_divisor_apply, Place2.ord2, Place2.ord2, this, neg_add_cancel]
  have c := h.hPointEstimate4 K L W hW f m Q ν ht i _ z hZMem hConstReduction hVanish
  rw [map_add, degree_principal_divisor, (hC.is_canonical_divisor hd).indexWeight.1] at c
  have r : ∀ P, isAboveMarked ν i P → P.1 z ≤ exp 0 := fun P hP => hVanish P hP ▸ mem_riemann_roch_iff_valuation_le.1 hZMem P
  obtain ⟨c1, c2⟩ := h.hPairBounds2 K L W hW f m Q ν ht i J hIndexJ z
    ((hPointSpec z).2 ⟨((ν.points9 i).1.V.valuation_le_one_iff z).1 hConstReduction.le, r⟩)
  have : ¬ ∀ l < (n : ℤ), W.valuation ((J z).coeff l) < 1 := by
    rw [c2, Place2.v_eq_sum_V _ ((ν.points9 i).1.reduce_ne_zero_iff.2 hConstReduction), exp_le_exp]
    omega
  push Not at this
  obtain ⟨j, hJMem, hJEq⟩ := this
  have hJNonneg : 0 ≤ j := by
    by_contra t
    rw [(((h.hLaw2 K L _ _).2 J hIndexJ z).1 0).1 (r _ (ν.centre i).symm) j (by omega)] at hJEq
    simp at hJEq
  refine ⟨⟨j.toNat, by omega⟩, fun l => ?_⟩
  rw [hz, coeff_map_smul, coeff_map_smul, map_mul, map_mul, Int.toNat_of_nonneg hJNonneg]
  exact mul_le_mul_right (((W.valuation_le_one_iff _).2 (c1 l)).trans hJEq) _

end DifferentialCoefficientBounds

theorem pole_construction_of_max_coeff (h : WithExpansionValuation) : CurveHeightHypotheses.LocalGermData := by
  intro K L _ _ _ _ _ _ W hW f m Q ν ht i J hIndexJ k hk
  rcases k with _ | n
  · refine ⟨1, mem_riemann_roch_iff_valuation_le.2 fun P => by simp, by simp, fun l _ => ?_⟩
    rw [map_one, HahnSeries.coeff_one]
    split_ifs
    exacts [W.one_mem, W.zero_mem]
  obtain ⟨t, t1, t2⟩ := exists_separating_function (k := K) (F := L)
  obtain ⟨d, d1⟩ := exists_derivation_apply_eq_one2 t1
  have hd : d ≠ 0 := by rintro rfl; simp at d1
  obtain ⟨C, hC⟩ := exists_derivation_divisor hd
  obtain ⟨a, a1, a2⟩ := h.hLinearRelation2 K (combinedStageValue C) W n (quotientCoeffDual J (d f) C n) (fun j => quotientCoeffDual J (d f) C j) fun φ => by
    rcases eq_or_ne φ 0 with rfl | h0
    · exact .inl (map_zero _)
    · exact .inr ((DifferentialCoefficientBounds.exists_max_coeff_below_genus_bound h hW ν ht i hIndexJ hd hC hk φ.2 (by simpa using h0)).imp fun _ t => t n)
  obtain ⟨z, hConstReduction, hZSpec⟩ := h.hTraceBounds K L _ _ J hIndexJ d C hd hC (n + 1) (Fin.snoc (fun j => -a j) 1) fun φ hφ => by
    have := LinearMap.congr_fun a2 ⟨φ, hφ⟩
    rw [LinearMap.sum_apply] at this
    simp only [LinearMap.smul_apply, quotient_coeff_dual_apply, smul_eq_mul] at this
    rw [map_sub, d.map_algebraMap, sub_zero, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, one_mul, this, neg_mul,
      Finset.sum_neg_distrib, neg_add_cancel]
  have hCoeffMem : ∀ j : Fin (n + 1), (J z).coeff (-j - 1) ∈ W := fun j => by
    rw [hZSpec]
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact W.one_mem
    | cast j => rw [Fin.snoc_castSucc]; exact neg_mem (a1 j)
  refine ⟨z - algebraMap K L ((J z).coeff 0), sub_mem hConstReduction (mem_riemann_roch_iff_valuation_le.2 fun P => (valuation_constant_le_one P _).trans ?_), ?_,
    fun l hl => ?_⟩
  · rw [← exp_zero, exp_le_exp]
    exact (nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) (n + 1) : (0 : Divisor3 K L) ≤ _) P
  · have := hZSpec (Fin.last n)
    rw [Fin.snoc_last, Fin.val_last] at this
    rw [map_sub, map_algebra_map_eq_single, HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, ← this]
    congr 1
    omega
  · rw [map_sub, map_algebra_map_eq_single, HahnSeries.coeff_sub]
    rcases hl.eq_or_lt with rfl | hl
    · simp
    rw [HahnSeries.coeff_single_of_ne hl.ne, sub_zero]
    rcases lt_or_ge l (-(n + 1 : ℕ)) with t | t
    · rw [(((h.hLaw2 K L _ _).2 J hIndexJ z).1 _).1 (by simpa using mem_riemann_roch_iff_valuation_le.1 hConstReduction (Q i)) l t]
      exact W.zero_mem
    · have := hCoeffMem ⟨(-l - 1).toNat, by omega⟩
      rwa [show -(((⟨(-l - 1).toNat, by omega⟩ : Fin (n + 1)) : ℕ) : ℤ) - 1 = l by simp only; omega] at this

end ArithmeticCore.Pipeline.CurveHeightHypotheses
