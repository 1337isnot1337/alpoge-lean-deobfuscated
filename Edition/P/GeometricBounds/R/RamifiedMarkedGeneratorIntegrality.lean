/- Reading edition
Uses deep containment of maximal ideals under a ring map to obtain integral Laurent
coefficient truncations and integral marked values at index 2g.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2.RamifiedMarkedIntegrality
open Genus2
open HahnSeries (single)

theorem value_single {R : Type} [CommRing R] (p : ℕ → R) (k : ℕ) (c : R) :
    nonpositiveCoeffPairing p (single (-(k : ℤ)) c) = c * p k := by
  unfold nonpositiveCoeffPairing
  rw [finsum_eq_single _ k]
  · rw [HahnSeries.coeff_single_same]
  · intro l hl
    rw [HahnSeries.coeff_single_of_ne (by omega), zero_mul]

theorem integral_marked_data_of_ramification (field_arithmetic_inputs : StepBoundInputs) (pointEval2 : PointEvaluationProperties2) {O O' : Type} [CommRing O]
    [IsLocalRing O] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {g n : ℕ} {D : PointedFiltration O g n}
    (hD : D.IsStandard) (ρ : O →+* O') (hle : (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ ((4 * g + 2) ^ 2 + 1))
    {Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩} {y : ℕ → O⸨X⸩} {L : O⸨X⸩} (hΨ : IsLeadingScaledAuto 1 Ψ)
    (hy : IsNormalizedGenerators g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y)
    (hSupported17 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), SupportedIn (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1))
    (hL : L ∈ D.ring) (hFactorEq5 : Ψ L = y (2 * g)) (hMaxIdeal4 : ∀ i, nonpositiveCoeffPairing (D.val i) L ∈ maximalIdeal O) :
    ∃ (π : O') (ν : (FractionRing O')ˣ) (E : PointedFiltration (FractionRing O') g n)
      (Θ : (FractionRing O')⸨X⸩ ≃ₐ[FractionRing O'] (FractionRing O')⸨X⸩),
      π ∈ maximalIdeal O' ∧ algebraMap O' (FractionRing O') π * ν = 1 ∧ E.IsStandard ∧
      (D.map ((algebraMap O' (FractionRing O')).comp ρ)).EquivariantBasisChanges E ν Θ ∧ (∃ z, IsNormalizedGenerators g E.ring z ∧
        ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
          LowCoeffsIn ((algebraMap O' (FractionRing O')).range : Set (FractionRing O')) j ((4 * g + 2) ^ 2) (z j)) ∧
      ∀ i, E.val i (2 * g) ∈ (algebraMap O' (FractionRing O')).range := by
  classical
  have hS := field_arithmetic_inputs.cells.order_zero_constant_coeff
  have hCells := field_arithmetic_inputs.cells.hNormalFormData
  set K' := FractionRing O'
  set σ : O →+* K' := (algebraMap O' K').comp ρ
  set M := (4 * g + 2) ^ 2
  obtain ⟨π, hPiIrred⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have hMaxIdealSpan : maximalIdeal O' = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hPiIrred
  have hMapPiNeZero : algebraMap O' K' π ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact hPiIrred.ne_zero
  set ν : K'ˣ := (Units.mk0 _ hMapPiNeZero)⁻¹ with hν
  have hPiMulNu : algebraMap O' K' π * ν = 1 := by simp [hν, hMapPiNeZero]
  have hL' := hS.base2
  obtain ⟨auxMap, hTransform, hAuxSpec⟩ := (((hL' O).2 1).2 Ψ hΨ).2.2.1 K' σ
  rw [map_one] at hTransform
  obtain ⟨Θ, hΘ, hThetaSpec⟩ := ((hL' K').2 ν).1
  have hT : IsLeadingScaledAuto ν (auxMap.trans Θ) := by
    simpa using (((hL' K').2 1).2 auxMap hTransform).2.1 ν Θ hΘ
  have hX := (hS.hReduce O g D.toSaturatedFiltration hD.1).2.2.2.2.2.1 K' σ
  obtain ⟨E, hE, -, hXE⟩ := (hCells K' g (D.toSaturatedFiltration.map σ) ν hX.1).2.1 _ hT
  have hcoeff : ∀ (j : ℕ) (n : ℤ), (((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ)).coeff n =
      (ν : K') ^ (n + j) * σ ((y j).coeff n) := by
    intro j n
    have hm : ((y j).map σ).coeff n = σ ((y j).coeff n) := rfl
    rw [HahnSeries.coeff_smul, hThetaSpec, smul_eq_mul, hm, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      zpow_add₀ ν.ne_zero, zpow_natCast]
    ring
  have hMappedVals : ∀ i, IsPoint2 (D.toSaturatedFiltration.map σ) (σ ∘ D.val i) ∧
      ∀ x, nonpositiveCoeffPairing (σ ∘ D.val i) (x.map σ) = σ (nonpositiveCoeffPairing (D.val i) x) :=
    fun i => (pointEval2 O g D.toSaturatedFiltration hD.1).2 (D.val i) (hD.2 i) |>.2.2.2.2.1 K' σ
  have hiso := fun i => ((pointEval2 K' g (D.toSaturatedFiltration.map σ) hX.1).2 _ (hMappedVals i).1).2.2.2.2.2 E ν (auxMap.trans Θ) hE hXE
  choose q hq using fun i => (hiso i).1.exists
  have hValueMap : ∀ i, nonpositiveCoeffPairing (q i) ((auxMap.trans Θ) (L.map σ)) = σ (nonpositiveCoeffPairing (D.val i) L) := by
    intro i
    rw [← (hMappedVals i).2]
    exact ((hiso i).2 (q i) (hq i).1 (hq i).2 _ (hX.2.2.2.1 L hL)).symm
  have hTransformMap : (auxMap.trans Θ) (L.map σ) = single (-((2 * g : ℕ) : ℤ)) (((ν : K') ^ (-((2 * g : ℕ) : ℤ)))) := by
    rw [AlgEquiv.trans_apply, hAuxSpec, hFactorEq5, hy.1]
    ext m
    have hm : ((single (-((2 * g : ℕ) : ℤ)) (1 : O)).map σ).coeff m = σ ((single (-((2 * g : ℕ) : ℤ)) (1 : O)).coeff m) :=
      rfl
    rw [hThetaSpec, hm, Units.val_zpow_eq_zpow_val]
    by_cases hmEq6 : m = -((2 * g : ℕ) : ℤ)
    · subst hmEq6
      simp
    · rw [HahnSeries.coeff_single_of_ne hmEq6, HahnSeries.coeff_single_of_ne hmEq6, map_zero, mul_zero]
  refine ⟨π, ν, ⟨E, q⟩, auxMap.trans Θ, (IsLocalRing.mem_maximalIdeal _).2 hPiIrred.not_isUnit, hPiMulNu,
    ⟨hE, fun i => (hq i).1⟩, ⟨hXE, fun i j => (hq i).2 j⟩,
    ⟨fun j => ((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ), ⟨?_, fun j hj => ⟨?_, ?_⟩⟩, ?_⟩, fun i => ?_⟩
  · ext n
    rw [hcoeff, hy.1]
    by_cases hn : n = -((2 * g : ℕ) : ℤ)
    · subst hn
      simp
    · rw [HahnSeries.coeff_single_of_ne hn, map_zero, mul_zero, HahnSeries.coeff_single_of_ne hn]
  · obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.1 (hy.2 j hj).1
    rw [← hXE.2]
    refine smul_mem_laurent_subalgebra _ _ (Subalgebra.mem_map.2 ⟨x.map σ, hX.2.2.2.1 x hx, ?_⟩)
    rw [← hxy]
    simp [hAuxSpec]
  · have hm := (hy.2 j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hm.1]
      simp
    · rw [hcoeff, hm.2 n hn]
      simp
  · intro j hj w hw
    rw [hcoeff, show (w : ℤ) - j + j = w by ring]
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have h1 : (y j).coeff (((0 : ℕ) : ℤ) - j) = 1 := by simpa using (hy.2 j hj).2.1
      rw [h1]
      simp
    · have hmem : (y j).coeff ((w : ℤ) - j) ∈ maximalIdeal O := by
        have := hSupported17 j hj ((w : ℤ) - j)
        rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero] at this
      have h2 : ρ ((y j).coeff ((w : ℤ) - j)) ∈ Ideal.span {π ^ (M + 1)} := by
        rw [← Ideal.span_singleton_pow, ← hMaxIdealSpan]
        exact hle (Ideal.mem_map_of_mem ρ hmem)
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
      refine ⟨t * π ^ (M + 1 - w), ?_⟩
      rw [show σ ((y j).coeff ((w : ℤ) - j)) = algebraMap O' K' (ρ ((y j).coeff ((w : ℤ) - j))) from rfl, ← ht]
      have hPowSplit13 : π ^ (M + 1) = π ^ (M + 1 - w) * π ^ w := by
        rw [← pow_add]
        congr 1
        omega
      rw [hPowSplit13, zpow_natCast]
      simp only [map_mul, map_pow]
      calc algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w)
          = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w) * (algebraMap O' K' π * ν) ^ w := by
            rw [hPiMulNu, one_pow, mul_one]
        _ = _ := by ring
  ·
    have hSpecI := hValueMap i
    rw [hTransformMap, value_single] at hSpecI
    have h2 : ρ (nonpositiveCoeffPairing (D.val i) L) ∈ Ideal.span {π ^ (M + 1)} := by
      rw [← Ideal.span_singleton_pow, ← hMaxIdealSpan]
      exact hle (Ideal.mem_map_of_mem ρ (hMaxIdeal4 i))
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
    have hTwoGLe : 2 * g ≤ M + 1 := by
      have : 2 * g ≤ 4 * g + 2 := by omega
      calc 2 * g ≤ 4 * g + 2 := this
        _ ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
        _ ≤ M + 1 := Nat.le_succ _
    refine ⟨t * π ^ (M + 1 - 2 * g), ?_⟩
    change _ = q i (2 * g)
    have hσ : σ (nonpositiveCoeffPairing (D.val i) L) = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1) := by
      rw [show σ (nonpositiveCoeffPairing (D.val i) L) = algebraMap O' K' (ρ (nonpositiveCoeffPairing (D.val i) L)) from rfl, ← ht, map_mul, map_pow]
    rw [hσ] at hSpecI
    have hNuPow : (ν : K') ^ (-((2 * g : ℕ) : ℤ)) = algebraMap O' K' π ^ (2 * g) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      congr 1
      rw [inv_eq_of_mul_eq_one_left hPiMulNu]
    rw [hNuPow] at hSpecI
    have hPowSplit13 : algebraMap O' K' π ^ (M + 1) = algebraMap O' K' π ^ (M + 1 - 2 * g) * algebraMap O' K' π ^ (2 * g) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hPowSplit13] at hSpecI
    have hPiPowNeZero : algebraMap O' K' π ^ (2 * g) ≠ 0 := pow_ne_zero _ hMapPiNeZero
    simp only [map_mul, map_pow]
    apply mul_right_cancel₀ hPiPowNeZero
    rw [mul_comm (q i (2 * g)), hSpecI]
    ring

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2.RamifiedMarkedIntegrality
