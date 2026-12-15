/- Reading edition
Combines a forward step hypothesis with explicit numerical bounds, including an imported
constant and thresholds like 100 and 1000, to establish the bounded step statement for
pairs of function fields.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.P.ProductSubspaceProjections

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module PairSubspaces

theorem bounded_step_from_forward_step : PowerGrowthReduction := by
  intro hL hS hB hO k F F' _ _ _ _ _ _ _ X X' g U hTorus c hc hcAux hLastInput
  obtain ⟨hTorusFst, hGen11⟩ := hTorus.genus2
  have hUf : FiniteDimensional k U := finiteDimensional_of_gridEdge hL hTorus
  have hPowFinite : FiniteDimensional k (U ^ 100 : Submodule k (F × F')) :=
    Module.Finite.iff_fg.mpr ((Module.Finite.iff_fg.mp hUf).pow 100)
  have hinj : ∀ V ≤ U, finrank k (V.map (LinearMap.fst k F F')) = finrank k V ∧
      finrank k (V.map (LinearMap.snd k F F')) = finrank k V := by
    intro V hV
    have : FiniteDimensional k V := Submodule.finiteDimensional_of_le hV
    have h1 := finrank_map_add_finrank_ker_inf (LinearMap.fst k F F') V
    have h2 := finrank_map_add_finrank_ker_inf (LinearMap.snd k F F') V
    have e1 : (LinearMap.ker (LinearMap.fst k F F') ⊓ V : Submodule k (F × F')) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      exact hTorus.inj u (hV hu2) (Or.inl hu1)
    have e2 : (LinearMap.ker (LinearMap.snd k F F') ⊓ V : Submodule k (F × F')) = ⊥ := by
      rw [eq_bot_iff]
      rintro u ⟨hu1, hu2⟩
      exact hTorus.inj u (hV hu2) (Or.inr hu1)
    rw [e1, finrank_bot] at h1
    rw [e2, finrank_bot] at h2
    omega
  obtain ⟨hInjFst, hInjSnd⟩ := hinj U le_rfl
  have hFstLe : U.map (LinearMap.fst k F F') ≤ X.R 2 0 := Submodule.map_le_iff_le_comap.mpr
    fun u hu => (hTorus.le hu).1
  have hSndLe : U.map (LinearMap.snd k F F') ≤ X'.R 2 0 := Submodule.map_le_iff_le_comap.mpr
    fun u hu => (hTorus.le hu).2
  obtain ⟨E, hE, hEFst, hESnd⟩ := hB k F X (U.map (LinearMap.fst k F F')) c hFstLe
    (by rw [hTorusFst, hInjFst]; omega) (by rw [hTorusFst]; omega)
  obtain ⟨E', hEprimeFst, hEPrimeBound2, hEPrimeSpec4⟩ := hB k F' X' (U.map (LinearMap.snd k F F')) c hSndLe
    (by rw [hGen11, hInjSnd]; omega) (by rw [hGen11]; omega)
  have h1 := hO k F X (U.map (LinearMap.fst k F F')) (U.map (LinearMap.fst k F F')) c E hFstLe le_rfl
    (by rw [hTorusFst, hInjFst]; omega) (by rw [hTorusFst]; omega) hE (by rw [hInjFst]; omega) hEFst hESnd
  rw [show U.map (LinearMap.fst k F F') ^ 95 * U.map (LinearMap.fst k F F') ^ 5 =
      (U ^ 100).map (LinearMap.fst k F F') by rw [map_fst_pow, ← pow_add], hTorusFst] at h1
  obtain ⟨a, ha⟩ : ∃ a, finrank k U = 2 * g + 1 + a := ⟨finrank k U - (2 * g + 1), by omega⟩
  obtain ⟨V, hVU, E₁, hV, hVProp, hEOneBound, hVLast⟩ := exists_reduction_to_twice_genus_add_one hS a U ((2 : ℤ) • X.K + 0) E' hTorus ha hFstLe hEprimeFst
  have hV2 := (hinj V hVU).2
  have h2 := hO k F' X' (U.map (LinearMap.snd k F F')) (V.map (LinearMap.snd k F F')) c E' hSndLe
    (Submodule.map_mono hVU) (by rw [hGen11, hInjSnd]; omega) (by rw [hGen11]; omega) hVLast
    (by rw [hV2]; omega) hEPrimeBound2 hEPrimeSpec4
  rw [← map_snd_pow, ← map_snd_pow, ← map_snd_mul, hGen11] at h2
  have hT : (V ^ 95 * U ^ 5 : Submodule k (F × F')) ≤ U ^ 100 := by
    rw [show U ^ 100 = U ^ 95 * U ^ 5 by rw [← pow_add]]
    exact mul_le_mul' (pow_le_pow_left' hVU 95) le_rfl
  have h3 : ((V ^ 95 * U ^ 5 : Submodule k (F × F')).map (LinearMap.fst k F F')) ≤
      riemannRochSpace2 k (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0)) := by
    rw [map_fst_mul, map_fst_pow, map_fst_pow]
    refine (mul_le_mul' ?_ ?_).trans (section_space_mul_le_add hL _ _)
    · exact (pow_le_pow_left' hEOneBound 95).trans (section_space_pow_le_zsmul hL E₁ 95)
    · exact (pow_le_pow_left' hFstLe 5).trans (section_space_pow_le_zsmul hL _ 5)
  have : FiniteDimensional k (riemannRochSpace2 k (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0))) :=
    hL.finiteDim k F _
  have h4 := Submodule.finrank_mono h3
  have h5 := finrank_section_space_le_max_degree_add_one hL (((95 : ℕ) : ℤ) • E₁ + ((5 : ℕ) : ℤ) • ((2 : ℤ) • X.K + 0))
  have hMapFinite := finrank_map_add_le (LinearMap.fst k F F') hT
  have : FiniteDimensional k (V ^ 95 * U ^ 5 : Submodule k (F × F')) :=
    Submodule.finiteDimensional_of_le hT
  have h7 := Submodule.finrank_map_le (LinearMap.snd k F F') (V ^ 95 * U ^ 5 : Submodule k (F × F'))
  have h0 : (0 : Divisor2 k F).indexWeight = 0 := Finsupp.sum_zero_index
  simp only [Divisor2.degree_add3, Divisor2.degree_zsmul, h0, hL.degreeAdd k F X, hTorusFst, le_max_iff] at h5 hVProp
  push_cast at *
  omega

end ArithmeticCore.ValuedFunctionFields.Pair
