/- Reading edition
Shows that normalized logarithmic absolute values agree across places in a tower and that
base change preserves logarithmic lattice membership for top differential forms.
-/

module
public import P.AbelianHeights.L.LocalLogNormHeightCriteria

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain Module

section Valuation

variable {L' L'' : Type} [Field L'] [NumberField L'] [Field L''] [NumberField L''] [Algebra L' L'']
  {w' : HeightOneSpectrum (𝓞 L')} {w'' : HeightOneSpectrum (𝓞 L'')}

private theorem valuation_algebraMap_le_one_iff2 (h : IsAbovePlace2 w' w'') (c : L') :
    w''.valuation L'' (algebraMap L' L'' c) ≤ 1 ↔ w'.valuation L' c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hCNe : algebraMap L' L'' c ≠ 0 := (map_ne_zero _).2 hc
  rw [← not_lt, ← not_lt, Valuation.one_lt_val_iff _ hc, Valuation.one_lt_val_iff _ hCNe,
    ← map_inv₀ (algebraMap L' L'') c, h]

private theorem valuation_algebra_map_eq_one_of_is_above (h : IsAbovePlace2 w' w'') {u : L'}
    (hu : w'.valuation L' u = 1) : w''.valuation L'' (algebraMap L' L'' u) = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hValNe15 : w''.valuation L'' (algebraMap L' L'' u) ≠ 0 := by simpa using hu0
  refine le_antisymm ((valuation_algebraMap_le_one_iff2 h u).2 hu.le) ?_
  have hinv := (valuation_algebraMap_le_one_iff2 h u⁻¹).2 (by rw [map_inv₀, hu, inv_one])
  rw [map_inv₀, map_inv₀] at hinv
  exact (inv_le_one₀ (zero_lt_iff.2 hValNe15)).1 hinv

private theorem place_order_algebra_map_eq_mul (h : IsAbovePlace2 w' w'') {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1)) (x : L') :
    placeOrder2 w'' (algebraMap L' L'' x) =
      placeOrder2 w' x * placeOrder2 w'' (algebraMap L' L'' π) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [placeOrder2]
  have hPiNe18 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  set k := placeOrder2 w' x with hk
  have hvx : w'.valuation L' x = WithZero.exp (-k) := by
    rw [hk, placeOrder2, neg_neg, WithZero.exp_log (by simpa using hx)]
  have hu : w'.valuation L' (x * (π ^ k)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, hπ, hvx, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      mul_inv_cancel₀ WithZero.exp_ne_zero]
  have hx' : x = x * (π ^ k)⁻¹ * π ^ k := (inv_mul_cancel_right₀ (zpow_ne_zero k hPiNe18) x).symm
  have hValPow : w''.valuation L'' (algebraMap L' L'' x) =
      w''.valuation L'' (algebraMap L' L'' π) ^ k := by
    conv_lhs => rw [hx']
    rw [map_mul, map_mul, valuation_algebra_map_eq_one_of_is_above h hu, one_mul, map_zpow₀, map_zpow₀]
  rw [placeOrder2, hValPow, WithZero.log_zpow, smul_eq_mul, placeOrder2, mul_neg]

private theorem place_order_uniformizer_ne_zero (h : IsAbovePlace2 w' w'') {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1)) :
    placeOrder2 w'' (algebraMap L' L'' π) ≠ 0 := by
  have hPiNe18 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hValNe15 : w''.valuation L'' (algebraMap L' L'' π) ≠ 0 := by simpa using hPiNe18
  have hlt : w''.valuation L'' (algebraMap L' L'' π) < 1 :=
    (h π).2 (by rw [hπ, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num))
  intro h0
  have hLogValZero : WithZero.log (w''.valuation L'' (algebraMap L' L'' π)) = 0 := by
    simpa [placeOrder2] using h0
  rw [← WithZero.exp_log hValNe15, hLogValZero, WithZero.exp_zero] at hlt
  exact lt_irrefl _ hlt

private theorem normalized_log_abs_algebraMap {L : Type} [Field L] [NumberField L] [Algebra L L']
    [Algebra L L''] [IsScalarTower L L' L''] (w : HeightOneSpectrum (𝓞 L))
    (h : IsAbovePlace2 w' w'') (c : L') :
    normalizedLogAbs2 w w'' (algebraMap L' L'' c) = normalizedLogAbs2 w w' c := by
  obtain ⟨π, hπ⟩ := w'.valuation_exists_uniformizer L'
  have he : (placeOrder2 w'' (algebraMap L' L'' π) : ℝ) ≠ 0 := by
    exact_mod_cast place_order_uniformizer_ne_zero h hπ
  unfold normalizedLogAbs2
  rw [IsScalarTower.algebraMap_apply L L' L'', place_order_algebra_map_eq_mul h hπ c,
    place_order_algebra_map_eq_mul h hπ (algebraMap L L' (Ideal.absNorm w.asIdeal : L))]
  push_cast
  rw [mul_right_comm (placeOrder2 w' c : ℝ), mul_div_mul_right _ _ he]

end Valuation

section AuxLemmas8

variable {g : ℕ} (L' L'' K' K'' : Type) [Field L'] [Field L''] [Algebra L' L''] [Field K']
  [Field K''] [Algebra L' K'] [Algebra L'' K''] [Algebra K' K''] [Algebra L' K'']
  [IsScalarTower L' L'' K''] [IsScalarTower L' K' K'']

private def restrictedExteriorAlternatingMap : Ω[K''⁄L''] [⋀^Fin g]→ₗ[K'] ⋀[K'']^g Ω[K''⁄L''] :=
  { (exteriorPower.ιMulti K'' g).toMultilinearMap.restrictScalars K' with
    map_eq_zero_of_eq' := fun v _ _ h hij =>
      (exteriorPower.ιMulti K'' g).map_eq_zero_of_eq v h hij }

private def topFormBaseChange2 : ⋀[K']^g Ω[K'⁄L'] →ₗ[K'] ⋀[K'']^g Ω[K''⁄L''] :=
  exteriorPower.alternatingMapLinearEquiv
    ((restrictedExteriorAlternatingMap (g := g) L'' K' K'').compLinearMap
      (KaehlerDifferential.map L' L'' K' K''))

private theorem map_iotaMulti (v : Fin g → Ω[K'⁄L']) :
    topFormBaseChange2 L' L'' K' K'' (exteriorPower.ιMulti K' g v) =
      exteriorPower.ιMulti K'' g (fun i => KaehlerDifferential.map L' L'' K' K'' (v i)) := by
  rw [topFormBaseChange2, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private theorem top_form_base_change_smul (a : K') (x : ⋀[K']^g Ω[K'⁄L']) :
    topFormBaseChange2 L' L'' K' K'' (a • x) = algebraMap K' K'' a • topFormBaseChange2 L' L'' K' K'' x := by
  rw [map_smul, algebraMap_smul]

private theorem map_logarithmic_differential (u : K'ˣ) :
    KaehlerDifferential.map L' L'' K' K'' ((u : K')⁻¹ • KaehlerDifferential.D L' K' u) =
      ((Units.map (algebraMap K' K'').toMonoidHom u : K''ˣ) : K'')⁻¹ •
        KaehlerDifferential.D L'' K'' (Units.map (algebraMap K' K'').toMonoidHom u : K''ˣ) := by
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul K'', map_inv₀]
  rfl

private theorem in_log_lattice_base_change (valRing : ValuationSubring K'') (c : K')
    (ω : ⋀[K']^g Ω[K'⁄L']) (h : InLogLattice2 (valRing.comap (algebraMap K' K'')) c ω) :
    InLogLattice2 valRing (algebraMap K' K'' c) (topFormBaseChange2 L' L'' K' K'' ω) := by
  obtain ⟨n, a, u, ha, rfl⟩ := h
  refine ⟨n, fun j => algebraMap K' K'' (a j),
    fun j i => Units.map (algebraMap K' K'').toMonoidHom (u j i), fun j => ha j, ?_⟩
  rw [top_form_base_change_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [top_form_base_change_smul, map_iotaMulti]
  congr 2
  funext i
  exact map_logarithmic_differential L' L'' K' K'' (u j i)

private theorem top_form_base_change_form_in {L K : Type} [Field L] [Field K] [Algebra L K] [Algebra K K']
    [Algebra K K''] [IsScalarTower K K' K''] (m : ImportedTopFormModel L K g) :
    topFormBaseChange2 L' L'' K' K'' (m.formIn2 L' K') = m.formIn2 L'' K'' := by
  simp only [ImportedTopFormModel.formIn2, top_form_base_change_smul, map_iotaMulti, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply]

end AuxLemmas8

theorem log_lattice_lower_bound_descent : LogNormBoundDescendsInTower := by
  intro g L K _ _ _ _ m w ℓ L' L'' _ _ _ _ _ _ _ _ K' K'' _ _ _ _ _ _ _ _ _ _ _ w' w'' valRing hw hO hℓ
  have hmem : ∀ c : L', algebraMap L' K' c ∈ valRing.comap (algebraMap K' K'') ↔
      w'.valuation L' c ≤ 1 := by
    intro c
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply L' L'' K'', hO, valuation_algebraMap_le_one_iff2 hw]
  refine ⟨hmem, ?_⟩
  rintro t ⟨c, hc, hC, rfl⟩
  rw [← normalized_log_abs_algebraMap w hw c]
  apply hℓ
  refine ⟨algebraMap L' L'' c, (map_ne_zero _).2 hc, ?_, rfl⟩
  have hMapEq := in_log_lattice_base_change L' L'' K' K'' valRing _ _ hC
  rwa [top_form_base_change_form_in, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply L' L'' K''] at hMapEq

end ArithmeticCore.AbelianHeights2
