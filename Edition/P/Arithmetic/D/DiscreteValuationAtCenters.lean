/- Reading edition
Shows chart rings of a model are Noetherian and that valuation rings given by
localizations at chart primes are Noetherian, yielding discrete valuation data at model
centres.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

theorem chart_noetherian {L K : Type} [Field L] [Field K] [Algebra L K] (X : ImportedModel L K)
    (b : Fin (X.M + 1)) : IsNoetherianRing (X.chart2 b) := by
  classical
  apply isNoetherianRing_of_fg
  have h : Set.range (fun i => X.x i / X.x b) =
      ((Finset.univ.image fun i => X.x i / X.x b : Finset K) : Set K) := by
    simp
  unfold ImportedModel.chart2
  rw [h]
  exact Subalgebra.fg_adjoin_finset _

theorem center_noetherian {L K : Type} [Field L] [Field K] [Algebra L K] (X : ImportedModel L K)
    (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.chart2 b)) (O : ValuationSubring K)
    (hO : (O : Set K) = X.localRing2 b q) : IsNoetherianRing O := by
  have := chart_noetherian X b
  have hmem : ∀ y ∈ X.localRing2 b q, y ∈ O := fun y hy => by
    rw [← hO] at hy; exact hy
  have hCoordsMem : ∀ a ∈ X.chart2 b, a ∈ O := fun a ha => hmem a (mem_local_ring_of_mem_chart q ha)
  let f : X.chart2 b →+* O :=
    { toFun := fun a => ⟨a, hCoordsMem a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine isNoetherianRing_iff.2 ⟨fun I => ?_⟩
  have hI : I = Ideal.map f (Ideal.comap f I) := by
    refine le_antisymm (fun a ha => ?_) Ideal.map_comap_le
    have haMem : (a : K) ∈ X.localRing2 b q := by rw [← hO]; exact a.2
    obtain ⟨s, hs, hsa⟩ := haMem
    let c : X.chart2 b := ⟨(s : K) * a, hsa⟩
    have hfc : f c = f s * a := rfl
    have hc : c ∈ Ideal.comap f I := by
      rw [Ideal.mem_comap, hfc]; exact Ideal.mul_mem_left I _ ha
    have hinv : (s : K)⁻¹ ∈ O := hmem _ (inv_mem_local_ring_of_not_mem_prime hs)
    have hs0 : (s : K) ≠ 0 := ne_zero_of_notMem hs
    have ha' : a = (⟨(s : K)⁻¹, hinv⟩ : O) * f c := by
      apply Subtype.ext
      change (a : K) = (s : K)⁻¹ * ((s : K) * a)
      rw [← mul_assoc, inv_mul_cancel₀ hs0, one_mul]
    rw [ha']
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem f hc)
  rw [hI]
  exact Ideal.FG.map (IsNoetherian.noetherian (Ideal.comap f I)) f

theorem constants_and_uniformizer_of_model_divisor : ModelDivisorHasUniformizerAndConstants := by
  intro L K _ _ _ X O ⟨hChart, b, q, hO⟩
  have hmem : ∀ y ∈ X.localRing2 b q, y ∈ O := fun y hy => by
    rw [← hO] at hy; exact hy
  refine ⟨fun a => hmem _ (mem_local_ring_of_mem_chart q ((X.chart2 b).algebraMap_mem a)), ?_⟩
  have := center_noetherian X b q O hO
  have hMaxNeBot : IsLocalRing.maximalIdeal O ≠ ⊥ := by
    intro h
    apply hChart
    rw [eq_top_iff]
    intro x _
    by_contra hx
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
    have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
    have hInvMem : (⟨x⁻¹, hinv⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      apply hx
      have : x = (w : K) := by
        have hw' : x⁻¹ * (w : K) = 1 := congrArg Subtype.val hw
        field_simp at hw'
        exact hw'.symm
      rw [this]; exact w.2
    rw [h, Ideal.mem_bot] at hInvMem
    exact inv_ne_zero hx0 (congrArg Subtype.val hInvMem)
  have : IsDiscreteValuationRing O :=
    { (inferInstance : IsPrincipalIdealRing O), (inferInstance : IsLocalRing O) with
      not_a_field' := hMaxNeBot }
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hUnif := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hPiNeZero : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have hPiValLt : O.valuation (ϖ : K) < 1 := by
    rw [← ValuationSubring.valuation_lt_one_iff, hUnif]
    exact Ideal.mem_span_singleton_self ϖ
  refine ⟨ϖ, ⟨hPiNeZero, fun a => ⟨fun ha => ?_, fun ha => lt_of_le_of_lt ha hPiValLt⟩⟩,
    fun a ha0 => ?_⟩
  · have haMem31 : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have hm : (⟨a, haMem31⟩ : O) ∈ IsLocalRing.maximalIdeal O :=
      (ValuationSubring.valuation_lt_one_iff O ⟨a, haMem31⟩).2 ha
    rw [hUnif, Ideal.mem_span_singleton'] at hm
    obtain ⟨c, hc⟩ := hm
    have hc' : a = (c : K) * ϖ := (congrArg Subtype.val hc).symm
    rw [hc', map_mul]
    exact mul_le_of_le_one_left' (O.valuation_le_one c)
  · rcases O.mem_or_inv_mem a with haMem31 | haMem31
    · have hNe63 : (⟨a, haMem31⟩ : O) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hNe63 hϖ
      refine ⟨n, ?_⟩
      have hu' : a = ((u : O) : K) * (ϖ : K) ^ n := by
        have := congrArg Subtype.val hu
        simpa using this
      rw [hu', map_mul, map_pow, O.valuation_unit u, one_mul, zpow_natCast]
    · have hNe63 : (⟨a⁻¹, haMem31⟩ : O) ≠ 0 := fun h =>
        inv_ne_zero ha0 (congrArg Subtype.val h)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hNe63 hϖ
      refine ⟨-(n : ℤ), ?_⟩
      have hu' : a⁻¹ = ((u : O) : K) * (ϖ : K) ^ n := by
        have := congrArg Subtype.val hu
        simpa using this
      have hValInv : O.valuation a⁻¹ = O.valuation (ϖ : K) ^ n := by
        rw [hu', map_mul, map_pow, O.valuation_unit u, one_mul]
      rw [map_inv₀] at hValInv
      rw [zpow_neg, zpow_natCast, ← hValInv, inv_inv]

end ArithmeticCore.PluriformRegularity
