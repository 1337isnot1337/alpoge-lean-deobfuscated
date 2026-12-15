/- Reading edition
Shows that a polynomial with a unit coefficient over a valuation ring with infinite
residue field takes a unit value at some integral point, and uses this to find good
specializations.
-/

module
public import P.AbelianHeights.D.DerivationChartComponentStatements
public import P.AbelianHeights.I.IntegralityTranscendenceToolkit

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.derivationChartImpliesScaled

open IsDedekindDomain NumberField Polynomial ArithmeticCore.AbelianHeights2.ValuativeNoetherNormalization

private theorem exists_unit_eval_of_unit_coeff {M : Type} [Field M] (V : ValuationSubring M)
    [Infinite (IsLocalRing.ResidueField V)] {σ : Type} (p : MvPolynomial σ V) {d : σ →₀ ℕ}
    (hd : IsUnit (p.coeff d)) : ∃ x : σ → V, IsUnit (MvPolynomial.eval x p) := by
  classical
  set pb := MvPolynomial.map (IsLocalRing.residue V) p with hpb
  have hMorph : pb ≠ 0 := by
    intro h0
    have := congrArg (fun q : MvPolynomial σ (IsLocalRing.ResidueField V) => q.coeff d) h0
    simp only [hpb, MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hd this
  obtain ⟨b, hb⟩ : ∃ b, MvPolynomial.eval b pb ≠ 0 := by
    by_contra! imported_bound_spec
    exact hMorph (MvPolynomial.funext fun y => by simpa using imported_bound_spec y)
  choose x hx using fun i => IsLocalRing.residue_surjective (R := V) (b i)
  refine ⟨x, ?_⟩
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
  have hres : IsLocalRing.residue V (MvPolynomial.eval x p) = MvPolynomial.eval b pb := by
    change IsLocalRing.residue V (MvPolynomial.eval₂ (RingHom.id _) x p) = _
    rw [MvPolynomial.eval₂_comp_left, hpb, MvPolynomial.eval_map, RingHom.comp_id]
    congr 1
    funext i
    exact hx i
  rw [hres]
  exact hb

private theorem exists_integral_point_eval_unit {L M : Type} [Field L] [NumberField L] [Field M] [Algebra L M]
    (w : HeightOneSpectrum (𝓞 L)) (V : ValuationSubring M)
    [Infinite (IsLocalRing.ResidueField V)]
    (hV : ∀ c : L, algebraMap L M c ∈ V ↔ w.valuation L c ≤ 1) {σ : Type}
    (h : MvPolynomial σ L) (hle : ∀ d, w.valuation L (h.coeff d) ≤ 1)
    (hCoeffUnit2 : ∃ d, w.valuation L (h.coeff d) = 1) :
    ∃ x : σ → M, (∀ i, x i ∈ V) ∧ MvPolynomial.eval x (h.map (algebraMap L M)) ∈ V ∧
      MvPolynomial.eval x (h.map (algebraMap L M)) ≠ 0 ∧
      (MvPolynomial.eval x (h.map (algebraMap L M)))⁻¹ ∈ V := by
  classical
  have hrange :
      h.map (algebraMap L M) ∈ Set.range (MvPolynomial.map (σ := σ) (algebraMap V M)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro y hy
    obtain ⟨e, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hy
    rw [MvPolynomial.coeff_map]
    exact ⟨⟨_, (hV _).2 (hle e)⟩, rfl⟩
  obtain ⟨hV', hEvalMem16⟩ := hrange
  obtain ⟨d, hd⟩ := hCoeffUnit2
  have hunit : IsUnit (hV'.coeff d) := by
    have hc : ((hV'.coeff d : V) : M) = algebraMap L M (h.coeff d) := by
      rw [← MvPolynomial.coeff_map, ← hEvalMem16, MvPolynomial.coeff_map]
      rfl
    have h0 : h.coeff d ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hd
      exact zero_ne_one hd
    have hinv : algebraMap L M (h.coeff d)⁻¹ ∈ V := (hV _).2 (by rw [map_inv₀, hd, inv_one])
    refine isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    change ((hV'.coeff d : V) : M) * algebraMap L M (h.coeff d)⁻¹ = 1
    rw [hc, ← map_mul, mul_inv_cancel₀ h0, map_one]
  obtain ⟨x, u, hu⟩ := exists_unit_eval_of_unit_coeff V hV' hunit
  have heval : MvPolynomial.eval (fun i => (x i : M)) (h.map (algebraMap L M)) =
      ((MvPolynomial.eval x hV' : V) : M) := by
    rw [← hEvalMem16, MvPolynomial.eval_map]
    change _ = algebraMap V M (MvPolynomial.eval₂ (RingHom.id _) x hV')
    rw [MvPolynomial.eval₂_comp_left, RingHom.comp_id]
    rfl
  have hmul : ((u : V) : M) * (((u⁻¹ : Vˣ) : V) : M) = 1 := by
    change (((u : V) * ((u⁻¹ : Vˣ) : V) : V) : M) = ((1 : V) : M)
    rw [Units.mul_inv]
  refine ⟨fun i => x i, fun i => (x i).2, ?_, ?_, ?_⟩
  · rw [heval]
    exact (MvPolynomial.eval x hV').2
  · rw [heval, ← hu]
    exact left_ne_zero_of_mul_eq_one hmul
  · rw [heval, ← hu, ← eq_inv_of_mul_eq_one_right hmul]
    exact ((u⁻¹ : Vˣ) : V).2

public theorem exists_good_specialization2 : splittingSpecializationExists := by
  intro L _ _ g m w h P Ω _ _ _ hle hCoeffUnit2 _
  classical
  let M : IntermediateField L Ω := algebraicClosure L Ω
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed L
  obtain ⟨V, hV⟩ := exists_valuationSubring_extending_place (M := M) w
  have := infinite_residueField_of_isAlgClosed V
  obtain ⟨x, hxV, hEvalMem16, hhNonneg2, hHeightAux9⟩ := exists_integral_point_eval_unit w V hV h hle hCoeffUnit2
  let specialize2 : Fin m → M[X] := fun k =>
    ((P k).map (MvPolynomial.map (algebraMap L M))).map (MvPolynomial.eval x)
  let T : Finset M := Finset.univ.image x ∪ Finset.univ.biUnion fun k => (specialize2 k).roots.toFinset
  let S : Finset Ω := T.image (algebraMap M Ω)
  let E : IntermediateField L Ω := IntermediateField.adjoin L (S : Set Ω)
  have hELeM : E ≤ M := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hs
    exact e.2
  have : FiniteDimensional L E := by
    refine IntermediateField.finiteDimensional_adjoin fun s hs => ?_
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hs
    exact (mem_algebraicClosure_iff.1 e.2).isIntegral
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  have : FiniteDimensional ℚ E := Module.Finite.trans L E
  have : NumberField E := {}
  let f : E →+* M := (IntermediateField.inclusion hELeM).toRingHom
  have hf : ∀ c : L, f (algebraMap L E c) = algebraMap L M c := fun c =>
    (IntermediateField.inclusion hELeM).commutes c
  have hMemRange : ∀ e ∈ T, algebraMap M Ω e ∈ E := fun e he =>
    IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ he))
  let u₀ : Fin g → E := fun i =>
    ⟨algebraMap M Ω (x i), hMemRange _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))⟩
  have hfu : ∀ i, f (u₀ i) = x i := fun i => Subtype.ext rfl
  have hAux : f.comp ((MvPolynomial.eval u₀).comp (MvPolynomial.map (algebraMap L E))) =
      (MvPolynomial.eval x).comp (MvPolynomial.map (algebraMap L M)) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp [hf]
    · simp [hfu]
  have hMulAux11 : ∀ p : MvPolynomial (Fin g) L,
      f (MvPolynomial.eval u₀ (p.map (algebraMap L E))) =
        MvPolynomial.eval x (p.map (algebraMap L M)) :=
    fun p => RingHom.congr_fun hAux p
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w.ne_bot
  set q : L := algebraMap (𝓞 L) L p with hq
  have hqPos2 : q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).2 hp0
  have hqLower : w.valuation L q < 1 := (w.valuation_lt_one_iff_mem p).2 hp
  have hqV : algebraMap L M q⁻¹ ∉ V := by
    rw [hV]
    exact (valuation_lt_one_iff_inv_not_le _ hqPos2).1 hqLower
  obtain ⟨gens, hValE2⟩ := exists_place_of_valuationSubring f V ⟨algebraMap L E q⁻¹, by
    rw [hf]
    exact hqV⟩
  refine ⟨E, inferInstance, gens, u₀, ?_, ?_, ?_, ?_⟩
  · intro c
    by_cases hc : c = 0
    · simp [hc]
    have hc' : algebraMap L E c ≠ 0 := (map_ne_zero_iff _ (algebraMap L E).injective).2 hc
    rw [valuation_lt_one_iff_inv_not_le _ hc', valuation_lt_one_iff_inv_not_le _ hc, ← map_inv₀, hValE2,
      hf, hV]
  · intro i
    rw [hValE2, hfu]
    exact hxV i
  · have hfe := hMulAux11 h
    have he0 : MvPolynomial.eval u₀ (h.map (algebraMap L E)) ≠ 0 := fun h0 =>
      hhNonneg2 (by rw [← hfe, h0, map_zero])
    refine le_antisymm ((hValE2 _).2 (hfe ▸ hEvalMem16)) (not_lt.1 fun hlt => ?_)
    rw [valuation_lt_one_iff_inv_not_le _ he0, hValE2, map_inv₀, hfe] at hlt
    exact hlt hHeightAux9
  · intro k
    have hQ : (((P k).map (MvPolynomial.map (algebraMap L E))).map (MvPolynomial.eval u₀)).map f =
        specialize2 k := by
      simp only [specialize2, Polynomial.map_map, ← RingHom.comp_assoc, hAux]
    refine Splits.of_splits_map f ?_ ?_
    · rw [hQ]
      exact IsAlgClosed.splits _
    · intro a ha
      rw [hQ] at ha
      have haSpec : a ∈ T := Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Multiset.mem_toFinset.2 ha⟩)
      exact ⟨⟨algebraMap M Ω a, hMemRange a haSpec⟩, Subtype.ext rfl⟩

end ArithmeticCore.AbelianHeights2.Neron2.derivationChartImpliesScaled
