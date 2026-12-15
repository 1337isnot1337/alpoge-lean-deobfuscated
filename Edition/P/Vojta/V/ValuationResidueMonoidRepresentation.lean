/- Reading edition
Extends the residue map on units and constructs a multiplicative representation in a
monoid algebra that detects when a ratio is congruent to one.
-/

module

public import P.Vojta.H.HasseResultantsAndApproximationCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly

open IsLocalRing

private theorem exists_unit_zpow_eq {K : Type*} [Field K] [IsAlgClosed K] (a : Kˣ) {n : ℤ}
    (hn : n ≠ 0) : ∃ b : Kˣ, b ^ n = a := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) (Int.natAbs_pos.mpr hn)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact a.ne_zero (by rw [← hc, zero_pow (Int.natAbs_pos.mpr hn).ne'])
  have hu : Units.mk0 c hc0 ^ n.natAbs = a := Units.ext (by simp [hc])
  rcases Int.natAbs_eq n with h | h
  · exact ⟨Units.mk0 c hc0, by rw [h, zpow_natCast, hu]⟩
  · exact ⟨(Units.mk0 c hc0)⁻¹, by rw [h, zpow_neg, inv_zpow, inv_inv, zpow_natCast, hu]⟩

@[instance_reducible]
private noncomputable def additiveUnitsDivisible (K : Type*) [Field K] [IsAlgClosed K] :
    DivisibleBy (Additive Kˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun hn a => by
    obtain ⟨b, hb⟩ := exists_unit_zpow_eq (Additive.toMul a) hn
    exact ⟨Additive.ofMul b, by simp only; rw [← ofMul_zpow, hb, ofMul_toMul]⟩

variable {Ω : Type} [Field Ω] (O : ValuationSubring Ω)

private abbrev ResidueAlgebraicClosure : Type := AlgebraicClosure (ResidueField O)

private def residueToClosure : O →+* ResidueAlgebraicClosure O :=
  (algebraMap (ResidueField O) (ResidueAlgebraicClosure O)).comp (residue O)

private def valuationUnitInclusion : Oˣ →* Ωˣ := Units.map O.subtype.toMonoidHom

private theorem exists_residue_unit_extension :
    ∃ s : Ωˣ →* (ResidueAlgebraicClosure O)ˣ, ∀ x : Oˣ,
      s (valuationUnitInclusion O x) = Units.map (residueToClosure O).toMonoidHom x := by
  have := additiveUnitsDivisible (ResidueAlgebraicClosure O)
  have hinj : Function.Injective (MonoidHom.toAdditive (valuationUnitInclusion O)) := by
    intro x y h
    have h' : (((valuationUnitInclusion O (Additive.toMul x) : Ωˣ) : Ω)) =
        ((valuationUnitInclusion O (Additive.toMul y) : Ωˣ) : Ω) :=
      congrArg (fun z : Additive Ωˣ => ((Additive.toMul z : Ωˣ) : Ω)) h
    exact Additive.toMul.injective (Units.ext (Subtype.ext h'))
  have hBaer := Module.Baer.of_divisible (Additive (ResidueAlgebraicClosure O)ˣ)
  obtain ⟨s, hs⟩ := hBaer.extension_property_addMonoidHom _ hinj
    (MonoidHom.toAdditive (Units.map (residueToClosure O).toMonoidHom))
  exact ⟨MonoidHom.toAdditive.symm s, fun x => DFunLike.congr_fun hs (Additive.ofMul x)⟩

private abbrev ResidueValueGroupAlgebra : Type := MonoidAlgebra (ResidueAlgebraicClosure O) O.ValueGroupˣ

private def unitValuation : Ωˣ →* O.ValueGroupˣ :=
  Units.map O.valuation.toMonoidWithZeroHom.toMonoidHom

private def unitMonomial (s : Ωˣ →* (ResidueAlgebraicClosure O)ˣ) : Ωˣ →* ResidueValueGroupAlgebra O where
  toFun x := MonoidAlgebra.single (unitValuation O x) (s x : ResidueAlgebraicClosure O)
  map_one' := by simp [MonoidAlgebra.one_def]
  map_mul' x y := by simp [MonoidAlgebra.single_mul_single]

open scoped Classical in
private def valuationMonomial (s : Ωˣ →* (ResidueAlgebraicClosure O)ˣ) : Ω →*₀ ResidueValueGroupAlgebra O where
  toFun y := if h : y = 0 then 0 else unitMonomial O s (Units.mk0 y h)
  map_zero' := by simp
  map_one' := by simp
  map_mul' x y := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [mul_ne_zero hx hy, hx, hy, dite_false, ← map_mul]
    exact congrArg _ (Units.ext rfl)

private theorem valuation_monomial_of_ne_zero (s : Ωˣ →* (ResidueAlgebraicClosure O)ˣ) {u : Ω} (hu : u ≠ 0) :
    valuationMonomial O s u = unitMonomial O s (Units.mk0 u hu) := by
  simp [valuationMonomial, hu]

private theorem exists_unit_of_valuation_eq_one2 {u : Ωˣ} (hu : O.valuation (u : Ω) = 1) :
    ∃ x : Oˣ, valuationUnitInclusion O x = u :=
  ⟨O.unitGroupMulEquiv ⟨u, hu⟩, Units.ext rfl⟩

private theorem residue_eq_one_iff_sub_small (x : Oˣ) :
    residueToClosure O (x : O) = 1 ↔ O.valuation (((x : O) : Ω) - 1) < 1 := by
  have key : residueToClosure O (x : O) = 1 ↔ residue O (x : O) = 1 := by
    rw [residueToClosure, RingHom.comp_apply, ← map_one (algebraMap (ResidueField O) _)]
    exact (algebraMap (ResidueField O) (ResidueAlgebraicClosure O)).injective.eq_iff
  rw [key, ← sub_eq_zero, ← map_one (residue O), ← map_sub, residue_eq_zero_iff,
    O.valuation_lt_one_iff]
  simp

private theorem unit_monomial_eq_one_iff (s : Ωˣ →* (ResidueAlgebraicClosure O)ˣ)
    (hs : ∀ x : Oˣ, s (valuationUnitInclusion O x) = Units.map (residueToClosure O).toMonoidHom x)
    (u : Ωˣ) : unitMonomial O s u = 1 ↔ O.valuation ((u : Ω) - 1) < 1 := by
  have hValOneIff : unitValuation O u = 1 ↔ O.valuation (u : Ω) = 1 := by
    rw [Units.ext_iff]
    rfl
  change MonoidAlgebra.single _ _ = MonoidAlgebra.single 1 1 ↔ _
  rw [MonoidAlgebra.single_inj]
  simp only [one_ne_zero, and_false, or_false]
  constructor
  · rintro ⟨hWitness, hvProp⟩
    obtain ⟨x, rfl⟩ := exists_unit_of_valuation_eq_one2 O (hValOneIff.mp hWitness)
    rw [hs, Units.coe_map] at hvProp
    exact (residue_eq_one_iff_sub_small O x).mp hvProp
  · intro h
    have hWitness : O.valuation (u : Ω) = 1 := by
      have := O.valuation.map_add_eq_of_lt_right (x := (u : Ω) - 1) (y := 1)
        (by rwa [map_one])
      rwa [sub_add_cancel, map_one] at this
    refine ⟨hValOneIff.mpr hWitness, ?_⟩
    obtain ⟨x, rfl⟩ := exists_unit_of_valuation_eq_one2 O hWitness
    rw [hs, Units.coe_map]
    exact (residue_eq_one_iff_sub_small O x).mpr h

theorem valuation_residue_representation : ValuationResidueRepresentation := by
  intro Ω _ _ O
  obtain ⟨s, hs⟩ := exists_residue_unit_extension O
  refine ⟨ResidueValueGroupAlgebra O, inferInstance, inferInstance,
    (algebraMap (ResidueAlgebraicClosure O) (ResidueValueGroupAlgebra O)).comp (residueToClosure O),
    valuationMonomial O s, fun y => ?_, fun y y' hy' => ?_⟩
  · simp only [RingHom.comp_apply, MonoidAlgebra.coe_algebraMap, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, MonoidAlgebra.single_eq_zero, residueToClosure]
    rw [map_eq_zero_iff _ (algebraMap (ResidueField O) (ResidueAlgebraicClosure O)).injective,
      residue_eq_zero_iff, O.valuation_lt_one_iff]
  · have hχ : ∀ u : Ω, valuationMonomial O s u = 1 ↔ O.valuation (u - 1) < 1 := by
      intro u
      by_cases hu : u = 0
      · subst hu
        simp [valuationMonomial]
      · rw [valuation_monomial_of_ne_zero O s hu]
        exact unit_monomial_eq_one_iff O s hs (Units.mk0 u hu)
    have hNe : valuationMonomial O s y' ≠ 0 := by
      rw [valuation_monomial_of_ne_zero O s hy']
      exact MonoidAlgebra.single_eq_zero.not.mpr (Units.ne_zero _)
    have hy : valuationMonomial O s y = valuationMonomial O s (y / y') * valuationMonomial O s y' := by
      rw [← map_mul, div_mul_cancel₀ y hy']
    rw [hy, ← hχ]
    exact ⟨fun h => mul_right_cancel₀ hNe (h.trans (one_mul _).symm),
      fun h => by rw [h, one_mul]⟩

end ArithmeticCore.V.AtlasAssembly
