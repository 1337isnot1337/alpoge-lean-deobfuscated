/- Reading edition
Uses étale chart localization at the reduction kernel to establish discrete valuation
properties, control the residue field, and prove transcendence of reduced chart
coordinates.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace generic_component_properties

open IsLocalRing Polynomial IntermediateField

variable {M : ImportedModel} (Γ : RelativeHeightBounds M)

theorem residue_eq_zero_iff_valuation_lt_one (hC : Estimates8) (f : Γ.V) : Γ.ρ f = 0 ↔ Γ.V.valuation f.1 < 1 :=
  (hC M.K Γ.L Γ.V Γ.ρ ⊤ Γ.surjective_to_field).1 f

theorem base_valuation_lt_one_iff (hC : Estimates8) (a : M.O) :
    Γ.V.valuation (algebraMap M.O M.K a) < 1 ↔ a ∈ maximalIdeal M.O := by
  rw [← residue_eq_zero_iff_valuation_lt_one Γ hC ⟨_, Γ.base a⟩, Γ.const, map_eq_zero_iff _ (algebraMap M.residueField4 Γ.L).injective,
    residue_eq_zero_iff]

theorem constant_mem_iff_in_base_range (hC : Estimates8) (a : M.F) :
    algebraMap M.F M.K a ∈ Γ.V ↔ a ∈ (algebraMap M.O M.F).range := by
  constructor
  · intro ha
    rcases ValuationRing.isInteger_or_isInteger M.O a with h | h
    · obtain ⟨b, hb⟩ := h
      exact ⟨b, hb⟩
    · obtain ⟨b, hb⟩ := h
      by_cases hu : IsUnit b
      · refine ⟨(hu.unit⁻¹ : M.Oˣ), ?_⟩
        have hb' : algebraMap M.O M.F b = a⁻¹ := hb
        rw [← inv_inv a, ← hb', map_units_inv]
        rfl
      · have hm : b ∈ maximalIdeal M.O := hu
        have hlt := (base_valuation_lt_one_iff Γ hC b).2 hm
        have hb' : algebraMap M.O M.K b = (algebraMap M.F M.K a)⁻¹ := by
          rw [IsScalarTower.algebraMap_apply M.O M.F M.K, show algebraMap M.O M.F b = a⁻¹ from hb,
            map_inv₀]
        by_cases ha0 : a = 0
        · exact ⟨0, by simp [ha0]⟩
        exfalso
        have hNonzero : algebraMap M.F M.K a ≠ 0 := by simpa using ha0
        have h1 : Γ.V.valuation (algebraMap M.F M.K a) *
            Γ.V.valuation (algebraMap M.O M.K b) = 1 := by
          rw [← map_mul, hb', mul_inv_cancel₀ hNonzero, map_one]
        have hle := (Γ.V.valuation_le_one_iff _).2 ha
        have : Γ.V.valuation (algebraMap M.F M.K a) * Γ.V.valuation (algebraMap M.O M.K b) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt
        exact absurd h1 (ne_of_lt this)
  · rintro ⟨b, rfl⟩
    rw [← IsScalarTower.algebraMap_apply]
    exact Γ.base b


section GaussianRayAgreement

variable {C : Subalgebra M.O M.K} (hRestrict : (C : Set M.K) ⊆ Γ.V)

def genericFiberProjection : C →+* Γ.V where
  toFun c := ⟨c.1, hRestrict c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def centerIdeal4 : Ideal C := (maximalIdeal Γ.V).comap (genericFiberProjection Γ hRestrict)

instance : (centerIdeal4 Γ hRestrict).IsPrime := Ideal.comap_isPrime _ _

theorem mem_centerIdeal_iff2 (c : C) : c ∈ centerIdeal4 Γ hRestrict ↔ Γ.V.valuation c.1 < 1 :=
  Γ.V.valuation_lt_one_iff (genericFiberProjection Γ hRestrict c)

theorem residue_eq_zero_iff_mem_prime (hC : Estimates8) (c : C) :
    Γ.ρ (genericFiberProjection Γ hRestrict c) = 0 ↔ c ∈ centerIdeal4 Γ hRestrict := by
  rw [residue_eq_zero_iff_valuation_lt_one Γ hC, mem_centerIdeal_iff2]
  rfl

theorem residue_aeval_eq_aeval_map {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w) (g : M.O[X]) :
    Γ.ρ (genericFiberProjection Γ hRestrict (aeval (⟨w, hw⟩ : C) g)) = aeval (Γ.ρ z) (g.map (residue M.O)) := by
  have h := Polynomial.ringHom_ext
    (f := (Γ.ρ.comp (genericFiberProjection Γ hRestrict)).comp (aeval (⟨w, hw⟩ : C)).toRingHom)
    (g := (aeval (Γ.ρ z)).toRingHom.comp (mapRingHom (residue M.O))) (fun a => ?_) ?_
  · exact DFunLike.congr_fun h g
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
      coe_mapRingHom, map_C]
    exact Γ.const a
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
      coe_mapRingHom, map_X]
    exact congrArg Γ.ρ (Subtype.ext hz.symm)

theorem is_unit_residue_of_prime_compl (hC : Estimates8) (s : (centerIdeal4 Γ hRestrict).primeCompl) :
    IsUnit ((Γ.ρ.comp (genericFiberProjection Γ hRestrict)) s) :=
  isUnit_iff_ne_zero.2 fun h => s.2 ((residue_eq_zero_iff_mem_prime Γ hRestrict hC s).1 h)

def reduce2 (hC : Estimates8) : Localization.AtPrime (centerIdeal4 Γ hRestrict) →+* Γ.L :=
  IsLocalization.lift (M := (centerIdeal4 Γ hRestrict).primeCompl) (is_unit_residue_of_prime_compl Γ hRestrict hC)

theorem residue_eq_mul_localization_image (hC : Estimates8) (c : C) (s : (centerIdeal4 Γ hRestrict).primeCompl) :
    Γ.ρ (genericFiberProjection Γ hRestrict c) =
      Γ.ρ (genericFiberProjection Γ hRestrict s) * reduce2 Γ hRestrict hC (IsLocalization.mk' _ c s) := by
  unfold reduce2
  exact (IsLocalization.lift_mk'_spec (S := Localization.AtPrime (centerIdeal4 Γ hRestrict))
    (is_unit_residue_of_prime_compl Γ hRestrict hC) c _ s).1 rfl

theorem localization_residue_is_local_hom (hC : Estimates8) : IsLocalHom (reduce2 Γ hRestrict hC) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (centerIdeal4 Γ hRestrict).primeCompl x
  dsimp only at hx
  rw [IsLocalization.AtPrime.isUnit_mk'_iff]
  intro hc
  have h := residue_eq_mul_localization_image Γ hRestrict hC c s
  rw [(residue_eq_zero_iff_mem_prime Γ hRestrict hC c).2 hc] at h
  have hs : Γ.ρ (genericFiberProjection Γ hRestrict s) ≠ 0 := fun h0 => s.2 ((residue_eq_zero_iff_mem_prime Γ hRestrict hC s).1 h0)
  exact hx.ne_zero ((mul_eq_zero.1 h.symm).resolve_left hs)

def upper_companion (hC : Estimates8) : (centerIdeal4 Γ hRestrict).ResidueField →+* Γ.L :=
  haveI := localization_residue_is_local_hom Γ hRestrict hC
  IsLocalRing.ResidueField.lift (reduce2 Γ hRestrict hC)

theorem residue_field_lift_apply_residue (hC : Estimates8) (x : Localization.AtPrime (centerIdeal4 Γ hRestrict)) :
    upper_companion Γ hRestrict hC (residue _ x) = reduce2 Γ hRestrict hC x := by
  have := localization_residue_is_local_hom Γ hRestrict hC
  exact IsLocalRing.ResidueField.lift_residue_apply _ _

theorem surjective_upperCompanion (hC : Estimates8)
    (hloc : ∀ f ∈ Γ.V, ∃ s ∈ C, Γ.V.valuation s = 1 ∧ s * f ∈ C) :
    Function.Surjective (upper_companion Γ hRestrict hC) := by
  intro y
  obtain ⟨f, rfl⟩ := Γ.surjective_to_field y
  obtain ⟨s, hs, hWitness, hMulEvalBound⟩ := hloc f.1 f.2
  have homogeneous_eq_span_variable_pow : (⟨s, hs⟩ : C) ∈ (centerIdeal4 Γ hRestrict).primeCompl := by
    show ¬ _ ∈ centerIdeal4 Γ hRestrict
    rw [mem_centerIdeal_iff2]
    simp [hWitness]
  refine ⟨residue _ (IsLocalization.mk' _ (⟨s * f.1, hMulEvalBound⟩ : C) ⟨⟨s, hs⟩, homogeneous_eq_span_variable_pow⟩), ?_⟩
  rw [residue_field_lift_apply_residue]
  have h := residue_eq_mul_localization_image Γ hRestrict hC ⟨s * f.1, hMulEvalBound⟩ ⟨⟨s, hs⟩, homogeneous_eq_span_variable_pow⟩
  have h2 : genericFiberProjection Γ hRestrict ⟨s * f.1, hMulEvalBound⟩ = genericFiberProjection Γ hRestrict ⟨s, hs⟩ * f := rfl
  have hs0 : Γ.ρ (genericFiberProjection Γ hRestrict ⟨s, hs⟩) ≠ 0 := fun h0 => homogeneous_eq_span_variable_pow ((residue_eq_zero_iff_mem_prime Γ hRestrict hC _).1 h0)
  rw [h2, map_mul] at h
  exact (mul_left_cancel₀ hs0 h).symm

end GaussianRayAgreement


section Finite

variable {C : Subalgebra M.O M.K} (hRestrict : (C : Set M.K) ⊆ Γ.V)

theorem residue_aeval_mem_adjoin_simple {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w) (g : M.O[X]) :
    Γ.ρ (genericFiberProjection Γ hRestrict (aeval (⟨w, hw⟩ : C) g)) ∈ M.residueField4⟮Γ.ρ z⟯ := by
  rw [residue_aeval_eq_aeval_map Γ hRestrict hw z hz]
  exact IntermediateField.algebra_adjoin_le_adjoin M.residueField4 _ (aeval_mem_adjoin_singleton M.residueField4 _)

set_option maxHeartbeats 800000 in
include hRestrict in
theorem finite_pairs (hC : Estimates8) {w : M.K} (hw : w ∈ C)
    (het : (aeval (⟨w, hw⟩ : C) : M.O[X] →ₐ[M.O] C).toRingHom.Etale)
    (hloc : ∀ f ∈ Γ.V, ∃ s ∈ C, Γ.V.valuation s = 1 ∧ s * f ∈ C) (z : Γ.V) (hz : z.1 = w) :
    FiniteDimensional M.residueField4⟮Γ.ρ z⟯ Γ.L := by
  classical
  let : Algebra M.O[X] C := (aeval (⟨w, hw⟩ : C)).toRingHom.toAlgebra
  have : Algebra.Etale M.O[X] C := het
  let q := centerIdeal4 Γ hRestrict
  let p' := q.under M.O[X]
  let := Localization.AtPrime.algebraOfLiesOver p' q
  have hfin : Module.Finite p'.ResidueField q.ResidueField := inferInstance
  have mem_closure_int : ∀ g : M.O[X], upper_companion Γ hRestrict hC (algebraMap M.O[X] q.ResidueField g) ∈ M.residueField4⟮Γ.ρ z⟯ := by
    intro g
    change upper_companion Γ hRestrict hC (residue _ (algebraMap C (Localization.AtPrime q)
      (aeval (⟨w, hw⟩ : C) g))) ∈ _
    rw [residue_field_lift_apply_residue]
    unfold reduce2
    rw [IsLocalization.lift_eq]
    exact residue_aeval_mem_adjoin_simple Γ hRestrict hw z hz g
  have hg' : ∀ g : M.O[X], upper_companion Γ hRestrict hC (algebraMap p'.ResidueField q.ResidueField
      (residue _ (algebraMap M.O[X] (Localization.AtPrime p') g))) ∈ M.residueField4⟮Γ.ρ z⟯ := by
    intro g
    have e : residue (Localization.AtPrime p') (algebraMap M.O[X] _ g) =
      algebraMap M.O[X] p'.ResidueField g := rfl
    rw [e, ← IsScalarTower.algebraMap_apply]
    exact mem_closure_int g
  have hbase : ∀ a : p'.ResidueField,
      upper_companion Γ hRestrict hC (algebraMap p'.ResidueField q.ResidueField a) ∈ M.residueField4⟮Γ.ρ z⟯ := by
    intro a
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective p'.primeCompl x
    dsimp only
    have hspec := IsLocalization.mk'_spec (Localization.AtPrime p') g s
    have hs : residue (Localization.AtPrime p') (algebraMap M.O[X] _ (s : M.O[X])) ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
      exact IsLocalization.map_units _ s
    have heq : residue _ (IsLocalization.mk' (Localization.AtPrime p') g s) =
        residue _ (algebraMap M.O[X] (Localization.AtPrime p') g) /
          residue _ (algebraMap M.O[X] (Localization.AtPrime p') (s : M.O[X])) := by
      rw [eq_div_iff hs, ← map_mul, hspec]
    rw [heq, map_div₀, map_div₀]
    exact div_mem (hg' g) (hg' s)
  obtain ⟨T, hT⟩ := hfin.fg_top
  refine Module.Finite.of_fg_top ⟨T.image (upper_companion Γ hRestrict hC), ?_⟩
  rw [eq_top_iff]
  rintro y -
  obtain ⟨r, rfl⟩ := surjective_upperCompanion Γ hRestrict hC hloc y
  have hr : r ∈ Submodule.span p'.ResidueField (T : Set q.ResidueField) := hT ▸ Submodule.mem_top
  induction hr using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    rw [Finset.coe_image]
    exact ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have e : upper_companion Γ hRestrict hC (a • x) =
        upper_companion Γ hRestrict hC (algebraMap p'.ResidueField q.ResidueField a) * upper_companion Γ hRestrict hC x := by
      rw [← map_mul, ← Algebra.smul_def a x]
    rw [e]
    exact Submodule.smul_mem _ (⟨_, hbase a⟩ : M.residueField4⟮Γ.ρ z⟯) hx

end Finite

section Gen

variable {C : Subalgebra M.O M.K} (hRestrict : (C : Set M.K) ⊆ Γ.V)

include hRestrict in
theorem valuation_lt_one_iff_zero_or_inv (hC : Estimates8) {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w)
    (ht : Transcendental M.residueField4 (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) (g : M.O[X]) :
    Γ.V.valuation (aeval (⟨w, hw⟩ : C) g).1 < 1 ↔ g ∈ Ideal.span {Polynomial.C π} := by
  rw [← mem_centerIdeal_iff2 Γ hRestrict, ← residue_eq_zero_iff_mem_prime Γ hRestrict hC, residue_aeval_eq_aeval_map Γ hRestrict hw z hz,
    Ideal.mem_span_singleton, Polynomial.C_dvd_iff_dvd_coeff]
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  constructor
  · intro h n
    have h0 : g.map (residue M.O) = 0 := (transcendental_iff.1 ht) _ h
    have := congrArg (fun p => Polynomial.coeff p n) h0
    simp only [coeff_map, coeff_zero, residue_eq_zero_iff, hm] at this
    exact Ideal.mem_span_singleton.1 this
  · intro h
    have h0 : g.map (residue M.O) = 0 := by
      ext n
      rw [coeff_map, coeff_zero, residue_eq_zero_iff, hm]
      exact Ideal.mem_span_singleton.2 (h n)
    rw [h0, map_zero]

include hRestrict in
theorem maximal_ideal_eq_span_uniformizer (hC : Estimates8) {w : M.K} (hw : w ∈ C)
    (het : (aeval (⟨w, hw⟩ : C) : M.O[X] →ₐ[M.O] C).toRingHom.Etale) (z : Γ.V) (hz : z.1 = w)
    (ht : Transcendental M.residueField4 (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) :
    maximalIdeal (Localization.AtPrime (centerIdeal4 Γ hRestrict)) =
      Ideal.span {algebraMap C (Localization.AtPrime (centerIdeal4 Γ hRestrict)) (algebraMap M.O C π)} := by
  let : Algebra M.O[X] C := (aeval (⟨w, hw⟩ : C)).toRingHom.toAlgebra
  have : Algebra.Etale M.O[X] C := het
  let q := centerIdeal4 Γ hRestrict
  let p' := q.under M.O[X]
  let := Localization.AtPrime.algebraOfLiesOver p' q
  have hu : Algebra.IsUnramifiedAt M.O[X] q := inferInstance
  have h := ((Algebra.isUnramifiedAt_iff_map_eq M.O[X] p' q).1 hu).2
  have hp' : p' = Ideal.span {Polynomial.C π} := by
    ext g
    rw [← valuation_lt_one_iff_zero_or_inv Γ hRestrict hC hw z hz ht hπ g, ← mem_centerIdeal_iff2 Γ hRestrict]
    rfl
  rw [← h, hp', Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply M.O[X] C]
  congr 3
  exact aeval_C _ _

end Gen


section Local

variable {C : Subalgebra M.O M.K} (hRestrict : (C : Set M.K) ⊆ Γ.V)

theorem valuation_prime_compl_eq_one (s : (centerIdeal4 Γ hRestrict).primeCompl) : Γ.V.valuation (s : C).1 = 1 :=
  le_antisymm ((Γ.V.valuation_le_one_iff _).2 (hRestrict (s : C).2))
    (not_lt.1 fun h => s.2 ((mem_centerIdeal_iff2 Γ hRestrict _).2 h))

theorem is_unit_map_prime_compl (s : (centerIdeal4 Γ hRestrict).primeCompl) : IsUnit (algebraMap C M.K s) := by
  refine isUnit_iff_ne_zero.2 fun h => ?_
  have := valuation_prime_compl_eq_one Γ hRestrict s
  rw [show (s : C).1 = 0 from h, map_zero] at this
  exact zero_ne_one this

def copyIndex : Localization.AtPrime (centerIdeal4 Γ hRestrict) →+* M.K :=
  IsLocalization.lift (M := (centerIdeal4 Γ hRestrict).primeCompl) (is_unit_map_prime_compl Γ hRestrict)

theorem localization_image_mul_denominator (c : C) (s : (centerIdeal4 Γ hRestrict).primeCompl) :
    copyIndex Γ hRestrict (IsLocalization.mk' _ c s) * (s : C).1 = c.1 := by
  unfold copyIndex
  have := (IsLocalization.lift_mk'_spec (S := Localization.AtPrime (centerIdeal4 Γ hRestrict))
    (is_unit_map_prime_compl Γ hRestrict) c _ s).1 rfl
  rw [mul_comm]
  exact this.symm

theorem localization_image_algebra_map (c : C) : copyIndex Γ hRestrict (algebraMap C _ c) = algebraMap C M.K c :=
  IsLocalization.lift_eq _ _

theorem valuation_localization_image_le_one (x : Localization.AtPrime (centerIdeal4 Γ hRestrict)) : Γ.V.valuation (copyIndex Γ hRestrict x) ≤ 1 := by
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (centerIdeal4 Γ hRestrict).primeCompl x
  dsimp only
  have h := congrArg Γ.V.valuation (localization_image_mul_denominator Γ hRestrict c s)
  rw [map_mul, valuation_prime_compl_eq_one, mul_one] at h
  rw [h]
  exact (Γ.V.valuation_le_one_iff _).2 (hRestrict c.2)

theorem valuation_nonunit_image_lt_one (x : Localization.AtPrime (centerIdeal4 Γ hRestrict)) (hx : ¬ IsUnit x) :
    Γ.V.valuation (copyIndex Γ hRestrict x) < 1 := by
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (centerIdeal4 Γ hRestrict).primeCompl x
  dsimp only at hx ⊢
  rw [IsLocalization.AtPrime.isUnit_mk'_iff] at hx
  have h := congrArg Γ.V.valuation (localization_image_mul_denominator Γ hRestrict c s)
  rw [map_mul, valuation_prime_compl_eq_one, mul_one] at h
  rw [h]
  exact (mem_centerIdeal_iff2 Γ hRestrict c).1 (not_not.1 hx)

theorem exists_localization_preimage [IsFractionRing C M.K] [ValuationRing (Localization.AtPrime (centerIdeal4 Γ hRestrict))]
    (f : M.K) (hf : f ∈ Γ.V) : ∃ x, copyIndex Γ hRestrict x = f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) f
  have hNonneg6 : algebraMap C M.K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap C (Localization.AtPrime (centerIdeal4 Γ hRestrict)) a)
    (algebraMap C _ b)
  · have h1 := congrArg (copyIndex Γ hRestrict) hc
    rw [map_mul, localization_image_algebra_map, localization_image_algebra_map] at h1
    have ha : algebraMap C M.K a ≠ 0 := by
      rintro h
      exact hNonneg6 (by rw [← h1]; exact mul_eq_zero_of_left h _)
    have hc0 : copyIndex Γ hRestrict c ≠ 0 := by
      rintro h
      exact hNonneg6 (by rw [← h1]; exact mul_eq_zero_of_right _ h)
    by_cases hu : IsUnit c
    · refine ⟨((hu.unit⁻¹ : (Localization.AtPrime (centerIdeal4 Γ hRestrict))ˣ) : _), ?_⟩
      rw [map_units_inv, IsUnit.unit_spec, ← h1]
      field_simp
    · exfalso
      have hlt := valuation_nonunit_image_lt_one Γ hRestrict c hu
      have hProdBound : (algebraMap C M.K a / algebraMap C M.K b) * copyIndex Γ hRestrict c = 1 := by
        rw [← h1]
        field_simp
      have := congrArg Γ.V.valuation hProdBound
      rw [map_mul, map_one] at this
      have hle := (Γ.V.valuation_le_one_iff _).2 hf
      exact absurd this (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt))
  · have h1 := congrArg (copyIndex Γ hRestrict) hc
    rw [map_mul, localization_image_algebra_map, localization_image_algebra_map] at h1
    exact ⟨c, by rw [← h1]; field_simp⟩

end Local


theorem base_algebra_map_ne_zero {a : M.O} (ha : a ≠ 0) : algebraMap M.O M.K a ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
  exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)

theorem local_properties_of_chart (hC : Estimates8) (hScaled : ChartRingProperties) {c : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.toImportedCharts) (hVAux4 : (c.1 : Set M.K) ⊆ Γ.V) (z : Γ.V) (hz : z.1 = c.2)
    (ht : Transcendental M.residueField4 (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) :
    (∀ f ∈ Γ.V, ∃ s ∈ c.1, Γ.V.valuation s = 1 ∧ s * f ∈ c.1) ∧ IsNoetherianRing Γ.V ∧
      ∀ f ∈ Γ.V, Γ.V.valuation f < 1 → ∃ g ∈ Γ.V, f = algebraMap M.O M.K π * g := by
  obtain ⟨hfr, hw, het⟩ := M.atlas.chart2 c hc
  have hNoetherian : IsNoetherianRing c.1 := (hScaled M.O M.K c.1 c.2 (M.atlas.chart2 c hc)).1
  let D := Localization.AtPrime (centerIdeal4 Γ hVAux4)
  have : IsNoetherianRing D :=
    IsLocalization.isNoetherianRing (centerIdeal4 Γ hVAux4).primeCompl D hNoetherian
  have hmax := maximal_ideal_eq_span_uniformizer Γ hVAux4 hC hw het z hz ht hπ
  have hPos12 : algebraMap c.1 D (algebraMap M.O c.1 π) ≠ 0 := by
    intro h
    have h' := IsLocalization.injective D (Ideal.primeCompl_le_nonZeroDivisors (centerIdeal4 Γ hVAux4))
      (h.trans (map_zero _).symm)
    exact base_algebra_map_ne_zero hπ.ne_zero (congrArg Subtype.val h')
  have hParamBound2 : ¬ IsField D := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    exact hPos12
  have : ValuationRing D := ((IsDiscreteValuationRing.TFAE D hParamBound2).out 5 2).1
    (⟨⟨_, hmax⟩⟩ : (maximalIdeal D).IsPrincipal)
  have hsurj := exists_localization_preimage Γ hVAux4 (C := c.1)
  refine ⟨fun f hf => ?_, ?_, fun f hf hlt => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj f hf
    obtain ⟨⟨c', s⟩, rfl⟩ := IsLocalization.mk'_surjective (centerIdeal4 Γ hVAux4).primeCompl x
    refine ⟨(s : c.1).1, (s : c.1).2, valuation_prime_compl_eq_one Γ hVAux4 s, ?_⟩
    dsimp only
    rw [mul_comm, localization_image_mul_denominator]
    exact c'.2
  · let ψ : D →+* Γ.V := (copyIndex Γ hVAux4).codRestrict Γ.V
      fun x => (Γ.V.valuation_le_one_iff _).1 (valuation_localization_image_le_one Γ hVAux4 x)
    refine isNoetherianRing_of_surjective D Γ.V ψ fun f => ?_
    obtain ⟨x, hx⟩ := hsurj f.1 f.2
    exact ⟨x, Subtype.ext hx⟩
  · obtain ⟨x, rfl⟩ := hsurj f hf
    have hx : ¬ IsUnit x := by
      intro hu
      have h1 : copyIndex Γ hVAux4 x * copyIndex Γ hVAux4 ((hu.unit⁻¹ : Dˣ) : D) = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      have := congrArg Γ.V.valuation h1
      rw [map_mul, map_one] at this
      exact absurd this
        (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' (valuation_localization_image_le_one Γ hVAux4 _)) hlt))
    have hxm : x ∈ maximalIdeal D := (IsLocalRing.mem_maximalIdeal x).2 hx
    rw [hmax, Ideal.mem_span_singleton'] at hxm
    obtain ⟨y, rfl⟩ := hxm
    refine ⟨copyIndex Γ hVAux4 y, (Γ.V.valuation_le_one_iff _).1 (valuation_localization_image_le_one Γ hVAux4 y), ?_⟩
    rw [map_mul, localization_image_algebra_map, mul_comm, ← IsScalarTower.algebraMap_apply]

theorem transcendental_of_finiteDimensional (z y : Γ.V) (ht : Transcendental M.residueField4 (Γ.ρ z))
    (h1 : FiniteDimensional M.residueField4⟮Γ.ρ y⟯ Γ.L) : Transcendental M.residueField4 (Γ.ρ y) := by
  intro halg
  have h2 : FiniteDimensional M.residueField4 M.residueField4⟮Γ.ρ y⟯ :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have h3 : FiniteDimensional M.residueField4 Γ.L := Module.Finite.trans M.residueField4⟮Γ.ρ y⟯ Γ.L
  exact ht (Algebra.IsAlgebraic.isAlgebraic (Γ.ρ z))

end generic_component_properties

theorem generic_component_properties : ImplicationChain := by
  intro hScaled _ hC M Γ
  obtain ⟨c, hc, hVAux4, z, hz, ht⟩ := Γ.generic2
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  obtain ⟨hloc, hNoetherian, hmax⟩ := generic_component_properties.local_properties_of_chart Γ hC hScaled hc hVAux4 z hz ht hπ
  obtain ⟨-, hw, het⟩ := M.atlas.chart2 c hc
  have hPiMemMaximal2 : π ∈ IsLocalRing.maximalIdeal M.O := (IsLocalRing.mem_maximalIdeal π).2 hπ.not_isUnit
  have hϖ : Γ.V.valuation (algebraMap M.O M.K π) < 1 := (generic_component_properties.base_valuation_lt_one_iff Γ hC π).2 hPiMemMaximal2
  let ϖ : Γ.V := ⟨_, Γ.base π⟩
  have hVarpiPos : ϖ ≠ 0 := fun h => generic_component_properties.base_algebra_map_ne_zero hπ.ne_zero (congrArg Subtype.val h)
  have hmV : IsLocalRing.maximalIdeal Γ.V = Ideal.span {ϖ} := by
    ext f
    rw [Ideal.mem_span_singleton', ValuationSubring.valuation_lt_one_iff]
    constructor
    · intro h
      obtain ⟨g, hg, he⟩ := hmax f.1 f.2 h
      exact ⟨⟨g, hg⟩, Subtype.ext (by rw [he, mul_comm]; rfl)⟩
    · rintro ⟨g, rfl⟩
      change Γ.V.valuation (g.1 * ϖ.1) < 1
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Γ.V.valuation_le_one_iff _).2 g.2)) hϖ
  have hNotField : ¬ IsField Γ.V := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmV, Ideal.span_singleton_eq_bot]
    exact hVarpiPos
  have hDVR : IsDiscreteValuationRing Γ.V :=
    ((IsDiscreteValuationRing.TFAE Γ.V hNotField).out 2 1).1
      (inferInstance : ValuationRing Γ.V)
  have hirr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).2 hmV
  have hPowBound8 : ∀ y : Γ.V, y ≠ 0 →
      ∃ n : ℕ, Γ.V.valuation y.1 = Γ.V.valuation (algebraMap M.O M.K π) ^ n := by
    intro y hy
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hirr
    refine ⟨n, ?_⟩
    have hy' : y.1 = ((u : Γ.V) : M.K) * (algebraMap M.O M.K π) ^ n := by
      rw [hu]
      simp [ϖ]
    rw [hy', map_mul, map_pow, Γ.V.valuation_unit u, one_mul]
  refine ⟨hDVR, ⟨Γ.ρ z, ht, generic_component_properties.finite_pairs Γ hVAux4 hC hw het hloc z hz⟩, fun f => ?_,
    generic_component_properties.constant_mem_iff_in_base_range Γ hC, fun c' hc' hcPrimeMem2 => ?_⟩
  · by_cases hfNeZero2 : f = 0
    · exact ⟨0, by simp [hfNeZero2]⟩
    rcases Γ.V.mem_or_inv_mem f with h | h
    · obtain ⟨n, hn⟩ := hPowBound8 ⟨f, h⟩ fun h0 => hfNeZero2 (congrArg Subtype.val h0)
      refine ⟨algebraMap M.O M.F π ^ n, ?_⟩
      rw [map_pow, ← IsScalarTower.algebraMap_apply, map_pow]
      exact hn
    · obtain ⟨n, hn⟩ := hPowBound8 ⟨f⁻¹, h⟩ fun h0 => hfNeZero2 (inv_eq_zero.1 (congrArg Subtype.val h0))
      refine ⟨(algebraMap M.O M.F π ^ n)⁻¹, ?_⟩
      rw [map_inv₀, map_pow, ← IsScalarTower.algebraMap_apply, map_inv₀, map_pow, ← inv_inv f,
        map_inv₀ Γ.V.valuation f⁻¹]
      exact congrArg _ hn
  · obtain ⟨-, hw', hRegular6⟩ := M.atlas.chart2 c' hc'
    have hsep := M.atlas.separated Γ.V c' hc' c hc hcPrimeMem2 hVAux4
    have hLocalMax : ∀ f ∈ Γ.V, ∃ s ∈ c'.1, Γ.V.valuation s = 1 ∧ s * f ∈ c'.1 := by
      intro f hf
      obtain ⟨t, htLower, hvt, htf⟩ := hloc f hf
      obtain ⟨s1, hs1, hv1, hSep1⟩ := hsep _ htf
      obtain ⟨s2, hSqrtLe4, hVSpec3, hSep2_2⟩ := hsep _ htLower
      refine ⟨s1 * (s2 * t), c'.1.mul_mem hs1 hSep2_2, ?_, ?_⟩
      · rw [map_mul, map_mul, hv1, hVSpec3, hvt, one_mul, one_mul]
      · have e : s1 * (s2 * t) * f = s2 * (s1 * (t * f)) := by ring
        rw [e]
        exact c'.1.mul_mem hSqrtLe4 hSep1
    refine ⟨hLocalMax, fun y hy => ?_⟩
    exact generic_component_properties.transcendental_of_finiteDimensional Γ z y ht (generic_component_properties.finite_pairs Γ hcPrimeMem2 hC hw' hRegular6 hLocalMax y hy)

end ArithmeticCore.SmoothCurveData
