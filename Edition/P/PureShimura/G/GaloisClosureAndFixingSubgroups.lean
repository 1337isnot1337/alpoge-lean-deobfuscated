/- Reading edition
Develops field-theoretic tools for complex automorphisms, including extending embeddings
of countable fields to algebraically closed fields, fixing-subgroup indices equal to
degrees, normal closure restriction, and fixed fields of cyclic subgroups.
-/

import Mathlib
import P.PureShimura.L.LAdicRepresentationStatementLibrary
import P.Siegel.R.RamificationHeightStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound
open NumberField Module
open E (ComplexSubfield BoundedFrobeniusPrime)
open Cardinal

theorem exists_alg_closed_iso_extending2 {R K L : Type} [Field R] [Countable R] [Field K] [Field L] [Algebra R K]
    [IsAlgClosed K] [IsAlgClosed L] (hK : ℵ₀ < #K) (hKL : #K = #L) (f : R →+* L) :
    ∃ σ : K ≃+* L, ∀ x, σ (algebraMap R K x) = f x := by
  let _ : Algebra R L := f.toAlgebra
  have : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).2 (algebraMap R K).injective
  have : FaithfulSMul R L := (faithfulSMul_iff_algebraMap_injective R L).2 (algebraMap R L).injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R K
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis R L
  have h1 : #K = #s := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ hs
    Cardinal.mk_le_aleph0 hK
  have h2 : #L = #t := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ ht
    Cardinal.mk_le_aleph0 (hKL ▸ hK)
  obtain ⟨e⟩ := Cardinal.eq.1 (h1.symm.trans (hKL.trans h2))
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let g : Algebra.adjoin R (Set.range ((↑) : s → K)) ≃ₐ[R] Algebra.adjoin R (Set.range ((↑) : t → L)) :=
    hs.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv R e).trans ht.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv K L g.toRingEquiv, fun x => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap K L g.toRingEquiv (algebraMap R _ x)
  rw [← IsScalarTower.algebraMap_apply] at h
  rw [h]
  show algebraMap _ L (g (algebraMap R _ x)) = f x
  rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  rfl

theorem number_field_countable2 (k : ComplexSubfield) [NumberField k] : Countable k :=
  (Module.finBasis ℚ k).equivFun.injective.countable

theorem fixing_subgroup_index_eq_finrank (k : ComplexSubfield) [NumberField k] : (hgLe2 k).index = finrank ℚ k := by
  have := number_field_countable2 k
  let F : IsIntegralAutomorph → (k →ₐ[ℚ] ℂ) := fun σ => ((σ : ℂ →+* ℂ).toRatAlgHom).comp (IsScalarTower.toAlgHom ℚ k ℂ)
  have hF : ∀ a b : IsIntegralAutomorph, F a = F b ↔ a⁻¹ * b ∈ hgLe2 k := by
    intro a b
    show F a = F b ↔ a⁻¹ * b ∈ fixingSubgroup IsIntegralAutomorph (k : Set ℂ)
    rw [mem_fixingSubgroup_iff]
    constructor
    · intro h y hy
      have h' : a y = b y := AlgHom.congr_fun h ⟨y, hy⟩
      show a.symm (b y) = y
      rw [← h', a.symm_apply_apply]
    · intro h
      ext y
      have h' : a.symm (b y) = y := h y y.2
      show a y = b y
      exact (congrArg a h').symm.trans (a.apply_symm_apply _)
  have hsurj : Function.Surjective F := by
    intro φ
    obtain ⟨σ, hσ⟩ := exists_alg_closed_iso_extending2 (R := k) (K := ℂ) (L := ℂ)
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum) rfl φ.toRingHom
    exact ⟨σ, AlgHom.ext fun y => hσ y⟩
  let e : IsIntegralAutomorph ⧸ hgLe2 k ≃ (k →ₐ[ℚ] ℂ) :=
    Equiv.ofBijective (Quotient.lift F fun a b h => (hF a b).2 (QuotientGroup.leftRel_apply.1 h))
      ⟨fun x y => Quotient.inductionOn₂ x y fun a b h => QuotientGroup.eq.2 ((hF a b).1 h),
       fun φ => let ⟨σ, h⟩ := hsurj φ; ⟨QuotientGroup.mk σ, h⟩⟩
  rw [Subgroup.index, Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

def toRatAlgEquivHom : IsIntegralAutomorph →* (ℂ ≃ₐ[ℚ] ℂ) where
  toFun σ := RingEquiv.toRatAlgEquiv σ
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

abbrev galoisClosure (k : ComplexSubfield) : ComplexSubfield := IntermediateField.normalClosure ℚ k ℂ

instance normalGaloisClosure (k : ComplexSubfield) [FiniteDimensional ℚ k] : Normal ℚ (galoisClosure k) :=
  (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := ℚ) (K := k) (L := ℂ)
    fun _ => IsAlgClosed.splits _).normal

def restrictToClosure (k : ComplexSubfield) [FiniteDimensional ℚ k] : IsIntegralAutomorph →* (galoisClosure k ≃ₐ[ℚ] galoisClosure k) :=
  (AlgEquiv.restrictNormalHom (galoisClosure k)).comp toRatAlgEquivHom

theorem restrict_to_closure_apply (k : ComplexSubfield) [FiniteDimensional ℚ k] (σ : IsIntegralAutomorph) (x : galoisClosure k) :
    ((restrictToClosure k σ x : galoisClosure k) : ℂ) = σ x :=
  AlgEquiv.restrictNormalHom_apply (galoisClosure k) (toRatAlgEquivHom σ) x

theorem exists_pow_absorbs_constant (c₁ e : ℕ) : ∃ C : ℕ, 5 ≤ C ∧ ∀ A : ℝ, 2 ≤ A → ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ e ≤ A ^ C := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * c₁ + e + 3 := ⟨_, rfl⟩
  have h2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  have hSqLe := Nat.mul_le_mul h2 h2
  have hC : (2 * t + 1) * c₁ + e ≤ 4 ^ t := by rw [h4]; nlinarith
  have hPowGe : 64 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ t by omega))
  have h5 : 5 + 4 ^ t ≤ 2 ^ (2 * t + 1) := by
    have : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
    omega
  refine ⟨4 ^ t, by omega, fun A hA => ?_⟩
  have hA1 : (1 : ℝ) ≤ A := by linarith
  calc ((5 + 4 ^ t : ℕ) : ℝ) ^ c₁ * A ^ e ≤ ((2 : ℝ) ^ (2 * t + 1)) ^ c₁ * A ^ e := by
        gcongr; exact_mod_cast h5
    _ ≤ (A ^ (2 * t + 1)) ^ c₁ * A ^ e := by gcongr
    _ = A ^ ((2 * t + 1) * c₁ + e) := by rw [← pow_mul, ← pow_add]
    _ ≤ A ^ (4 ^ t) := pow_le_pow_right₀ hA1 hC

theorem exists_fixed_subfield2 (k : ComplexSubfield) [FiniteDimensional ℚ k] (N : Subgroup IsIntegralAutomorph) :
    ∃ L : ComplexSubfield, ∀ x, x ∈ L ↔ x ∈ galoisClosure k ∧ ∀ σ ∈ N, σ x = x := by
  refine ⟨(IntermediateField.fixedField (N.map (restrictToClosure k))).map (galoisClosure k).val, fun x => ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 h
    rw [IntermediateField.mem_fixedField_iff] at hy
    exact ⟨y.2, fun σ hσ => (restrict_to_closure_apply k σ y).symm.trans (congrArg Subtype.val (hy _ ⟨σ, hσ, rfl⟩))⟩
  · rintro ⟨hx, hfix⟩
    refine (IntermediateField.mem_map _).2 ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    rintro f ⟨σ, hσ, rfl⟩
    exact Subtype.ext ((restrict_to_closure_apply k σ _).trans (hfix σ hσ))

theorem mem_of_fixes_fixed_field2 (k : ComplexSubfield) [FiniteDimensional ℚ k] (N : Subgroup IsIntegralAutomorph) (hFixLe : hgLe2 k ≤ N) (ρ : IsIntegralAutomorph)
    (hρ : ∀ x ∈ galoisClosure k, (∀ σ ∈ N, σ x = x) → ρ x = x) : ρ ∈ N := by
  have h1 : restrictToClosure k ρ ∈ IntermediateField.fixingSubgroup
      (IntermediateField.fixedField (N.map (restrictToClosure k))) := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    apply Subtype.ext
    rw [restrict_to_closure_apply]
    exact hρ x x.2 fun σ hσ => (restrict_to_closure_apply k σ x).symm.trans (congrArg Subtype.val (hx _ ⟨σ, hσ, rfl⟩))
  rw [IntermediateField.fixingSubgroup_fixedField] at h1
  obtain ⟨n, hn, hnEq⟩ := Subgroup.mem_map.1 h1
  have h2 : n⁻¹ * ρ ∈ N := hFixLe ((mem_fixingSubgroup_iff IsIntegralAutomorph).2 fun y hy => by
    have hyMem : y ∈ galoisClosure k := IntermediateField.le_normalClosure k hy
    have e1 := restrict_to_closure_apply k n ⟨y, hyMem⟩
    have e2 := restrict_to_closure_apply k ρ ⟨y, hyMem⟩
    rw [hnEq] at e1
    show n.symm (ρ y) = y
    rw [← e2, e1, n.symm_apply_apply])
  simpa using N.mul_mem hn h2

theorem is_galois_fixed_field {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (H : Subgroup (E ≃ₐ[F] E)) : IsGalois (IntermediateField.fixedField H) E := by
  apply IsGalois.of_card_aut_eq_finrank
  rw [← Nat.card_congr (IntermediateField.fixingSubgroupEquiv (IntermediateField.fixedField H)).toEquiv,
    IntermediateField.fixingSubgroup_fixedField, IntermediateField.finrank_fixedField_eq_card]

def zpowersFixedEquiv {F E : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) :
    E ≃ₐ[IntermediateField.fixedField (Subgroup.zpowers g)] E :=
  AlgEquiv.ofRingEquiv (f := g.toRingEquiv) fun x => by
    have := x.2
    rw [IntermediateField.mem_fixedField_iff] at this
    exact this g (Subgroup.mem_zpowers g)

theorem zpowers_fixed_equiv_apply {F E : Type} [Field F] [Field E] [Algebra F E] (g : E ≃ₐ[F] E) (x : E) :
    zpowersFixedEquiv g x = g x := rfl

theorem translate_zero_propagation_of_inputs (hFrobPrime : BoundedFrobeniusPrime) (hCoordDen : PadicFrobeniusLift.CoordinateDenominatorBound) (hD : _root_.Siegel2.uniformHeightOrSubspace.FieldEnlargementBound) (hR : _root_.Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound) : EffectiveBoundStatement := by
  classical
  obtain ⟨c₁, hc₁⟩ := hFrobPrime
  obtain ⟨c₂, hc₂⟩ := hD
  obtain ⟨C, hCPos, hCA⟩ := exists_pow_absorbs_constant c₁ ((c₂ + 2) * c₁)
  refine ⟨C, fun N τ r 𝓑 hO hτ hr hU => ?_⟩
  obtain ⟨k, hkf, hFixLe⟩ := hO
  have hNumField : NumberField k := ⟨⟩
  obtain ⟨L, hFixed⟩ := exists_fixed_subfield2 k N
  have hLocalData : ∀ σ ∈ N, ∀ y ∈ L, σ y = y := fun σ hσ y hy => ((hFixed y).1 hy).2 σ hσ
  have hLLe : L ≤ galoisClosure k := fun y hy => ((hFixed y).1 hy).1
  have hFinite : FiniteDimensional ℚ L :=
    Module.Finite.of_injective (IntermediateField.inclusion hLLe).toLinearMap
      fun a b h => (IntermediateField.inclusion hLLe).toRingHom.injective h
  have hNumFieldL : NumberField L := ⟨⟩
  have hNLe : N ≤ hgLe2 L := fun σ hσ => (mem_fixingSubgroup_iff IsIntegralAutomorph).2 fun y hy => hLocalData σ hσ y hy
  have hIndexNe : N.index ≠ 0 := by
    intro h
    have := Subgroup.index_dvd_of_le hFixLe
    rw [fixing_subgroup_index_eq_finrank k, h] at this
    exact (Module.finrank_pos (R := ℚ) (M := k)).ne' (Nat.eq_zero_of_zero_dvd this)
  have hidx : finrank ℚ L ≤ N.index := by
    have := Subgroup.index_dvd_of_le hNLe
    rw [fixing_subgroup_index_eq_finrank L] at this
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero hIndexNe) this
  have hClosed : ∀ (σ : IsIntegralAutomorph) (x : ℂ), x ∈ galoisClosure k → σ x ∈ galoisClosure k := fun σ x hx =>
    (restrict_to_closure_apply k σ ⟨x, hx⟩) ▸ (restrictToClosure k σ ⟨x, hx⟩).2
  have hInvMem : ∀ x ∈ L, τ⁻¹ x ∈ L := by
    intro x hx
    obtain ⟨hAdjoin7, hfix⟩ := (hFixed x).1 hx
    refine (hFixed _).2 ⟨hClosed _ _ hAdjoin7, fun σ hσ => ?_⟩
    have h1 : τ (σ (τ⁻¹ x)) = x := hfix _ (hτ σ hσ)
    calc σ (τ⁻¹ x) = τ⁻¹ (τ (σ (τ⁻¹ x))) := (τ.symm_apply_apply _).symm
      _ = τ⁻¹ x := by rw [h1]
  let invHom : L →+* L :=
    { toFun := fun x => ⟨τ⁻¹ x, hInvMem x x.2⟩
      map_one' := Subtype.ext (map_one (τ⁻¹ : IsIntegralAutomorph))
      map_mul' := fun x y => Subtype.ext (map_mul (τ⁻¹ : IsIntegralAutomorph) (x : ℂ) (y : ℂ))
      map_zero' := Subtype.ext (map_zero (τ⁻¹ : IsIntegralAutomorph))
      map_add' := fun x y => Subtype.ext (map_add (τ⁻¹ : IsIntegralAutomorph) (x : ℂ) (y : ℂ)) }
  let φ : L →ₐ[ℚ] L := invHom.toRatAlgHom
  let u : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φ (AlgHom.bijective φ)
  let σ₀ : L ≃ₐ[ℚ] L := u.symm
  have hRestrict : ∀ y : L, ((σ₀ y : L) : ℂ) = τ y := by
    intro y
    have e1 : τ⁻¹ ((σ₀ y : L) : ℂ) = y := congrArg Subtype.val (u.apply_symm_apply y)
    calc ((σ₀ y : L) : ℂ) = τ (τ⁻¹ ((σ₀ y : L) : ℂ)) := (τ.apply_symm_apply _).symm
      _ = τ y := by rw [e1]
  let fixedField2 := IntermediateField.fixedField (Subgroup.zpowers σ₀)
  have hNumFieldF : NumberField fixedField2 := ⟨⟩
  have hGalois : IsGalois fixedField2 L := is_galois_fixed_field _
  let σ : L ≃ₐ[fixedField2] L := zpowersFixedEquiv σ₀
  set A : ℝ := (N.index : ℝ) + Real.log r + 𝓑.card + 2 with hA
  set X : ℝ := A ^ C with hX
  obtain ⟨smallSet, hSetEq⟩ : ∃ s : Finset ℕ, s = 𝓑.filter (fun b : ℕ => 0 < b ∧ (b : ℝ) ≤ X) := ⟨_, rfl⟩
  have hSetMem : ∀ b, b ∈ smallSet ↔ b ∈ 𝓑 ∧ 0 < b ∧ (b : ℝ) ≤ X := fun b => by rw [hSetEq, Finset.mem_filter]
  obtain ⟨r', hr'⟩ : ∃ m : ℕ, m = r * (discr L).natAbs * ∏ b ∈ smallSet, b := ⟨_, rfl⟩
  have hDiscPos : 0 < (discr L).natAbs := Int.natAbs_pos.2 (discr_ne_zero L)
  have hP : 0 < ∏ b ∈ smallSet, b := Finset.prod_pos fun b hb => ((hSetMem b).1 hb).2.1
  have hrPos : (0 : ℕ) < r' := hr' ▸ Nat.mul_pos (Nat.mul_pos hr hDiscPos) hP
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, hFrob, hSpec⟩ := hc₁ fixedField2 L σ r' hrPos
  have hDiscDvd : (discr L).natAbs ∣ r' := ⟨r * ∏ b ∈ smallSet, b, by rw [hr']; ring⟩
  have hpd : ¬ (p : ℤ) ∣ discr L := fun h => hpr ((Int.natCast_dvd.1 h).trans hDiscDvd)
  obtain ⟨v, hvSpec, hv, -, -⟩ := hCoordDen fixedField2 L (algebraMap L ℂ) σ p Q hp hpd hQ hnorm hFrob
  have hρ : τ⁻¹ * v.σ ∈ N := mem_of_fixes_fixed_field2 k N hFixLe _ fun x hAdjoin7 hfix => by
    have hxL : x ∈ L := (hFixed x).2 ⟨hAdjoin7, hfix⟩
    have e' : v.σ x = τ x := (hv ⟨x, hxL⟩).trans (hRestrict ⟨x, hxL⟩)
    change τ.symm (v.σ x) = x
    rw [e', τ.symm_apply_apply]
  have hPrimeSub : ∀ ℓ ∈ (discr L).natAbs.primeFactors, ℓ ∈ r.primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors] at hℓ ⊢
    obtain ⟨hPrime, hDvd, -⟩ := hℓ
    refine ⟨hPrime, ?_, hr.ne'⟩
    by_contra hnd
    obtain ⟨O, σ', h0, hI, a, ha, hSpec2⟩ := hR L ℓ hPrime (Int.natCast_dvd.2 hDvd)
    exact hSpec2 (hLocalData σ' (hU ℓ O σ' hPrime hnd h0 hI) a ha)
  have hS : ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ ≤ Real.log r := by
    have hPrimeFactorsNeZero : ∀ ℓ ∈ r.primeFactors, ℓ ≠ 0 := fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).ne_zero
    calc _ ≤ ∑ ℓ ∈ r.primeFactors, Real.log ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg hPrimeSub fun ℓ _ _ => Real.log_natCast_nonneg ℓ
      _ = Real.log ((∏ ℓ ∈ r.primeFactors, ℓ : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro ℓ hℓ
          exact Nat.cast_ne_zero.2 (hPrimeFactorsNeZero ℓ hℓ)
      _ ≤ Real.log r := Real.log_le_log
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 hPrimeFactorsNeZero)))
          (Nat.cast_le.2 (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)))
  have hS0 : 0 ≤ ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ :=
    Finset.sum_nonneg fun ℓ _ => Real.log_natCast_nonneg ℓ
  have hLogRNonneg : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have hIndexNonneg : (0 : ℝ) ≤ N.index := Nat.cast_nonneg _
  have hcard0 : (0 : ℝ) ≤ 𝓑.card := Nat.cast_nonneg _
  have hA2 : 2 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have hLogRLeA : Real.log r ≤ A := by linarith
  have hcard : (𝓑.card : ℝ) ≤ A := by linarith
  have hnA : (finrank ℚ L : ℝ) ≤ A := by
    have : (finrank ℚ L : ℝ) ≤ N.index := by exact_mod_cast hidx
    linarith
  have hLogANonneg : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hLogALeA : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogDiscrLePow : Real.log |(discr L : ℝ)| ≤ A ^ (c₂ + 1) := by
    refine (hc₂ L).trans ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnA _) (hS.trans hLogRLeA) hS0 (by positivity)
  have hLogDiscrNonneg : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    exact_mod_cast this
  have hLogRPrimeEq : Real.log r' = Real.log r + Real.log |(discr L : ℝ)| + ∑ b ∈ smallSet, Real.log b := by
    have e1 : ((r' : ℕ) : ℝ) = (r : ℝ) * |(discr L : ℝ)| * ∏ b ∈ smallSet, (b : ℝ) := by
      rw [hr']; push_cast [Nat.cast_natAbs, Int.cast_abs]; ring
    have n1 : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    have hAbsDiscrNeZero : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 (discr_ne_zero L))
    have hCastFactorsNeZero : ∀ b ∈ smallSet, (b : ℝ) ≠ 0 := fun b hb => Nat.cast_ne_zero.2 ((hSetMem b).1 hb).2.1.ne'
    rw [e1, Real.log_mul (mul_ne_zero n1 hAbsDiscrNeZero) (Finset.prod_ne_zero_iff.2 hCastFactorsNeZero), Real.log_mul n1 hAbsDiscrNeZero,
      Real.log_prod hCastFactorsNeZero]
  have hSumLogLe : ∑ b ∈ smallSet, Real.log b ≤ 𝓑.card * (C * Real.log A) := by
    calc ∑ b ∈ smallSet, Real.log b ≤ ∑ b ∈ smallSet, Real.log X := Finset.sum_le_sum fun b hb =>
          Real.log_le_log (Nat.cast_pos.2 ((hSetMem b).1 hb).2.1) ((hSetMem b).1 hb).2.2
      _ = smallSet.card * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 𝓑.card * (C * Real.log A) := by
          rw [hX, Real.log_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSetEq ▸ Finset.card_filter_le _ _)
            (mul_nonneg (Nat.cast_nonneg _) hLogANonneg)
  have hALePow : A ≤ A ^ (c₂ + 2) := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hPowSuccLe : A ^ (c₂ + 1) ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSqLePow : A ^ 2 ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSig : (𝓑.card : ℝ) * (C * Real.log A) ≤ C * A ^ (c₂ + 2) := by
    calc (𝓑.card : ℝ) * (C * Real.log A) ≤ A * (C * A) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left hLogALeA (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) hLogANonneg) (by linarith)
      _ = C * A ^ 2 := by ring
      _ ≤ C * A ^ (c₂ + 2) := mul_le_mul_of_nonneg_left hSqLePow (Nat.cast_nonneg _)
  have hRankLogSumLe : (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 ≤
      ((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2) := by
    rw [hLogRPrimeEq]
    push_cast
    nlinarith
  have hRankLogSumNonneg : 0 ≤ (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 := by
    have := Real.log_natCast_nonneg r'
    positivity
  have hpX : (p : ℝ) ≤ X := by
    calc (p : ℝ) ≤ ((finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2) ^ c₁ := hSpec
      _ ≤ (((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2)) ^ c₁ := pow_le_pow_left₀ hRankLogSumNonneg hRankLogSumLe _
      _ = ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ ((c₂ + 2) * c₁) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ C := hCA A hA2
  refine ⟨p, v, hvSpec, fun h => hpr (h.trans ⟨(discr L).natAbs * ∏ b ∈ smallSet, b, by rw [hr']; ring⟩),
    fun hb => hpr ((Finset.dvd_prod_of_mem (fun b : ℕ => b) ((hSetMem p).2 ⟨hb, hp.pos, hpX⟩)).trans
      ⟨r * (discr L).natAbs, by rw [hr']; ring⟩), hρ, hpX⟩

end PureShimura2.EffectiveLieBound
