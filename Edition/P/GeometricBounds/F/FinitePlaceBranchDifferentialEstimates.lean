/- Reading edition
Combines valuation ring facts, branch differential integrality and nodal reduction to
bound the constant differential coefficient at finite places using the scaled plane
discriminant.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.P.PlaneDiscriminantScalingAndNonvanishing

noncomputable section

open NumberField MvPolynomial Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.SizeBounds3
open Genus2 IsDedekindDomain HeightOneSpectrum


theorem mem_valuation_subring_iff_place_le_one {K : Type} [Field K] [NumberField K] (v : FinitePlace K) (t : K) :
    t ∈ valuationSubringAtPrime K v.maximalIdeal ↔ v t ≤ 1 := by
  rw [valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
    ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding]
  rw [adicAbv_def]
  simp only [NNReal.coe_le_one]
  exact (WithZeroMulInt.toNNReal_le_one_iff (one_lt_absNorm_nnreal _)).symm

theorem is_unit_iff_place_eq_one {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (t : valuationSubringAtPrime K v.maximalIdeal) : IsUnit t ↔ v (t : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := (mem_valuation_subring_iff_place_le_one v _).1 u.1.2
    have h2 := (mem_valuation_subring_iff_place_le_one v _).1 u.2.2
    have h3 : v ((u.1 : K)) * v ((u.2 : K)) = 1 := by
      rw [← map_mul]
      have : ((u.1 : K)) * (u.2 : K) = 1 := by
        exact_mod_cast congrArg (fun s : valuationSubringAtPrime K v.maximalIdeal => (s : K)) u.val_inv
      rw [this, map_one]
    have h0 : 0 ≤ v ((u.1 : K)) := by positivity
    have hVNonneg : 0 ≤ v ((u.2 : K)) := by positivity
    nlinarith
  · intro h
    have ht : (t : K) ≠ 0 := by
      intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
    have hinv : (t : K)⁻¹ ∈ valuationSubringAtPrime K v.maximalIdeal := by
      rw [mem_valuation_subring_iff_place_le_one, map_inv₀, h, inv_one]
    refine ⟨⟨t, ⟨_, hinv⟩, ?_, ?_⟩, rfl⟩ <;> ext <;> simp [ht]

theorem mem_maximal_ideal_iff_place_lt_one {K : Type} [Field K] [NumberField K] (v : FinitePlace K)
    (t : valuationSubringAtPrime K v.maximalIdeal) :
    t ∈ IsLocalRing.maximalIdeal (valuationSubringAtPrime K v.maximalIdeal) ↔ v (t : K) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, is_unit_iff_place_eq_one]
  have := (mem_valuation_subring_iff_place_le_one v _).1 t.2
  constructor
  · intro h; exact lt_of_le_of_ne this h
  · intro h h'; exact (ne_of_lt h) h'

theorem valuationSubringAtPrime_isDVR {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    IsDiscreteValuationRing (valuationSubringAtPrime K v.maximalIdeal) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 K) v.maximalIdeal.ne_bot _

theorem finite_residue_field2 {K : Type} [Field K] [NumberField K] (v : FinitePlace K) :
    Finite (IsLocalRing.ResidueField (valuationSubringAtPrime K v.maximalIdeal)) :=
  Finite.of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal v.maximalIdeal.asIdeal
    (valuationSubringAtPrime K v.maximalIdeal)).toEquiv

theorem isNodal_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : CoordDual R) (h : IsNodal2 G) :
    IsNodal2 (map f G) := by
  intro L _ _ x y i hx hy h0 hg hh
  let _ : Algebra R L := ((algebraMap S L).comp f).toAlgebra
  have key : ∀ p : CoordDual R, aeval x (map f p) = aeval x p := by
    intro p
    rw [aeval_def, aeval_def, eval₂_map]
    rfl
  refine h L x y i hx hy ?_ ?_ ?_
  · rwa [← key]
  · funext j
    have := congrFun hg j
    simp only [evalGradient, Pi.zero_apply] at this ⊢
    rwa [pderiv_map, key] at this
  · intro j hj
    have := hh j hj
    simpa only [pderiv_map, key] using this

theorem supportedIn_mul {K : Type} [Field K] (S : Subring K) {f g : K⸨X⸩} (hf : SupportedIn (S : Set K) f)
    (hg : SupportedIn (S : Set K) g) : SupportedIn (S : Set K) (f * g) := by
  intro n
  rw [HahnSeries.coeff_mul]
  exact S.sum_mem fun idx _ => S.mul_mem (hf _) (hg _)

theorem supported_in_add {K : Type} [Field K] (S : Subring K) {f g : K⸨X⸩} (hf : SupportedIn (S : Set K) f)
    (hg : SupportedIn (S : Set K) g) : SupportedIn (S : Set K) (f + g) := by
  intro n
  rw [HahnSeries.coeff_add]
  exact S.add_mem (hf _) (hg _)

theorem supportedIn_C {K : Type} [Field K] (S : Subring K) {μ : K} (hμ : μ ∈ S) :
    SupportedIn (S : Set K) (HahnSeries.C μ : K⸨X⸩) := by
  intro n
  rw [HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs
  · exact hμ
  · exact S.zero_mem

theorem exists_supported_scalar_mul_adjoin {K : Type} [Field K] (S : Subring K)
    (hS : ∀ r : K, r ∉ S → r⁻¹ ∈ S) {y z : K⸨X⸩} (hy : SupportedIn (S : Set K) y)
    (hz : SupportedIn (S : Set K) z) (f : K⸨X⸩) (hf : f ∈ Algebra.adjoin K {y, z}) :
    ∃ μ ∈ S, μ ≠ 0 ∧ SupportedIn (S : Set K) (HahnSeries.C μ * f) := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    refine ⟨1, S.one_mem, one_ne_zero, ?_⟩
    rw [map_one, one_mul]
    rcases hg with rfl | rfl
    · exact hy
    · exact hz
  | algebraMap r =>
    rw [show algebraMap K K⸨X⸩ r = HahnSeries.C r from LaurentSeries.algebraMap_apply _ _]
    by_cases hr : r ∈ S
    · exact ⟨1, S.one_mem, one_ne_zero, by rw [map_one, one_mul]; exact supportedIn_C S hr⟩
    · have hr0 : r ≠ 0 := fun h => hr (h ▸ S.zero_mem)
      refine ⟨r⁻¹, hS r hr, inv_ne_zero hr0, ?_⟩
      rw [← map_mul, inv_mul_cancel₀ hr0]
      exact supportedIn_C S S.one_mem
  | add f g _ _ hf hg =>
    obtain ⟨μ, hμ, hμ0, hfμ⟩ := hf
    obtain ⟨ν, hν, hNuNe5, hgν⟩ := hg
    refine ⟨μ * ν, S.mul_mem hμ hν, mul_ne_zero hμ0 hNuNe5, ?_⟩
    have : HahnSeries.C (μ * ν) * (f + g) =
        HahnSeries.C ν * (HahnSeries.C μ * f) + HahnSeries.C μ * (HahnSeries.C ν * g) := by
      rw [map_mul]; ring
    rw [this]
    exact supported_in_add S (supportedIn_mul S (supportedIn_C S hν) hfμ) (supportedIn_mul S (supportedIn_C S hμ) hgν)
  | mul f g _ _ hf hg =>
    obtain ⟨μ, hμ, hμ0, hfμ⟩ := hf
    obtain ⟨ν, hν, hNuNe5, hgν⟩ := hg
    refine ⟨μ * ν, S.mul_mem hμ hν, mul_ne_zero hμ0 hNuNe5, ?_⟩
    have : HahnSeries.C (μ * ν) * (f * g) = (HahnSeries.C μ * f) * (HahnSeries.C ν * g) := by
      rw [map_mul]; ring
    rw [this]
    exact supportedIn_mul S hfμ hgν

theorem laurent_branch_scale_form {K : Type} [Field K] {G : CoordDual K} {x : Fin 3 → K} {X : Fin 3 → K⸨X⸩} {ρ : K⸨X⸩}
    (h : IsLaurentParametrization2 G x X ρ) {b : K} (hb : b ≠ 0) :
    IsLaurentParametrization2 (C b * G) x X (HahnSeries.C b⁻¹ * ρ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hc : ∀ n, (HahnSeries.C b⁻¹ * ρ).coeff n = b⁻¹ * ρ.coeff n := by
    intro n; rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨?_, h2, ?_, ?_, ?_⟩
  · rw [map_mul, h1, mul_zero]
  · intro n hn; rw [hc, h3 n hn, mul_zero]
  · rw [hc]; exact (isUnit_iff_ne_zero.2 (inv_ne_zero hb)).mul h4
  · rw [h5]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, evalGradient, pderiv_C_mul, map_mul, aeval_C]
    rw [show algebraMap K K⸨X⸩ b = HahnSeries.C b from LaurentSeries.algebraMap_apply _ _]
    rw [mul_comm (HahnSeries.C b⁻¹) ρ, mul_assoc ρ, ← mul_assoc (HahnSeries.C b⁻¹), ← map_mul,
      inv_mul_cancel₀ hb, map_one, one_mul]

theorem value_commutes_with_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ)
    (G : CoordDual R) : φ (coeffInvariant Δ G) = coeffInvariant Δ (map φ G) := by
  simp only [coeffInvariant, coeff_map]
  exact MvPolynomial.comp_aeval_apply _ φ.toIntAlgHom Δ

theorem isSmoothForm_map_scale {K L' : Type} [Field K] [Field L'] (φ : K →+* L') {G : CoordDual K}
    (hs : DefinesSmoothPlaneCurve G) {a : K} (ha : a ≠ 0) : DefinesSmoothPlaneCurve (map φ (C a * G)) := by
  intro L _ ρ x h1 h2
  have hρ : ρ (φ a) ≠ 0 := by simp [ha]
  apply hs L (ρ.comp φ) x
  · rw [eval₂_map, eval₂_mul, eval₂_C] at h1
    exact (mul_eq_zero.1 h1).resolve_left hρ
  · intro i
    have := h2 i
    rw [pderiv_map, eval₂_map, pderiv_C_mul, eval₂_mul, eval₂_C] at this
    exact (mul_eq_zero.1 this).resolve_left hρ

theorem supportedIn_mono2 {K : Type} [Field K] {S T : Set K} {f : K⸨X⸩} (hf : SupportedIn S f) (h : S ⊆ T) : SupportedIn T f :=
  fun n => h (hf n)

theorem finite_place_scaled_coeff_bounds {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ) (hΔ : IsPlaneDiscriminant δ Δ)
    (hFinitePlaces : ArithmeticModel.FinitePlaceFacts) (fs : BranchDifferentialIntegrality) (hNodalReduction : NodalReductionOfDiscriminant)
    {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (w : FinitePlace F) (v : FinitePlace E) (hWitness : v ∈ ArithmeticModel.four_point_height_bound E {w})
    (G : CoordDual F) (hG : G.IsHomogeneous δ) (hs : DefinesSmoothPlaneCurve G) (a : F) (ha : ∀ m, w (a * G.coeff m) ≤ 1)
    (x : Fin 3 → E) (hx : x ≠ 0) (X' : Fin 3 → E⸨X⸩) (ρ' c y z : E⸨X⸩)
    (hb : IsLaurentParametrization2 (map (algebraMap F E) G) x X' ρ') (hc : c ≠ 0)
    (hAdjoinMem11 : ∀ j, c * X' j ∈ Algebra.adjoin E {y, z}) (hy : SupportedIn {t | v t ≤ 1} y)
    (hz : SupportedIn {t | v t ≤ 1} z) :
    ((⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a)) ^ 2 *
        v (algebraMap F E (coeffInvariant Δ (C a * G))) ≤ 1 ∧
      ((∀ s t : F, w s < 1 → w t < 1 → coeffInvariant Δ (C a * G) ≠ s * t) →
        (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a) ≤ 1) := by
  classical
  by_cases ha0 : a = 0
  · subst ha0
    simp
  have := valuationSubringAtPrime_isDVR v
  have := valuationSubringAtPrime_isDVR w
  have := finite_residue_field2 w
  set valSubringF := valuationSubringAtPrime F w.maximalIdeal
  set valSubringE := valuationSubringAtPrime E v.maximalIdeal
  have hle : ∀ t : F, v (algebraMap F E t) ≤ 1 ↔ w t ≤ 1 := fun t => ((hFinitePlaces.2.2.1 F E).2.2 w v hWitness t).1
  have heq1 : ∀ t : F, v (algebraMap F E t) = 1 ↔ w t = 1 := fun t => ((hFinitePlaces.2.2.1 F E).2.2 w v hWitness t).2
  let ι : valSubringF →+* valSubringE := ((algebraMap F E).comp valSubringF.subtype).codRestrict valSubringE
    (fun t => (mem_valuation_subring_iff_place_le_one v _).2 ((hle t).2 ((mem_valuation_subring_iff_place_le_one w _).1 t.2)))
  have hι : ∀ t : valSubringF, ((ι t : valSubringE) : E) = algebraMap F E t := fun t => rfl
  have : IsLocalHom ι := ⟨fun t ht => by
    rw [is_unit_iff_place_eq_one v, hι] at ht
    rw [is_unit_iff_place_eq_one w]
    exact (heq1 _).1 ht⟩
  have hCoeffMem : ∀ m, (C a * G).coeff m ∈ valSubringF := fun m => by
    rw [coeff_C_mul, mem_valuation_subring_iff_place_le_one]; exact ha m
  let liftedPoly : CoordDual valSubringF := ∑ m ∈ (C a * G).support, monomial m (⟨(C a * G).coeff m, hCoeffMem m⟩ : valSubringF)
  have hCoeffEq29 : ∀ m, ((liftedPoly.coeff m : valSubringF) : F) = (C a * G).coeff m := fun m => by
    simp only [liftedPoly, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff] at h
      simp [h]
  have hMapLift : map (algebraMap valSubringF F) liftedPoly = C a * G := by
    ext m; rw [coeff_map]; exact hCoeffEq29 m
  have hHomog : (C a * G).IsHomogeneous δ := by simpa using (isHomogeneous_C (Fin 3) a).mul hG
  have hHomog8 : liftedPoly.IsHomogeneous δ := by
    intro m hm
    exact hHomog (fun h0 => hm (Subtype.ext (by rw [hCoeffEq29, h0]; rfl)))
  have hMapEq40 : map (algebraMap valSubringE E) (map ι liftedPoly) = map (algebraMap F E) (C a * G) := by
    rw [map_map, ← hMapLift, map_map]; rfl
  have hValueMapEq : algebraMap valSubringE E (coeffInvariant Δ (map ι liftedPoly)) = algebraMap F E (coeffInvariant Δ (C a * G)) := by
    rw [value_commutes_with_map, hMapEq40, ← value_commutes_with_map]
  have hMapProp : DefinesSmoothPlaneCurve (map (algebraMap F E) (C a * G)) := isSmoothForm_map_scale _ hs ha0
  have hMapHomog : (map (algebraMap F E) (C a * G)).IsHomogeneous δ := hHomog.map _
  have hValueNe : coeffInvariant Δ (map ι liftedPoly) ≠ 0 := by
    intro h0
    have h1 := hValueMapEq
    rw [h0, map_zero, value_commutes_with_map] at h1
    exact PlaneDiscriminantProperties.discriminant_ne_zero_of_smooth (by omega) hΔ _ hMapHomog hMapProp h1.symm
  have hAlgANe : algebraMap F E a ≠ 0 := (map_ne_zero _).2 ha0
  have hMapLiftProp : IsLaurentParametrization2 (map (algebraMap valSubringE E) (map ι liftedPoly)) x X'
      (HahnSeries.C (algebraMap F E a)⁻¹ * ρ') := by
    rw [hMapEq40, map_mul, map_C]; exact laurent_branch_scale_form hb hAlgANe
  have hInvMem : ∀ r : E, r ∉ valSubringE.toSubring → r⁻¹ ∈ valSubringE.toSubring :=
    fun r hr => (valSubringE.mem_or_inv_mem r).resolve_left hr
  have hsub : {t : E | v t ≤ 1} ⊆ (valSubringE.toSubring : Set E) := fun t ht => (mem_valuation_subring_iff_place_le_one v t).2 ht
  choose μ hμ hμ0 hMuSpec11 using fun j => exists_supported_scalar_mul_adjoin valSubringE.toSubring hInvMem (supportedIn_mono2 hy hsub)
    (supportedIn_mono2 hz hsub) _ (hAdjoinMem11 j)
  have hrange : (valSubringE.toSubring : Set E) ⊆ ((algebraMap valSubringE E).range : Set E) := fun t ht => ⟨⟨t, ht⟩, rfl⟩
  have hW : ∀ j, SupportedIn ((algebraMap valSubringE E).range : Set E) (HahnSeries.C (∏ k, μ k) * c * X' j) := by
    intro j
    refine supportedIn_mono2 ?_ hrange
    have : HahnSeries.C (∏ k, μ k) * c * X' j =
        HahnSeries.C (∏ k ∈ Finset.univ.erase j, μ k) * (HahnSeries.C (μ j) * (c * X' j)) := by
      rw [← Finset.prod_erase_mul Finset.univ μ (Finset.mem_univ j), map_mul]; ring
    rw [this]
    exact supportedIn_mul _ (supportedIn_C _ (valSubringE.toSubring.prod_mem fun k _ => hμ k)) (hMuSpec11 j)
  have hProdMulNe : HahnSeries.C (∏ k, μ k) * c ≠ 0 :=
    mul_ne_zero (by simp [Finset.prod_ne_zero_iff, hμ0]) hc
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun j => v (x j))
  have key := fs δ Δ hδ hΔ valSubringE E (map ι liftedPoly) x X' (HahnSeries.C (algebraMap F E a)⁻¹ * ρ')
    (HahnSeries.C (∏ k, μ k) * c) i (hHomog8.map ι) hValueNe hx hMapLiftProp hProdMulNe hW
  have hR : ∀ t, t ∈ (algebraMap valSubringE E).range → v t ≤ 1 := by
    rintro t ⟨s, rfl⟩; exact (mem_valuation_subring_iff_place_le_one v _).1 s.2
  have hCoeffZero : (HahnSeries.C (algebraMap F E a)⁻¹ * ρ').coeff 0 = (algebraMap F E a)⁻¹ * ρ'.coeff 0 := by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have hValEq : v (x i ^ (δ - 3) * (HahnSeries.C (algebraMap F E a)⁻¹ * ρ').coeff 0) =
      (⨆ i, v (x i)) ^ (δ - 3) * v (ρ'.coeff 0) / v (algebraMap F E a) := by
    rw [hCoeffZero, map_mul, map_pow, map_mul, map_inv₀, ← hi]; ring
  refine ⟨?_, fun hRight => ?_⟩
  · have h1 := hR _ key.1
    rwa [hValueMapEq, map_mul, map_pow, hValEq] at h1
  · have hNotSq : coeffInvariant Δ liftedPoly ∉ IsLocalRing.maximalIdeal valSubringF ^ 2 := by
      intro hm
      obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible valSubringF
      have hPiMem : ϖ ∈ IsLocalRing.maximalIdeal valSubringF := hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
      rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at hm
      obtain ⟨u, hu⟩ := hm
      have hMemMax : ϖ * u ∈ IsLocalRing.maximalIdeal valSubringF := Ideal.mul_mem_right _ _ hPiMem
      apply hRight (ϖ : F) ((ϖ * u : valSubringF) : F) ((mem_maximal_ideal_iff_place_lt_one w _).1 hPiMem)
        ((mem_maximal_ideal_iff_place_lt_one w _).1 hMemMax)
      have h2 : algebraMap valSubringF F (coeffInvariant Δ liftedPoly) = coeffInvariant Δ (C a * G) := by rw [value_commutes_with_map, hMapLift]
      rw [← h2, ← hu]
      show (algebraMap valSubringF F) (u * ϖ ^ 2) = algebraMap valSubringF F ϖ * algebraMap valSubringF F (ϖ * u)
      rw [map_mul, map_mul, map_pow]
      ring
    have hMainApp := hNodalReduction δ Δ hδ hΔ valSubringF liftedPoly hHomog8 hNotSq
    have hNodal : IsNodal2 (map (IsLocalRing.residue valSubringE) (map ι liftedPoly)) := by
      rw [map_map, ← IsLocalRing.ResidueField.map_comp_residue, ← map_map]
      exact isNodal_map _ _ hMainApp
    have h1 := hR _ (key.2 hNodal)
    rwa [hValEq] at h1

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.SizeBounds3
