/- Reading edition
Shows every number subfield of ℂ lies in a finite Galois extension, that inertia-type
automorphisms of ℂ preserve algebraic integrality, and compares ideal norms under
extension via field degrees.
-/

import P.MixedShimura.I.InertiaGroupValuationLemmas

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.IsUniformizerLike
open NumberField IsDedekindDomain WithZero Siegel2.ValuationGaloisDescent

lemma exists_galois_closure_containing (k : ComplexSubfield) [NumberField k] : ∃ L : ComplexSubfield, FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ k ≤ L := by
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element ℚ k
  have i : IsIntegral ℚ (θ : ℂ) := (isAlgebraic_of_mem_base k θ.2).isIntegral
  have := IntermediateField.adjoin_rootSet_isSplittingField (p := minpoly ℚ (θ : ℂ)) (L := ℂ) (IsAlgClosed.splits _)
  have fd := Polynomial.IsSplittingField.finiteDimensional
    (IntermediateField.adjoin ℚ ((minpoly ℚ (θ : ℂ)).rootSet ℂ)) (minpoly ℚ (θ : ℂ))
  have := Normal.of_isSplittingField (E := IntermediateField.adjoin ℚ ((minpoly ℚ (θ : ℂ)).rootSet ℂ)) (minpoly ℚ (θ : ℂ))
  refine ⟨_, fd, ⟨⟩, ?_⟩
  have e := congrArg (IntermediateField.lift (F := k)) hθ
  rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] at e
  conv_lhs => rw [← e]
  refine IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.2 ?_)
  rw [Polynomial.mem_rootSet_of_ne (minpoly.ne_zero i)]
  exact minpoly.aeval ℚ _

lemma inertia_auto_preserves_algebraic_integral {O : ValuationSubring ℂ} {σ : ℂ ≃+* ℂ} (h : IsInertiaOnAlgebraic O σ) {a : ℂ} (ha : IsAlgebraic ℚ a) (hO : a ∈ O) :
    σ a ∈ O := by
  have := add_mem ((O.valuation_le_one_iff _).1 (h a ha hO).le) hO
  rwa [sub_add_cancel] at this

lemma exists_unramified_level (K : ComplexSubfield) [NumberField K] : ∃ N : ℕ, 0 < N ∧ ∀ (O : ValuationSubring ℂ) σ, O.valuation (N : ℂ) = 1 → IsInertiaOnAlgebraic O σ →
    ∀ a ∈ K, σ a = a := by
  classical
  have : ∀ φ : K →+* ℂ, ∃ n : ℕ, 0 < n ∧ ∀ O : ValuationSubring ℂ, O.valuation (n : ℂ) = 1 →
      (∀ a : 𝓞 K, O.valuation (φ a - (a : K)) < 1) → ∀ a : K, φ a = a := fun φ => by
    by_cases h : ∀ a : 𝓞 K, φ a = (a : K)
    · refine ⟨1, one_pos, fun _ _ _ a => ?_⟩
      obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) a
      rw [map_div₀]; push_cast; exact congrArg₂ _ (h x) (h y)
    push Not at h
    obtain ⟨a, ha⟩ := h
    have i : IsIntegral ℤ (φ a - (a : K)) :=
      (map_isIntegral_int φ a.isIntegral_coe).sub (map_isIntegral_int (algebraMap K ℂ) a.isIntegral_coe)
    obtain ⟨y, hMultiplierNeZero, hy⟩ := IsAlgebraic.exists_integral_multiple (i.isAlgebraic.inv)
    refine ⟨y.natAbs, Int.natAbs_pos.2 hMultiplierNeZero, fun O h1 h2 => absurd h1 (ne_of_lt ?_)⟩
    have e : (y : ℂ) = (φ a - (a : K)) * (y • (φ a - ((a : K) : ℂ))⁻¹) := by
      rw [zsmul_eq_mul]; field_simp [sub_ne_zero.2 ha]
    have : O.valuation (y : ℂ) < 1 := by
      rw [e, map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (h2 a) ((O.valuation_le_one_iff _).2 (integers_mem_valuationSubring O hy))
    rw [Nat.cast_natAbs]
    rcases abs_choice y with c | c <;> simpa [c] using this
  choose n n0 hn using this
  refine ⟨∏ φ, n φ, Finset.prod_pos fun φ _ => n0 φ, fun O σ h1 h2 a ha => ?_⟩
  let φ : K →+* ℂ := (σ : ℂ →+* ℂ).comp (algebraMap K ℂ)
  refine hn φ O ?_ (fun b => h2 _ (isAlgebraic_of_mem_base K b.1.2) (integers_mem_valuationSubring O (map_isIntegral_int (algebraMap K ℂ) b.isIntegral_coe))) ⟨a, ha⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem n (Finset.mem_univ φ)
  rw [hc, Nat.cast_mul, map_mul] at h1
  have le : ∀ m : ℕ, O.valuation (m : ℂ) ≤ 1 := fun m => (O.valuation_le_one_iff _).2 (natCast_mem O m)
  exact le_antisymm (le _) (not_lt.1 fun c' => (mul_lt_one_of_nonneg_of_lt_one_left zero_le c' (le c)).ne h1)

lemma lift (A : isAutomorphismMatrix) (L : ComplexSubfield) [NumberField L] [IsGalois ℚ L] (u : HeightOneSpectrum (𝓞 L)) (O : ValuationSubring ℂ)
    (E : (u.valuation L).IsEquiv (O.comap (algebraMap L ℂ)).valuation) {p : ℕ} (hp : p ≠ 0) (vp : O.valuation (p : ℂ) < 1) :
    ∀ g ∈ Support2 u, ∃ σ, IsInertiaOnAlgebraic O σ ∧ ∀ y : L, σ y = g y := by
  classical
  let J₀ : Submonoid (L ≃ₐ[ℚ] L) :=
    { carrier := {g | ∃ σ, IsInertiaOnAlgebraic O σ ∧ ∀ y : L, σ y = g y}
      one_mem' := ⟨RingEquiv.refl ℂ, fun a _ _ => by simp, fun _ => rfl⟩
      mul_mem' := by
        rintro g h ⟨σ, h1, h2⟩ ⟨τ, h3, h4⟩
        refine ⟨τ.trans σ, fun a ha hO => ?_, fun y => by rw [RingEquiv.trans_apply, h4, h2]; rfl⟩
        have := O.valuation.map_add_lt (h1 (τ a) (isAlgebraic_ringHom_apply (τ : ℂ →+* ℂ) ha) (inertia_auto_preserves_algebraic_integral h3 ha hO)) (h3 a ha hO)
        rwa [sub_add_sub_cancel] at this }
  let J : Subgroup (L ≃ₐ[ℚ] L) :=
    { toSubmonoid := J₀
      inv_mem' := fun {g} hg => by
        obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers g))
        exact hk ▸ pow_mem (S := J₀) hg k }
  have hJLeSubgroup : J ≤ Support2 u := by
    rintro g ⟨σ, h1, h2⟩
    rw [Ideal.mem_inertia]
    intro x
    rw [← u.valuation_lt_one_iff_mem (K := L), E.lt_one_iff_lt_one, valuation_comap_lt_one_iff]
    have := h1 ((x : L) : ℂ) (isAlgebraic_of_mem_base L x.1.2) (integers_mem_valuationSubring O (map_isIntegral_int (algebraMap L ℂ) x.isIntegral_coe))
    rw [h2] at this
    exact this
  obtain ⟨π, hπ⟩ := u.valuation_exists_uniformizer L
  let a : L := ∏ h : J, h.1 π
  have va : u.valuation L a = exp (-(Nat.card J : ℤ)) := by
    rw [map_prod, Finset.prod_congr rfl fun h _ => inertia_preserves_uniformizer_valuation u (hJLeSubgroup h.2) hπ, Finset.prod_const, ← exp_nsmul]
    simp
  have : NumberField (⊥ : IntermediateField ℚ ℂ) := NumberField.of_module_finite ℚ _
  obtain ⟨q, hq⟩ : ∃ q : ℚ, O.valuation (q : ℂ) = O.valuation (a : ℂ) := by
    by_contra! c
    obtain ⟨σ, -, h2, h3⟩ := exists_poly_derivation_extends ⊥ A O hp vp (isAlgebraic_of_mem_base L a.2) fun b hb => by
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hb
      exact c q
    let g := (σ : ℂ →+* ℂ).toRatAlgHom.restrictNormal' L
    have hg : ∀ y : L, σ y = g y := fun y => ((σ : ℂ →+* ℂ).toRatAlgHom.restrictNormal_commutes L y).symm
    refine h3 ((hg a).trans (congrArg Subtype.val ?_))
    rw [map_prod]
    exact Fintype.prod_equiv (Equiv.mulLeft (⟨g, σ, h2, hg⟩ : J)) _ _ fun _ => rfl
  have e : u.valuation L (algebraMap ℚ L q) = u.valuation L a := E.eq_iff.2 ((comap_valuation_eq_iff2 O _ _ _).2 (by simpa using hq))
  have : u.asIdeal.LiesOver (u.under (𝓞 ℚ)).asIdeal := ⟨rfl⟩
  rw [valuation_algebraMap_pow_inertia (u.under (𝓞 ℚ)) u q, va] at e
  have l := congrArg log e
  rw [log_pow, log_exp, nsmul_eq_mul] at l
  have hSubgroupCardDvdJ : Nat.card (Support2 u) ∣ Nat.card J := Int.natCast_dvd_natCast.1 ⟨-_, by rw [mul_neg, l, neg_neg]⟩
  have := Subgroup.eq_of_le_of_card_ge hJLeSubgroup (Nat.le_of_dvd Nat.card_pos hSubgroupCardDvdJ)
  exact fun g hg => (this ▸ hg : g ∈ J)

lemma log_norm_map_mul_finrank (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (I : Ideal (𝓞 F)) :
    Real.log (Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L)))) * Module.finrank ℚ F =
      Real.log (Ideal.absNorm I) * Module.finrank ℚ L := by
  have e : Ideal.absNorm (I.map (algebraMap (𝓞 F) (𝓞 L))) = Ideal.absNorm I ^ Module.finrank F L := by
    rw [Ideal.absNorm_algebraMap]
    first
    | rfl
    | rw [IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L]
  rw [e, ← Module.finrank_mul_finrank ℚ F L, Nat.cast_pow, Real.log_pow]
  push_cast; ring
end MixedShimura2.Special2.IsUniformizerLike
