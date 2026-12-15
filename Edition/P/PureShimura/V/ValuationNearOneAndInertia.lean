/- Reading edition
Proves multiplicative estimates for elements of valuation close to one, triviality of
near-identity automorphisms, existence of uniformizers, and an algebraic element whose
stabilizer controls inertia-type subgroups.
-/

import P.PureShimura.V.ValuationSubringBasics
import P.PureShimura.G.GaloisActionEtaleLocalization
import P.Siegel.T.ThetaRootsOfUnityAlgebraicity
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples

set_option autoImplicit false
noncomputable section
namespace PureShimura2.AsympMonotone.T
open NumberField Siegel2.ValuationGaloisDescent
section
variable {L : Type} [Field L] (O : ValuationSubring L)
theorem valuation_sum_of_near_ratios {ι : Type} (s : Finset ι) (f : ι → L) {y : L} (hyPos : y ≠ 0) (h : ∀ i ∈ s, O.valuation (f i / y - 1) < 1)
    (n : O.valuation (s.card : L) = 1) : O.valuation (∑ i ∈ s, f i) = O.valuation y := by
  have : ∑ i ∈ s, f i = y * (s.card + ∑ i ∈ s, (f i / y - 1)) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div]; simp [mul_div_cancel₀ _ hyPos]
  rw [this, map_mul, Valuation.map_add_eq_of_lt_left _ (n ▸ Valuation.map_sum_lt _ one_ne_zero h), n, mul_one]
theorem exists_unit_term {a : L} (h : O.valuation (a - 1) < 1) : O.valuation a = 1 := by
  simpa using Valuation.map_one_add_of_lt _ h
theorem mul_near_one {a b : L} (h : O.valuation (a - 1) < 1) (h' : O.valuation (b - 1) < 1) : O.valuation (a * b - 1) < 1 := by
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact Valuation.map_add_lt _ (by rwa [map_mul, exists_unit_term O h, one_mul]) h
theorem div_near_one {a b : L} (u : O.valuation b = 1) (h : O.valuation (a - b) < 1) : O.valuation (a / b - 1) < 1 := by
  rwa [div_sub_one fun z => by simp [z] at u, map_div₀, u, div_one]
theorem valuation_natCast_eq_one7 {p n : ℕ} (hp : p.Prime) (lt : O.valuation p < 1) (h : ¬ p ∣ n) : O.valuation n = 1 :=
  (valuation_eq_one_iff6 O (natCast_mem O n)).2 fun z => by
    obtain ⟨P, i, k⟩ := exists_prime_of_valuation (Int.castRingHom L) O fun a => by simp
    obtain ⟨a, b, s⟩ := Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 h)
    exact i.ne_top ((Ideal.eq_top_iff_one P).2 (s ▸ P.add_mem (P.mul_mem_left _ ((k _).2 (by simpa using lt)))
      (P.mul_mem_left _ ((k _).2 (by simpa using z)))))
variable {K : Type} [Field K] [Algebra K L] [FiniteDimensional K L]
theorem valuation_aut_eq (g : L ≃ₐ[K] L) (h : ∀ b, O.valuation b < 1 → O.valuation (g b) < 1) (x : L) :
    O.valuation (g x) = O.valuation x := by
  have k : ∀ x, ¬ O.valuation (g x) < O.valuation x := fun x l => by
    have : StrictAnti fun i : ℕ => O.valuation ((g ^ i) x) := strictAnti_nat_of_succ_lt fun i => by
      induction i with
      | zero => simpa using l
      | succ i a =>
        have z := zero_le.trans_lt a
        have := h _ ((map_div₀ _ _ _).trans_lt ((div_lt_one₀ z).2 a))
        rwa [map_div₀, map_div₀, div_lt_one₀ (by simpa [zero_lt_iff] using z), ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply,
          ← pow_succ', ← pow_succ'] at this
    simpa using this (orderOf_pos g)
  refine le_antisymm (not_lt.1 fun l => k x⁻¹ ?_) (not_lt.1 (k x))
  have x0 : x ≠ 0 := fun z => by simp [z] at l
  rwa [map_inv₀, map_inv₀, map_inv₀, inv_lt_inv₀ (zero_le.trans_lt l) (by simpa [zero_lt_iff] using x0)]
theorem aut_eq_one_of_near_identity (g : L ≃ₐ[K] L) (n : O.valuation (orderOf g : L) = 1) (h : ∀ x, x ≠ 0 → O.valuation (g x / x - 1) < 1) : g = 1 :=
  AlgEquiv.ext fun x => by_contra fun ne => by
    have hyPos : g x - x ≠ 0 := sub_ne_zero.2 ne
    have := valuation_sum_of_near_ratios O (Finset.range (orderOf g)) (fun i => (g ^ (i + 1)) x - (g ^ i) x) hyPos (fun i m => by
      clear m
      rw [pow_succ, AlgEquiv.mul_apply, ← map_sub]
      induction i with
      | zero => simp [hyPos]
      | succ i a =>
        have z := (map_ne_zero (g ^ i)).2 hyPos
        have := mul_near_one O (h _ z) a
        rwa [div_mul_div_cancel₀ z, ← AlgEquiv.mul_apply, ← pow_succ'] at this) (by simpa using n)
    rw [Finset.sum_range_sub fun i => (g ^ i) x] at this
    exact hyPos ((map_eq_zero O.valuation).1 (by simpa using this.symm))
end

variable {p : ℕ} (hp : p.Prime)
include hp
section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (O : ValuationSubring L)
  (lt : O.valuation p < 1)
include lt
theorem exists_integral_fraction_unit_denom2 {a : L} (h : a ∈ O) : ∃ n d : 𝓞 L, a * d = n ∧ O.valuation d = 1 := by
  obtain ⟨u, e⟩ := exists_heightOneSpectrum_valuation_isEquiv O hp.ne_zero lt
  obtain ⟨n, d, a1, a2, -⟩ := exists_numerator_denominator_unit (1 : L ≃ₐ[L] L) u u (fun x => by simp) a (e.le_one_iff_le_one.1 ((O.valuation_le_one_iff a).2 h))
  exact ⟨n, d, a1, e.eq_one_iff_eq_one.2 a2⟩
theorem upper_companion : ∃ f : ℕ, 0 < f ∧ ∀ a : 𝓞 L, O.valuation ((a : L) ^ p ^ f - a) < 1 := by
  obtain ⟨P, _, k⟩ := exists_prime_of_valuation (algebraMap (𝓞 L) L) O fun a => integers_mem_valuationSubring O a.isIntegral_coe
  have m : (p : 𝓞 L) ∈ P := (k _).2 (by simpa using lt)
  have n : P ≠ ⊥ := fun z => hp.ne_zero (by simpa [z] using m)
  haveI := Ring.DimensionLEOne.maximalOfPrime n inferInstance
  letI := Ideal.Quotient.field P
  haveI := Ideal.finiteQuotientOfFreeOfNeBot P n
  haveI := Fintype.ofFinite (𝓞 L ⧸ P)
  haveI := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast _ p).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 m))
  obtain ⟨f, -, e⟩ := FiniteField.card (𝓞 L ⧸ P) p
  exact ⟨f, f.2, fun a => by simpa using (k _).1 (Ideal.Quotient.eq.1 (by rw [map_pow, ← e, FiniteField.pow_card]) : a ^ p ^ (f : ℕ) - a ∈ P)⟩
theorem exists_base_element_valuation_pow [IsGalois K L] (f : ℕ) (hf : ∀ a : 𝓞 K, O.valuation (algebraMap K L (a ^ p ^ f - a)) < 1)
    (c : ∀ g g' : L ≃ₐ[K] L, g * g' = g' * g) (n : ¬ p ∣ Nat.card (L ≃ₐ[K] L)) (x : L) :
    ∃ b : K, O.valuation (algebraMap K L b) = O.valuation x ^ (p ^ f - 1) := by
  classical
  by_cases x0 : x = 0
  · exact ⟨0 ^ (p ^ f - 1), by simp [x0]⟩
  haveI := Fact.mk hp
  haveI := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast (IsLocalRing.residue O) p).symm.trans
    ((IsLocalRing.residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 (by simpa using lt))))
  let r := (IsLocalRing.residue O).comp ((algebraMap (𝓞 L) L).codRestrict O fun a => integers_mem_valuationSubring O a.isIntegral_coe)
  have k : ∀ a b, r a = r b ↔ O.valuation ((a : L) - b) < 1 := fun a b => Ideal.Quotient.eq.trans (O.valuation_lt_one_iff _)
  obtain ⟨φ, e⟩ := conj (G := L ≃ₐ[K] L) (.id _) r ((iterateFrobenius _ p f).comp r) (by rintro _ rfl; simp) fun b h => by
    obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := 𝓞 K) b h
    exact ⟨_, rfl, (map_pow r _ _).symm.trans ((k _ _).2 (by have := hf a; rw [map_sub, map_pow] at this; exact this))⟩
  replace e : ∀ a : 𝓞 L, O.valuation (φ a - a ^ p ^ f) < 1 := fun a => (k _ _).1 (((map_pow r a _).trans (e a)).symm)
  have e1 : ∀ a ∈ O, O.valuation (φ a - a ^ p ^ f) < 1 := fun a h => by
    obtain ⟨u, d, q, v⟩ := exists_integral_fraction_unit_denom2 hp O lt h
    have v' : O.valuation (φ d) = 1 := by
      simpa [v] using Valuation.map_add_eq_of_lt_right O.valuation (y := (d : L) ^ p ^ f) ((e d).trans_eq (by simp [v]))
    rw [← mul_one (O.valuation _), ← congrArg (_ * ·) v', ← map_mul, show (φ a - a ^ p ^ f) * φ d = φ u - u ^ p ^ f - a ^ p ^ f * (φ d - d ^ p ^ f) by
      rw [← q, map_mul]; ring]
    exact Valuation.map_sub_lt _ (e u) ((map_mul _ _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right
      ((O.valuation_le_one_iff _).2 (pow_mem h _)) zero_le (e d)))
  have q0 := pow_pos hp.pos f
  have hValAdd := valuation_aut_eq O φ fun b l => by
    simpa using Valuation.map_add_lt _ (e1 b ((O.valuation_le_one_iff b).1 l.le)) ((map_pow _ b _).trans_lt (pow_lt_one₀ zero_le l q0.ne'))
  have hOfValuationDiffLtOne := fun (g : L ≃ₐ[K] L) (h : ∀ b ∈ O, O.valuation (g b - b) < 1) => valuation_aut_eq O g fun b l => by
    simpa using Valuation.map_add_lt _ (h b ((O.valuation_le_one_iff b).1 l.le)) l
  let H : Subgroup (L ≃ₐ[K] L) := ⟨⟨⟨{g | ∀ b ∈ O, O.valuation (g b - b) < 1}, fun {g g'} h h' b m => by
    simpa using Valuation.map_add_lt _ ((hOfValuationDiffLtOne g h _).trans_lt (h' b m)) (h b m)⟩, by simp⟩, fun {g} h b m => by
    rw [← hOfValuationDiffLtOne g h, map_sub, Valuation.map_sub_swap]; simpa using h b m⟩
  obtain ⟨b, hb⟩ := exists_base_of_inertia_fixed (K := K) O hp.ne_zero lt (∑ g : H, g.1 (x ^ (p ^ f - 1))) fun σ h => by
    rw [map_sum]; exact Fintype.sum_equiv (Equiv.mulLeft (⟨σ, h⟩ : H)) _ _ fun _ => rfl
  refine ⟨b, hb.trans ((valuation_sum_of_near_ratios O _ _ (pow_ne_zero _ x0) (fun ⟨g, h⟩ _ => ?_) (valuation_natCast_eq_one7 O hp lt fun d =>
    n (d.trans (by simpa using H.card_subgroup_dvd_card)))).trans (map_pow _ _ _))⟩
  have v0 := (map_ne_zero O.valuation).2 x0
  have u1 : O.valuation (g x / x) = 1 := by rw [map_div₀, hOfValuationDiffLtOne g h, div_self v0]
  have hValuationQuotientOne : O.valuation (φ x / x) = 1 := by rw [map_div₀, hValAdd, div_self v0]
  have a1 := div_near_one O ((hValAdd _).trans u1) ((Valuation.map_sub_swap _ _ _).trans_lt (e1 _ ((O.valuation_le_one_iff _).1 u1.le)))
  have := mul_near_one O a1 (div_near_one O hValuationQuotientOne (h _ ((O.valuation_le_one_iff _).1 hValuationQuotientOne.le)))
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero q0.ne'
  rw [map_div₀, map_div₀, ← AlgEquiv.mul_apply, c, AlgEquiv.mul_apply, hj] at this
  rw [hj, Nat.add_sub_cancel, map_pow]
  convert this using 3
  have := (map_ne_zero g).2 x0
  have := (map_ne_zero φ).2 x0
  have := (map_ne_zero g).2 this
  rw [div_pow, pow_succ, pow_succ]; field_simp
theorem exists_uniformizer10 : ∃ π : L, π ≠ 0 ∧ O.valuation π < 1 ∧ ∀ b, b ≠ 0 → ∃ j : ℤ, O.valuation b = O.valuation (π ^ j) := by
  obtain ⟨u, e⟩ := exists_heightOneSpectrum_valuation_isEquiv O hp.ne_zero lt
  obtain ⟨π, h⟩ := u.valuation_exists_uniformizer L
  refine ⟨π, fun z => WithZero.exp_ne_zero (h.symm.trans (by rw [z, map_zero])), e.lt_one_iff_lt_one.2 (by rw [h, ← WithZero.exp_zero, WithZero.exp_lt_exp]; decide),
    fun b n => ⟨-WithZero.log (u.valuation L b), e.eq_iff.2 ?_⟩⟩
  rw [map_zpow₀, h, ← WithZero.exp_zsmul]
  simp [WithZero.exp_log ((u.valuation L).ne_zero_iff.2 n)]
end

variable (V : ValuationSubring ℂ) (lt : V.valuation p < 1) (k : IntermediateField ℚ ℂ) [NumberField k]
include lt
theorem exists_uniformizer5 : ∃ π ∈ k, π ≠ 0 ∧ V.valuation π < 1 ∧ ∀ b ∈ k, b ≠ 0 → ∃ j : ℤ, V.valuation b = V.valuation π ^ j := by
  obtain ⟨π, a, b, c⟩ := exists_uniformizer10 hp (V.comap (algebraMap k ℂ)) (by rw [valuation_comap_lt_one_iff]; simpa using lt)
  exact ⟨π, π.2, by simpa using a, (valuation_comap_lt_one_iff _ _ _).1 b, fun x m n => (c ⟨x, m⟩ fun z => n (congrArg Subtype.val z)).imp fun j e => by
    simpa using (comap_valuation_eq_iff2 _ _ _ _).1 e⟩
omit hp lt in
theorem exists_product_expansion (s : Set ℂ) [Finite s] (h : ∀ a ∈ s, IsAlgebraic ℚ a) : NumberField (k ⊔ .adjoin ℚ s : IntermediateField ℚ ℂ) :=
  haveI := IntermediateField.finiteDimensional_adjoin fun a m => (h a m).isIntegral
  {}
omit k in
theorem norm_le_of_scaled_bound2 {a c : ℂ} (ha : IsAlgebraic ℚ a) (hc : IsAlgebraic ℚ c) (a0 : a ≠ 0) (l : V.valuation c < 1) :
    ∃ n : ℕ, V.valuation c ^ n < V.valuation a := by
  haveI : NumberField (⊥ : IntermediateField ℚ ℂ) := {}
  haveI := exists_product_expansion ⊥ {a, c} (by simp [ha, hc])
  obtain ⟨π, -, p0, p1, e⟩ := exists_uniformizer5 hp V lt (⊥ ⊔ .adjoin ℚ {a, c})
  have m := fun x (h : x ∈ ({a, c} : Set ℂ)) => e x (le_sup_right (α := IntermediateField ℚ ℂ) (IntermediateField.subset_adjoin ℚ _ h))
  by_cases c0 : c = 0
  · exact ⟨1, by simpa [c0, zero_lt_iff] using a0⟩
  obtain ⟨i, e1⟩ := m a (by simp) a0
  obtain ⟨j, e2⟩ := m c (by simp) c0
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  rw [e2, zpow_lt_one_iff_right_of_lt_one₀ z p1] at l
  refine ⟨i.natAbs + 1, ?_⟩
  rw [e1, e2, ← zpow_natCast, ← zpow_mul, zpow_lt_zpow_iff_right_of_lt_one₀ z p1]
  push_cast; nlinarith [le_abs_self i, abs_nonneg i]
omit hp lt in
theorem denominator_mul_inv_height_pow_le (N : Subgroup (ℂ ≃ₐ[k] ℂ)) [N.Normal] (s : Finset ℂ) (h : ∀ g : ℂ ≃ₐ[k] ℂ, (∀ a ∈ s, IsAlgebraic ℚ a → g a = a) → g ∈ N) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra k L) (_ : IsGalois k L) (j : L →+* ℂ) (r : (ℂ ≃ₐ[k] ℂ) →* (L ≃ₐ[k] L)),
      (∀ a : k, j (algebraMap k L a) = a) ∧ Function.Surjective r ∧ r.ker = N ∧ ∀ g x, j (r g x) = g (j x) := by
  obtain ⟨E, _, _, hE⟩ := exists_finite_galois_containing k s
  have hRestrictSurjective2 : Function.Surjective (AlgEquiv.restrictNormalHom (F := k) (K₁ := ℂ) E) := fun g => by
    obtain ⟨ρ, e⟩ := exists_complex_automorphism_extending k (isAut_of Siegel2.F.complex_extensions_and_independence) E ((algebraMap E ℂ).comp g)
    exact ⟨.ofRingEquiv (f := ρ) fun a => (e (algebraMap k E a)).trans (congrArg (algebraMap E ℂ) (g.commutes a)), AlgEquiv.ext fun x =>
      Subtype.ext ((AlgEquiv.restrictNormalHom_apply E _ x).trans (e x))⟩
  haveI := Subgroup.Normal.map ‹N.Normal› _ hRestrictSurjective2
  let L := IntermediateField.fixedField (N.map (AlgEquiv.restrictNormalHom E))
  refine ⟨L, inferInstance, .of_module_finite k L, inferInstance, inferInstance, (algebraMap E ℂ).comp (algebraMap L E),
    (AlgEquiv.restrictNormalHom L).comp (AlgEquiv.restrictNormalHom E), fun _ => rfl, (AlgEquiv.restrictNormalHom_surjective E).comp hRestrictSurjective2,
    ?_, fun g x => (congrArg Subtype.val (AlgEquiv.restrictNormalHom_apply L _ x)).trans (AlgEquiv.restrictNormalHom_apply E g _)⟩
  rw [← MonoidHom.comap_ker, IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  exact Subgroup.comap_map_eq_self fun g m => h g fun a i j =>
    (AlgEquiv.restrictNormalHom_apply E g ⟨a, hE a i j⟩).symm.trans (by rw [MonoidHom.mem_ker.1 m]; rfl)
theorem exists_algebraic_point_separating : ∃ t, IsAlgebraic ℚ t ∧ ∀ (N : Subgroup (ℂ ≃ₐ[k] ℂ)) (s : Finset ℂ), (∀ σ : ℂ ≃ₐ[k] ℂ,
    ((∀ a ∈ s, IsAlgebraic ℚ a → σ a = a) → σ ∈ N) ∧ (∃ n, ¬ p ∣ n ∧ σ ^ n ∈ N) ∧ ∀ τ, σ * τ * σ⁻¹ * τ⁻¹ ∈ N) →
    ∀ σ : ℂ ≃ₐ[k] ℂ, σ t = t → Siegel2.uniformHeightOrSubspace.IsInertiaOnAlgebraic V σ.toRingEquiv → σ ∈ N := by
  obtain ⟨π, hPiMem, p0, -, un⟩ := exists_uniformizer5 hp V lt k
  obtain ⟨f, hFCondition, hf⟩ := upper_companion hp (V.comap (algebraMap k ℂ)) (by rw [valuation_comap_lt_one_iff]; simpa using lt)
  have q0 : 0 < p ^ f - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hFCondition.ne' hp.one_lt)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq π q0
  have ta : IsAlgebraic ℚ t := (ht ▸ isAlgebraic_of_mem_base k hPiMem).of_pow q0
  refine ⟨t, ta, fun N s h g hGCondition hGConstraint => ?_⟩
  haveI : N.Normal := ⟨fun n m g => by simpa using N.mul_mem ((h g).2.2 n) m⟩
  obtain ⟨L, _, _, _, _, ι, r, i0, hRestrictSurjective, rfl, hExtensionSpec⟩ := denominator_mul_inv_height_pow_le k N s fun g => (h g).1
  have hPrimeNotDvdOrder : ∀ g : L ≃ₐ[k] L, ¬ p ∣ orderOf g := hRestrictSurjective.forall.2 fun g d => let ⟨n, a, b⟩ := (h g).2.1
    a (d.trans (orderOf_dvd_of_pow_eq_one ((map_pow r g n).symm.trans b)))
  haveI := Fact.mk hp
  have hComapValuationLtOne : (V.comap ι).valuation p < 1 := by rw [valuation_comap_lt_one_iff]; simpa using lt
  refine aut_eq_one_of_near_identity _ _ (valuation_natCast_eq_one7 _ hp hComapValuationLtOne (hPrimeNotDvdOrder _)) fun x x0 => ?_
  obtain ⟨b, e⟩ := exists_base_element_valuation_pow (K := k) hp _ hComapValuationLtOne f (fun a => by rw [valuation_comap_lt_one_iff, i0]; exact (valuation_comap_lt_one_iff _ _ _).1 (hf a))
    (hRestrictSurjective.forall₂.2 fun g g' => by simpa [mul_inv_eq_iff_eq_mul] using (h g).2.2 g')
    (fun d => let ⟨g, o⟩ := exists_prime_orderOf_dvd_card' p d; hPrimeNotDvdOrder g o.symm.dvd) x
  rw [← map_pow, comap_valuation_eq_iff2, map_pow, map_pow, i0] at e
  have x1 := (map_ne_zero V.valuation).2 ((map_ne_zero ι).2 x0)
  obtain ⟨j, hValuationPow⟩ := un b b.2 ((map_ne_zero V.valuation).1 (e.trans_ne (pow_ne_zero _ x1)))
  have u : V.valuation (ι x) = V.valuation (t ^ j) := (pow_left_inj₀ zero_le zero_le q0.ne').1 (by
    rw [← e, map_zpow₀, ← zpow_natCast, zpow_comm, zpow_natCast, ← map_pow, ht]; exact hValuationPow)
  have u' : V.valuation (ι x / t ^ j) = 1 := by rw [map_div₀, ← u, div_self x1]
  have := div_near_one V u' (hGConstraint _ (mem_algebraicClosure_iff.1 (div_mem (mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic x).algHom
    ι.toRatAlgHom)) (zpow_mem (mem_algebraicClosure_iff.2 ta) j))) ((V.valuation_le_one_iff _).1 u'.le))
  rw [map_div₀, map_zpow₀, show g.toRingEquiv t = t from hGCondition, div_div_div_cancel_right₀ ((map_ne_zero _).1 (u ▸ x1))] at this
  rwa [valuation_comap_lt_one_iff, map_sub, map_div₀, map_one, hExtensionSpec]

end PureShimura2.AsympMonotone.T
