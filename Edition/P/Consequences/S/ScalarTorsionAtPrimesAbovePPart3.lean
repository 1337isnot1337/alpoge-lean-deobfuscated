/- Reading edition
Relates local integrality to vanishing orders and studies scalar Galois actions on
p-torsion above p when the j-invariant is integral.
-/

module
public import P.Consequences.I.InertiaScalarActionHypothesesPart3
public import P.Consequences.T.TorsionProductUnderIntegralModelsPart3
public import P.Consequences.I.InertiaScalingOfVanishingOrdersPart3
public import P.Consequences.I.InertiaBoundForRadicalElementsPart3
public import P.Consequences.P.PrimeVanishingOrderDegreeBoundPart3
public import P.Consequences.L.LocalTorsionAssemblyCorollaries

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

private lemma valuation_le_one_iff_order_nonneg3 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (x : K) : w.valuation K x ≤ 1 ↔ 0 ≤ projectiveVanishingOrder w x := by
  by_cases hx : x = 0
  · simp [hx, projectiveVanishingOrder]
  have h0 : w.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [projectiveVanishingOrder, neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

private lemma nat_cast_not_mem_of_coprime_of_mem {R : Type} [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) {p n : ℕ}
    (hcop : Nat.Coprime n p) (hp : (p : R) ∈ I) : (n : R) ∉ I := by
  intro hn
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hcop : IsCoprime (n : ℤ) p)
  apply hI
  rw [Ideal.eq_top_iff_one]
  have h := congrArg (Int.cast : ℤ → R) hab
  push_cast at h
  rw [← h]
  exact I.add_mem (I.mul_mem_left _ hn) (I.mul_mem_left _ hp)

private lemma valuation_nat_cast_eq_one_of_not_mem {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : (n : 𝓞 K) ∉ w.asIdeal) :
    w.valuation K (n : K) = 1 := by
  have h := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) (v := w)).2 hn
  rwa [map_natCast] at h

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open Classical in
theorem scalar_torsion_at_prime_above_p [IsGalois F L] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (p : ℕ)
    [Fact p.Prime] (hp : 5 ≤ p) (v : HeightOneSpectrum (𝓞 F)) (hpMem23 : (p : 𝓞 F) ∈ v.asIdeal)
    (hj : v.valuation F (jInv2 W) ≤ 1) (u : L) (hu : u ^ 12 = algebraMap F L W.Δ)
    (eL : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (he : Function.Injective eL)
    (hs : ∀ σ : L ≃ₐ[F] L, ∃ c : ZMod p, c ≠ 0 ∧
      ∀ a, Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (eL a) = eL (c • a))
    (ρ : Option (ZMod p) → F)
    (hρ : ∀ c, algebraMap F L (ρ c) = normalizedTorsionProduct (W.baseChange L) p (eL (projectiveLineRep p c)))
    (hsum : ∑ c, projectiveVanishingOrder v (ρ c) = -12 * projectiveVanishingOrder v (p : F)) :
    ∃ (P : HeightOneSpectrum (𝓞 L)) (W' : WeierstrassCurve L)
      (e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point), InertiaScalarActionData p v P u W' e' ρ := by
  have hpp : p.Prime := Fact.out
  obtain ⟨P, hPOverV⟩ := exists_height_one_prime_over (L := L) v
  have hInertiaCard := vanishing_order_map_eq_card_inertia_mul v P hPOverV
  have hmem : ∀ n : ℕ, (n : 𝓞 L) ∈ P.asIdeal → (n : 𝓞 F) ∈ v.asIdeal := by
    intro n hn
    rw [← hPOverV, Ideal.mem_comap, map_natCast]
    exact hn
  have hpP : (p : 𝓞 L) ∈ P.asIdeal := by
    have h : (p : 𝓞 F) ∈ P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) := hPOverV ▸ hpMem23
    rwa [Ideal.mem_comap, map_natCast] at h
  have hcard : (0 : ℤ) < Nat.card (inertiaSubgroup2 F P) := by
    have h1 := (prime_vanishing_order_bounds P hpp hpP).1
    rw [← map_natCast (algebraMap F L), hInertiaCard] at h1
    rcases Nat.eq_zero_or_pos (Nat.card (inertiaSubgroup2 F P)) with h | h
    · rw [h] at h1
      simp at h1
    · exact_mod_cast h
  have hValLeOneIff : ∀ r : F, P.valuation L (algebraMap F L r) ≤ 1 ↔ v.valuation F r ≤ 1 := by
    intro r
    rw [valuation_le_one_iff_order_nonneg3, valuation_le_one_iff_order_nonneg3, hInertiaCard,
      mul_nonneg_iff_of_pos_left hcard]
  have hunit : ∀ n : ℕ, n.Prime → n < p → P.valuation L (n : L) = 1 := by
    intro n hn hnp
    refine valuation_nat_cast_eq_one_of_not_mem P fun h => ?_
    exact nat_cast_not_mem_of_coprime_of_mem v.asIdeal v.isPrime.ne_top
      ((Nat.coprime_primes hn hpp).2 (by omega)) hpMem23 (hmem n h)
  have h2 : P.valuation L (2 : L) = 1 := by
    simpa using hunit 2 Nat.prime_two (by omega)
  have h3 : P.valuation L (3 : L) = 1 := by
    simpa using hunit 3 Nat.prime_three (by omega)
  have hSixOrderZero : projectiveVanishingOrder P (6 : L) = 0 := by
    have h : P.valuation L (6 : L) = 1 := by
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, h2, h3, one_mul]
    simp [projectiveVanishingOrder, h]
  have hJBaseChange : jInv2 (W.baseChange L) = algebraMap F L (jInv2 W) := by
    simp [jInv2, baseChange, map_c₄, map_Δ]
  have hDeltaBaseChange : (W.baseChange L).Δ = algebraMap F L W.Δ := by
    simp [baseChange, map_Δ]
  have hDeltaNeZero : (W.baseChange L).Δ ≠ 0 := by
    rw [hDeltaBaseChange]
    exact (map_ne_zero _).2 hΔ
  have hJValLeOne : P.valuation L (jInv2 (W.baseChange L)) ≤ 1 := by
    rw [hJBaseChange, hValLeOneIff]
    exact hj
  obtain ⟨W', φ, hGoodReduction, hx, hiso⟩ := exists_integral_model_preserving_torsionProduct (P.valuation L) (W.baseChange L)
    hDeltaNeZero u (hu.trans hDeltaBaseChange.symm) hJValLeOne h2 h3
  let e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point := φ.symm.toAddMonoidHom.comp eL
  have hInjective : Function.Injective e' := φ.symm.injective.comp he
  have hg : ∀ c, projectiveLineRep p c ≠ 0 := by
    intro c h
    cases c with
    | none =>
      have h1 := congrFun h 1
      simp [projectiveLineRep] at h1
    | some t =>
      have h0 := congrFun h 0
      simp [projectiveLineRep] at h0
  have horder : ∀ {A : Type} [AddCommGroup A] (f : (Fin 2 → ZMod p) →+ A),
      Function.Injective f → ∀ a, a ≠ 0 → addOrderOf (f a) = p := by
    intro A _ f hf a ha
    apply addOrderOf_eq_prime
    · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul,
        map_zero]
    · exact fun h => ha (hf (h.trans (map_zero f).symm))
  have hRhoEq : ∀ c, algebraMap F L (ρ c) = normalizedTorsionProduct W' p (e' (projectiveLineRep p c)) := by
    intro c
    rw [hρ c, ← hiso p (e' (projectiveLineRep p c)) hpp (by omega) (horder e' hInjective _ (hg c))]
    simp [e']
  refine ⟨P, W', e', ?_⟩
  refine
    { fiveLe := hp
      good := hGoodReduction
      injective := hInjective
      orderAlgebraMap := hInertiaCard
      ratio := hRhoEq
      hOrderSum2 := hsum
      rhoOrderNonpos := ?_
      pOrderPos := ?_
      scalar := ?_
      card_le := card_inertia_le_mul_stabilizer_card P u (by norm_num) ⟨W.Δ, hu⟩ }
  · intro c
    have hloc := ((torsion_product_valuation_bounds2 L (W.baseChange L) p (eL (projectiveLineRep p c)) hDeltaNeZero hpp (by omega)
      (horder eL he _ (hg c))).2 P).1 ((valuation_le_one_iff_order_nonneg3 P _).1 hJValLeOne)
    rw [hSixOrderZero, mul_zero, ← hρ c, hInertiaCard] at hloc
    by_contra hNonzero
    have hpos := mul_pos hcard (not_le.1 hNonzero)
    omega
  · have h1 := (prime_vanishing_order_bounds v hpp hpMem23).1
    omega
  · intro σ _ hSigmaFix
    obtain ⟨c, hc0, hc⟩ := hs σ
    refine ⟨c, hc0, fun a => ?_⟩
    by_cases ha : a = 0
    · subst ha
      simp [e']
    have hca : c • a ≠ 0 := smul_ne_zero hc0 ha
    have hT : eL a ≠ 0 := fun h => ha (he (h.trans (map_zero eL).symm))
    have hT' : eL (c • a) ≠ 0 := fun h => hca (he (h.trans (map_zero eL).symm))
    have hSigmaXRep : σ ((eL a).xRep 0) = (eL (c • a)).xRep 0 := by
      rw [← hc a]
      generalize eL a = T
      cases T with
      | zero => exact map_one σ
      | some x y h => rfl
    change σ ((φ.symm (eL a)).xRep 0) = (φ.symm (eL (c • a))).xRep 0
    rw [hx _ hT, hx _ hT', map_div₀, map_add, map_mul, map_mul, map_pow, hSigmaFix, hSigmaXRep]
    simp only [baseChange, map_b₂, AlgEquiv.commutes]
    rw [map_ofNat σ 36, map_ofNat σ 3]

end ArithmeticResults
