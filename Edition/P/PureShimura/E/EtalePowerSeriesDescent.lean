/- Reading edition
Shows power series homomorphisms with coefficients in a subring factor through it, formal
étaleness of algebraic extensions in characteristic zero, coefficient vanishing for
shifted evaluations, and existence of primes lifting inertia conditions.
-/

import P.PureShimura.F.FormalTaylorSectionsForSmoothAlgebras
import P.PureShimura.G.GaloisActionEtaleLocalization

set_option autoImplicit false
noncomputable section
namespace PureShimura2.AsympMonotone.T
open MvPowerSeries
variable {σ : Type} [Finite σ]

omit [Finite σ] in
theorem exists_power_series_factor {A S Ω : Type} [CommRing A] [CommRing S] [CommRing Ω] {j : S →+* Ω} (inj : Function.Injective j)
    (g : A →+* MvPowerSeries σ Ω) (h : ∀ a m, coeff m (g a) ∈ j.range) : ∃ g' : A →+* MvPowerSeries σ S, (map j).comp g' = g := by
  choose c e using h
  have k : ∀ a, map j (c a : MvPowerSeries σ S) = g a := fun a => MvPowerSeries.ext (e a)
  have i : Function.Injective (map (σ := σ) j) := fun f f' q => MvPowerSeries.ext fun m => inj (congrArg (coeff m) q)
  exact ⟨⟨⟨⟨fun a => (c a : MvPowerSeries σ S), i (by rw [k, map_one, map_one])⟩, fun a b => i (by rw [map_mul, k, k, k, map_mul])⟩,
    i (by rw [map_zero]; exact (k 0).trans g.map_zero), fun a b => i (by rw [map_add]; exact (k _).trans (by rw [map_add, ← k, ← k]))⟩,
    RingHom.ext k⟩
theorem restrictedStabilizer {A S Ω : Type} [CommRing A] [CommRing S] [CommRing Ω] {f : A →+* S} (h : f.Etale) {j : S →+* Ω}
    (inj : Function.Injective j) (g : Ω →+* MvPowerSeries σ Ω) (c : ∀ x, constantCoeff (g x) = x)
    (k : ∀ a m, coeff m (g (j (f a))) ∈ j.range) (b : S) (m : σ →₀ ℕ) : coeff m (g (j b)) ∈ j.range := by
  letI := f.toAlgebra
  haveI : Algebra.Etale A S := RingHom.etale_algebraMap.1 h
  obtain ⟨α, e⟩ := exists_power_series_factor inj (g.comp (j.comp f)) k
  obtain ⟨t, t1, t2⟩ := exists_lift_mod_adic (Ideal.span (Set.range X)) α (C : S →+* MvPowerSeries σ S) fun a => mem_span_X_of_constantCoeff_eq_zero (inj (by
    have := congrArg constantCoeff (RingHom.congr_fun e a)
    simp only [RingHom.comp_apply, c, constantCoeff_map] at this
    simp only [map_sub, this, constantCoeff_C, map_zero]; exact sub_self _))
  have := hom_eq_of_unramified_close (A := A) (Ideal.span (Set.range X)) (g.comp j) ((map j).comp t) (by rw [RingHom.comp_assoc, t1, e]; rfl) fun s =>
    mem_span_X_of_constantCoeff_eq_zero (by have := constant_coeff_zero_of_mem_span (t2 s); simp only [map_sub, constantCoeff_C, sub_eq_zero] at this; simp [c, this])
  exact ⟨_, (congrArg (coeff m) (RingHom.congr_fun this b)).symm⟩
omit [Finite σ] in
theorem coeff_vanish_of_shift_eval_zero {O k : Type} [CommRing O] [CommRing k] (φ : O →+* k) (c : σ → k) {a : MvPolynomial σ O}
    (h : MvPolynomial.eval₂Hom ((C : k →+* MvPowerSeries σ k).comp φ) (fun i => C (c i) + X i) a = 0) (m : σ →₀ ℕ) :
    φ (a.coeff m) = 0 := by
  have e : MvPolynomial.eval₂Hom ((C : k →+* MvPowerSeries σ k).comp φ) (fun i => C (c i) + X i) =
      MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ) fun i => .C (c i) + .X i) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by simp
  have e' : (MvPolynomial.eval₂Hom MvPolynomial.C fun i => .X i - .C (c i)).comp
      (MvPolynomial.eval₂Hom (MvPolynomial.C.comp φ) fun i => .C (c i) + .X i) = MvPolynomial.map φ :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by simp
  rw [e] at h
  rw [← MvPolynomial.coeff_map, ← e', RingHom.comp_apply, MvPolynomial.coe_eq_zero_iff.1 h]
  simp
omit [Finite σ] in
theorem hEqOfFEq (A Ω : Type) [CommRing A] [IsDomain A] [CharZero A] [Field Ω] [Algebra A Ω] [FaithfulSMul A Ω]
    [Algebra.IsAlgebraic A Ω] : Algebra.FormallyEtale A Ω := by
  letI := FractionRing.liftAlgebra A Ω
  haveI := FractionRing.isScalarTower_liftAlgebra A Ω
  haveI := (IsFractionRing.comap_isAlgebraic_iff (A := A) (K := FractionRing A) (C := Ω)).1 inferInstance
  haveI := Algebra.FormallyEtale.of_isSeparable (FractionRing A) Ω
  haveI := Algebra.FormallyEtale.of_isLocalization (Rₘ := FractionRing A) (nonZeroDivisors A)
  exact .comp A (FractionRing A) Ω
omit [Finite σ] in
theorem localization_properties {B Ω : Type} [CommRing B] [Field Ω] {ι : B →+* Ω} (inj : Function.Injective ι) {t : B} (h : t ≠ 0) :
    ∃ j : Localization.Away t →+* Ω, Function.Injective j ∧ (∀ b, j (algebraMap B _ b) = ι b) ∧
      ∀ x, x ∈ j.range ↔ ∃ (n : ℕ) (b : B), x * ι t ^ n = ι b := by
  have u := (map_ne_zero_iff ι inj).2 h
  have e := IsLocalization.Away.lift_eq (S := Localization.Away t) t u.isUnit
  have i : Function.Injective (IsLocalization.Away.lift (S := Localization.Away t) t u.isUnit) :=
    (IsLocalization.lift_injective_iff _).2 fun x y => ⟨fun q => (e x).symm.trans ((congrArg _ q).trans (e y)), fun q => by rw [inj q]⟩
  generalize IsLocalization.Away.lift (S := Localization.Away t) t u.isUnit = j at e i
  refine ⟨j, i, e, fun x =>
    ⟨?_, fun ⟨n, b, q⟩ => ⟨algebraMap B _ b * IsLocalization.Away.invSelf t ^ n, mul_right_cancel₀ (pow_ne_zero n u) ?_⟩⟩⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨n, b, q⟩ := IsLocalization.Away.surj t x
    exact ⟨n, b, by rw [← e, ← e, ← q, map_mul, map_pow]⟩
  · rw [q, ← e t, ← map_pow, ← map_mul, mul_assoc, ← mul_pow, mul_comm _ (algebraMap B _ t), IsLocalization.Away.mul_invSelf,
      one_pow, mul_one, e]
omit [Finite σ] in
theorem extendModuli {P A : Type} [CommRing P] [CommRing A] {f : P →+* A} {h : A}
    (e : ((algebraMap A (Localization.Away h)).comp f).Etale) (p r : Ideal A) [hp : p.IsPrime] [hr : r.IsPrime] (l : p ≤ r)
    (n : h ∉ r) (k : ∀ a, f a ∈ r → f a ∈ p) : r = p := by
  letI := ((algebraMap A (Localization.Away h)).comp f).toAlgebra
  haveI : Algebra.Etale P (Localization.Away h) := RingHom.etale_algebraMap.1 e
  have d := (Ideal.disjoint_powers_iff_notMem h hr.isRadical).2 n
  have d' := (Ideal.disjoint_powers_iff_notMem h hp.isRadical).2 fun m => n (l m)
  haveI := IsLocalization.isPrime_of_isPrime_disjoint _ (Localization.Away h) r hr d
  haveI := IsLocalization.isPrime_of_isPrime_disjoint _ (Localization.Away h) p hp d'
  have u := IsLocalization.under_map_of_isPrime_disjoint _ (Localization.Away h) hr d
  have u' := IsLocalization.under_map_of_isPrime_disjoint _ (Localization.Away h) hp d'
  rw [← u, ← u', Algebra.QuasiFinite.eq_of_le_of_under_eq (R := P) _ _ (Ideal.map_mono l) (le_antisymm
    (Ideal.comap_mono (Ideal.map_mono l)) fun a m => u'.ge (k a (u.le m)))]

theorem exists_prime_inertia_lift {O A B : Type} [CommRing O] [CommRing A] [CommRing B] [IsDomain B] [CharZero A] [Algebra A B] [FaithfulSMul A B]
    [Algebra.IsIntegral A B] (f : O →+* A) (y : σ → A) (h π s : A) (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime]
    (e0 : ((algebraMap A (Localization.Away h)).comp (MvPolynomial.eval₂Hom f y)).Etale)
    (e1 : (Localization.awayMap (algebraMap A B) (π * h)).Etale) (e2 : (Localization.awayMap (algebraMap A B) (s * h)).Etale)
    (hPiNeZero3 : π ≠ 0) (s0 : s ≠ 0) (hq : algebraMap A B h ∉ q)
    (sat : ∀ (n k : ℕ) b, algebraMap A B π ^ n ∣ algebraMap A B s ^ k * b → algebraMap A B π ^ n ∣ b)
    (gen : p ≤ Ideal.span (f '' {c | algebraMap A B (f c) ∈ q})) (constantLift : ∀ c, algebraMap A B (f c) ∈ q → f c ∈ p) :
    ∃ r : Ideal B, r.IsPrime ∧ r.under A = p ∧ ∀ g : B ≃ₐ[A] B, (∀ b, g b - b ∈ q) → ∀ b, g b - b ∈ r := by
  let Ω := FractionRing B
  have ia := FaithfulSMul.algebraMap_injective A B
  have ib := IsFractionRing.injective B Ω
  haveI := ia.isDomain
  haveI := IsLocalization.isAlgebraic Ω (nonZeroDivisors B)
  haveI := Algebra.IsAlgebraic.trans A B Ω
  haveI := hEqOfFEq A Ω
  have h0 : h ≠ 0 := fun z => hq (by simp [z])
  have hScalarTower := IsScalarTower.algebraMap_apply A B Ω
  obtain ⟨j, -, hFirstCond, hSum⟩ := localization_properties (ι := algebraMap A Ω) (ib.comp ia) h0
  letI := ((algebraMap A (Localization.Away h)).comp (MvPolynomial.eval₂Hom f y)).toAlgebra
  haveI : Algebra.Etale (MvPolynomial σ O) (Localization.Away h) := RingHom.etale_algebraMap.1 e0
  obtain ⟨α, hAlpha, hAlphaSpec⟩ := exists_taylor_section_of_smooth (MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) fun i : σ => C (.X i) + X i)
    (RingHom.congr_fun (f := constantCoeff.comp _) (g := .id (MvPolynomial σ O))
      (MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by simp)) (Localization.Away h)
  obtain ⟨G, hGSpec, G2⟩ := exists_lift_mod_adic (Ideal.span (Set.range X)) (((map j).comp α).comp (algebraMap A _))
    (C : Ω →+* MvPowerSeries σ Ω) fun a => mem_span_X_of_constantCoeff_eq_zero (by simp [hAlphaSpec, hFirstCond])
  replace G2 : ∀ x, constantCoeff (G x) = x := fun x => by simpa [sub_eq_zero] using constant_coeff_zero_of_mem_span (G2 x)
  have hEtaleCoeffExists : ∀ t : A, t ≠ 0 → (Localization.awayMap (algebraMap A B) (t * h)).Etale → ∀ b m, ∃ (n : ℕ) (c : B),
      coeff m (G (algebraMap B Ω b)) * algebraMap A Ω (t * h) ^ n = algebraMap B Ω c := fun t t0 e b m => by
    obtain ⟨i, i0, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := localization_properties ib ((map_ne_zero_iff _ ia).2 (mul_ne_zero t0 h0))
    rw [hScalarTower, ← alpha_add_three_le_two_pow_I_two, ← one_le_I_two]
    refine restrictedStabilizer (etale_comp_of_awayMap e) i0 G G2 (fun a m => ?_) _ m
    obtain ⟨n, c, u⟩ := (hSum _).1 ⟨_, (congrArg (coeff m) (RingHom.congr_fun hGSpec a)).symm⟩
    refine (alpha_add_three_le_two_pow_I_two _).2 ⟨n, algebraMap A B (c * t ^ n), ?_⟩
    rw [RingHom.comp_apply, one_le_I_two, ← hScalarTower, ← hScalarTower, ← hScalarTower, map_mul, map_mul, ← u, map_pow, RingHom.comp_apply]; ring
  obtain ⟨i, i0, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := localization_properties ib ((map_ne_zero_iff _ ia).2 h0)
  obtain ⟨τ, hTauSpec⟩ := exists_power_series_factor i0 (G.comp (algebraMap B Ω)) fun b m => by
    obtain ⟨n, c, u⟩ := hEtaleCoeffExists π hPiNeZero3 e1 b m
    obtain ⟨k, d, v⟩ := hEtaleCoeffExists s s0 e2 b m
    obtain ⟨c', w⟩ := sat n k (algebraMap A B h ^ k * c) ⟨algebraMap A B h ^ n * d, ib (by
      simp only [map_mul, map_pow, ← hScalarTower, ← u, ← v]; ring)⟩
    refine (alpha_add_three_le_two_pow_I_two _).2 ⟨n + k, c', mul_left_cancel₀ (pow_ne_zero n ((map_ne_zero_iff (algebraMap A Ω) (ib.comp ia)).2 hPiNeZero3)) ?_⟩
    have := congrArg (algebraMap B Ω) w
    simp only [map_mul, map_pow, ← hScalarTower, ← u] at this
    rw [← this, ← hScalarTower, RingHom.comp_apply]; ring
  have hCoeffTau : ∀ b m, i (coeff m (τ b)) = coeff m (G (algebraMap B Ω b)) := fun b m => congrArg (coeff m) (RingHom.congr_fun hTauSpec b)
  let ρ := (algebraMap _ (FractionRing (B ⧸ q))).comp (Ideal.Quotient.mk q)
  have hRhoZeroIff : ∀ b, ρ b = 0 ↔ b ∈ q := fun b =>
    (map_eq_zero_iff _ (IsFractionRing.injective (B ⧸ q) _)).trans Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨ψ, hPsiAlgebraMap⟩ : ∃ ψ : Localization.Away (algebraMap A B h) →+* _, ∀ b, ψ (algebraMap B _ b) = ρ b :=
    ⟨_, IsLocalization.Away.lift_eq _ (Ne.isUnit (mt (hRhoZeroIff _).1 hq))⟩
  have im : Function.Injective (map (σ := σ) i) := fun f f' q => MvPowerSeries.ext fun m => i0 (congrArg (coeff m) q)
  have ev : (((map ψ).comp τ).comp (algebraMap A B)).comp (MvPolynomial.eval₂Hom f y) = MvPolynomial.eval₂Hom
      (C.comp (ρ.comp ((algebraMap A B).comp f))) fun k => C (ρ (algebraMap A B (y k))) + X k := by
    have k := fun a => (RingHom.congr_fun hTauSpec _).trans ((congrArg G (hScalarTower _).symm).trans ((RingHom.congr_fun hGSpec
      (MvPolynomial.eval₂Hom f y a)).trans (congrArg (map j) (RingHom.congr_fun hAlpha a))))
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun c => ?_
    · have : τ (algebraMap A B (f c)) = C (algebraMap B _ (algebraMap A B (f c))) := im (by
        simpa [RingHom.algebraMap_toAlgebra, hFirstCond, one_le_I_two, hScalarTower] using k (.C c))
      simp [this, hPsiAlgebraMap]
    · have : τ (algebraMap A B (y c)) = C (algebraMap B _ (algebraMap A B (y c))) + X c := im (by
        simpa [RingHom.algebraMap_toAlgebra, hFirstCond, one_le_I_two, hScalarTower] using k (.X c))
      simp [this, hPsiAlgebraMap]
  haveI := NoZeroDivisors.to_isDomain (MvPowerSeries σ (FractionRing (B ⧸ q)))
  haveI := RingHom.ker_isPrime ((map ψ).comp τ)
  refine ⟨RingHom.ker ((map ψ).comp τ), inferInstance, extendModuli e0 _ _ (gen.trans (Ideal.span_le.2 ?_)) (fun z => hq ((hRhoZeroIff _).1 ?_))
    fun a z => ?_, fun g k b => MvPowerSeries.ext fun m => ?_⟩
  · rintro _ ⟨c, z, rfl⟩
    simpa [(hRhoZeroIff _).2 z] using RingHom.congr_fun ev (.C c)
  · rw [← hPsiAlgebraMap, ← i0 ((hCoeffTau _ 0).trans ((G2 _).trans (one_le_I_two _).symm))]
    exact congrArg (coeff 0) (show map ψ (τ _) = 0 from z)
  · rw [a.as_sum, map_sum]
    refine sum_mem fun m _ => ?_
    rw [MvPolynomial.eval₂Hom_monomial]
    exact p.mul_mem_right _ (constantLift _ ((hRhoZeroIff _).1 (coeff_vanish_of_shift_eval_zero _ _ ((RingHom.congr_fun ev a).symm.trans z) m)))
  · let g' := (IsFractionRing.ringEquivOfRingEquiv (K := Ω) (L := Ω) g.toRingEquiv).toRingHom
    have g1 : ∀ b, g' (algebraMap B Ω b) = algebraMap B Ω (g b) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _
    have g2 : g'.comp (algebraMap A Ω) = algebraMap A Ω := RingHom.ext fun a => by rw [RingHom.comp_apply, hScalarTower, g1, g.commutes]
    have hCompJ : g'.comp j = j := IsLocalization.ringHom_ext (.powers h) (RingHom.ext fun a => by
      simp only [RingHom.comp_apply, hFirstCond]; exact RingHom.congr_fun g2 a)
    have e := hom_eq_of_unramified_close (A := A) (Ideal.span (Set.range X)) (G.comp g') ((map g').comp G) (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, g2, hGSpec, ← RingHom.comp_assoc, ← RingHom.comp_assoc, ← map_comp, hCompJ]) fun x =>
        mem_span_X_of_constantCoeff_eq_zero (by simp [G2])
    obtain ⟨n, c, u⟩ := IsLocalization.Away.surj (algebraMap A B h) (coeff m (τ b))
    have u' : coeff m (τ (g b)) * algebraMap B _ (algebraMap A B h) ^ n = algebraMap B _ (g c) := i0 (by
      have := congrArg (fun x => g' (i x)) u
      simp only [map_mul, map_pow, one_le_I_two, hCoeffTau, g1, g.commutes] at this ⊢
      rw [← this, ← g1]
      exact congrArg (fun x => coeff m x * _) (RingHom.congr_fun e _))
    refine mul_right_cancel₀ (pow_ne_zero n (mt (hRhoZeroIff _).1 hq)) ?_
    rw [RingHom.comp_apply, coeff_map, map_zero, zero_mul, ← hPsiAlgebraMap, ← map_pow, ← map_mul, map_sub, map_sub, sub_mul, u, u', ← map_sub, hPsiAlgebraMap]
    exact (hRhoZeroIff _).2 (k c)

end PureShimura2.AsympMonotone.T
