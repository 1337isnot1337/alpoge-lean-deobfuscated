/- Reading edition
Shows cyclotomic integers are integral and lie in suitable field ranges, transports
divisibility and root conditions along embeddings, and assembles a local vanishing order
lower bound at primes above congruence places.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.T.TorsionInertiaAndLocalOrderBounds
public import P.Consequences.A.ApproximationOrderAndLeadingRoot
public import P.Consequences.G.GaloisConjugatesOfModularPolynomials
public import P.Consequences.W.WeightedOrderBoundForLeadingRoots
public import P.Consequences.S.SpecializedPolynomialRootLogBound
public import P.Consequences.V.VanishingOrderRamificationEstimate
public import P.Consequences.N.NormalizedValuationsInNumberFieldTowers
public import P.Consequences.F.FourthRootFloorMargin

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma cyclotomic_isIntegral2 {p : ℕ} [Fact p.Prime] {z : ℂ}
    (hz : z ∈ cyclotomicIntegers p) : IsIntegral ℤ z := by
  have hζ : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
    exact isIntegral_one
  have hle : cyclotomicIntegers p ≤ (integralClosure ℤ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hz

private lemma cyclotomicIntegers_mem_fieldRange {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (κ' : K →+* ℂ) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ∀ x ∈ cyclotomicIntegers p, x ∈ κ'.fieldRange := by
  have h1 : IsPrimitiveRoot (κ' ζ) p := hζ.map_of_injective κ'.injective
  have hCharPow : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := h1.eq_pow_of_pow_eq_one hCharPow
  have hle : cyclotomicIntegers p ≤ κ'.fieldRange.toSubring := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    show z ∈ κ'.fieldRange
    exact RingHom.mem_fieldRange.2 ⟨ζ ^ i, by rw [map_pow, hi, hz]⟩
  exact fun x hx => hle hx

private lemma divisibility_and_root_map {R' K E : Type*} [CommRing R'] [Field K] [Field E] (σ : K →+* E)
    (f : R' →+* K) (Q : Polynomial (MvPolynomial (Fin 2) R')) (x₀ x₁ y : K) (e : ℕ)
    (hDividesPower : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (specializeFirstVariable f Q x₀).coeff i)
    (hy : (normalizedSpecialization2 (specializeFirstVariable f Q x₀) x₁ e).IsRoot y) :
    (∀ i, (X - C (σ x₁)) ^ ((Q.natDegree - i) * e) ∣ (specializeFirstVariable (σ.comp f) Q (σ x₀)).coeff i) ∧
      (normalizedSpecialization2 (specializeFirstVariable (σ.comp f) Q (σ x₀)) (σ x₁) e).IsRoot (σ y) := by
  have hMapEq : (specializeFirstVariable f Q x₀).map (mapRingHom σ) = specializeFirstVariable (σ.comp f) Q (σ x₀) := by
    unfold specializeFirstVariable
    rw [Polynomial.map_map]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · fin_cases i <;> simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [← hMapEq, Polynomial.coeff_map]
    simpa using map_dvd (mapRingHom σ) (hDividesPower i)
  · rw [← hMapEq, ← map_normalized_specialization]
    exact hy.map

private lemma fourth_root_bound_le_floor_sub_error {p N e E : ℕ} (hp : 10 ^ 40 ≤ p) (he : e ≤ 10 ^ 8 * N) {g : ℝ} (hg : 0 < g) :
    ((2 * N : ℕ) : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * (g * E)) ≤
      (E : ℝ) * ⌈g⌉₊ * ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
  have h4 := fourth_root_quarter_le_floor_margin hp
  have hN : (0 : ℝ) ≤ N := by positivity
  have hEBound : (e : ℝ) ≤ 10 ^ 8 * N := by exact_mod_cast he
  have hX : (N : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 4) ≤
      (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hN]
  have hg' : g ≤ ⌈g⌉₊ := Nat.le_ceil g
  calc ((2 * N : ℕ) : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * (g * E))
        = E * g * (N * ((p : ℝ) ^ (1 / 4 : ℝ) / 4)) := by push_cast; ring
    _ ≤ E * ⌈g⌉₊ * (N * ((p : ℝ) ^ (1 / 4 : ℝ) / 4)) := by gcongr
    _ ≤ _ := by gcongr

theorem local_order_lower_bound_assembly {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [Field M'] [NumberField M']
    [Algebra M M'] [Algebra L M'] [IsScalarTower L M M'] (ι : L →+* ℂ) {p : ℕ} [Fact p.Prime]
    (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = modularJ (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = frickeFunction k p v (τ i))
    {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p)
    (hComp41 : κ.comp (algebraMap L M) = ι) {W : WeierstrassCurve L} (hΔ : W.Δ ≠ 0)
    (P : CompatibleTorsionBasis L M W p κ ζ) (hJEq11 : jInv2 W = j 0) (γ₀ : SL(2, ℤ)) (hDetNe65 : P.τ = γ₀ • τ 0)
    (κ' : M' →+* ℂ) (hκ' : κ'.comp (algebraMap M M') = κ)
    (hModular6 : ∀ c : ℕ, c = 0 ∨ c = 1728 → ContainsEllipticModularValues κ'.fieldRange p c)
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1))
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H (τ 1))
    (hLocalForm2 : ∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
      R ψ (τ 0) (ofComplex z) = (modularJ (ofComplex z) - modularJ (τ 1)) ^ e * H z)
    (heLe4 : e ≤ A / p) (ρ : M') (hρ : κ' ρ = H (τ 1)) (hRhoNonneg22 : ρ ≠ 0)
    (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ)
    (hDataZ : ∀ w ∈ Z, projectiveVanishingOrder w (6 * p : L) = 0 ∧ 0 ≤ projectiveVanishingOrder w (j 0) ∧ 0 < g w ∧ g w ≤ projectiveVanishingOrder w (j 0 - j 1) ∧
             (∀ c : L, c = 0 ∨ c = 1728 → 0 < projectiveVanishingOrder w (j 0 - c) → g w ≤ projectiveVanishingOrder w (j 0 - c)) ∧
             ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
               ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) :
    (∀ w' : HeightOneSpectrum (𝓞 M'), LocalOrderLowerBound p A (2 * N) ρ
      (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) w'
      ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * ∑ w ∈ Z,
        if LiesAbovePrime2 w' w then g w * relativeRamificationIndex (F := L) w' else 0)) ∧
    ∀ σ : M' →+* ℂ, log ‖σ ρ‖ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) *
      (log⁺ ‖σ (algebraMap L M' (j 0))‖ + log⁺ ‖σ (algebraMap L M' (j 1))‖ + log p ^ 3) := by
  have hι : ∀ x : L, κ' (algebraMap L M' x) = ι x := fun x => by
    rw [IsScalarTower.algebraMap_apply L M M']
    exact (RingHom.congr_fun hκ' _).trans (RingHom.congr_fun hComp41 x)
  have hE : ∀ x ∈ cyclotomicIntegers p, x ∈ κ'.fieldRange :=
    cyclotomicIntegers_mem_fieldRange κ' (hζ.map_of_injective (algebraMap M M').injective)
  have hcoe : ∀ y : M', ((κ'.rangeRestrictFieldEquiv y : κ'.fieldRange) : ℂ) = κ' y := fun y =>
    RingHom.rangeRestrictFieldEquiv_apply_coe κ' y
  obtain ⟨Q, hQ, hQSpec, hφ⟩ := ModularExpansionData.exists_monic_galois_polynomial hR
  obtain ⟨φ₀, -, hφ₀, hPhi0Spec⟩ := hφ (RingEquiv.refl _)
  have hfac : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (cyclotomicIntegers p).subtype
      ![modularJ z₁, modularJ z₂]) = ∏ ψ ∈ Finset.univ.filter
        (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t), (X - C (R ψ z₁ z₂)) := by
    intro z₁ z₂
    have h := hPhi0Spec z₁ z₂
    rw [RingEquiv.toRingHom_refl, RingHom.comp_id] at h
    simpa only [hφ₀ rfl] using h
  have hj0 : modularJ (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (map_ne_zero ι).2 (hτ 1).2.1
  have hJNe1728 : modularJ (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1]
    intro h
    apply (hτ 1).2.2.1
    apply ι.injective
    rw [h, map_ofNat]
  have hx : ∀ i, ((κ'.rangeRestrictFieldEquiv (algebraMap L M' (j i)) : κ'.fieldRange) : ℂ) =
      modularJ (τ i) := fun i => by rw [hcoe, hι, (hτ i).1]
  have hMemRange : H (τ 1) ∈ κ'.fieldRange := by
    rw [← hρ]
    exact RingHom.mem_fieldRange.2 ⟨ρ, rfl⟩
  have hRangeEq : (⟨H (τ 1), hMemRange⟩ : κ'.fieldRange) = κ'.rangeRestrictFieldEquiv ρ :=
    Subtype.ext ((hcoe ρ).trans hρ).symm
  obtain ⟨hDividesPower, hSpec⟩ := coeff_dvd_and_leading_value_is_root hR Q hQ hfac ψ hψ (τ 0) (τ 1) hj0 hJNe1728 e hle
    H hH.continuousAt hLocalForm2 κ'.fieldRange hE _ _ (hx 0) (hx 1) hMemRange
  rw [hRangeEq] at hSpec
  have hsymm : ∀ y : M', κ'.rangeRestrictFieldEquiv.symm.toRingHom
      (κ'.rangeRestrictFieldEquiv y) = y := fun y => κ'.rangeRestrictFieldEquiv.symm_apply_apply y
  refine ⟨fun w' => ?_, fun σ => ?_⟩
  · obtain ⟨hRingHom, hRingHomSpec⟩ := divisibility_and_root_map κ'.rangeRestrictFieldEquiv.symm.toRingHom
      (cyclotomicToSubfield p κ'.fieldRange hE) Q _ _ _ e hDividesPower hSpec
    rw [hsymm, hsymm] at hRingHom
    rw [hsymm, hsymm, hsymm] at hRingHomSpec
    have hθ : ∀ x, IsIntegral ℤ ((κ'.rangeRestrictFieldEquiv.symm.toRingHom.comp
        (cyclotomicToSubfield p κ'.fieldRange hE)) x) := fun x => by
      rw [← isIntegral_algHom_iff κ'.toIntAlgHom κ'.injective]
      have h : κ'.toIntAlgHom ((κ'.rangeRestrictFieldEquiv.symm.toRingHom.comp
          (cyclotomicToSubfield p κ'.fieldRange hE)) x) = (x : ℂ) := by
        show κ' (κ'.rangeRestrictFieldEquiv.symm (cyclotomicToSubfield p κ'.fieldRange hE x)) = (x : ℂ)
        rw [RingHom.rangeRestrictFieldEquiv_apply_symm_apply]
        rfl
      rw [h]
      exact cyclotomic_isIntegral2 x.2
    have hbase := weighted_orders_le_leading_root_order w' _ hθ Q hQ A p hQSpec _ _ e hRingHom ρ
      hRingHomSpec
    unfold LocalOrderLowerBound
    by_cases hex : ∃ w ∈ Z, LiesAbovePrime2 w' w
    · obtain ⟨w, hW, hw'⟩ := hex
      have hsum : (∑ v ∈ Z, if LiesAbovePrime2 w' v then g v * (relativeRamificationIndex (F := L) w' : ℝ)
          else 0) = g w * relativeRamificationIndex (F := L) w' := by
        rw [Finset.sum_eq_single w]
        · simp [hw']
        · intro v _ hvw
          have hWitness : ¬ LiesAbovePrime2 w' v := fun hWitness => hvw (HeightOneSpectrum.ext (hWitness.symm.trans hw'))
          simp [hWitness]
        · intro h
          exact absurd hW h
      let w'' : HeightOneSpectrum (𝓞 M) := HeightOneSpectrum.under (𝓞 M) w'
      have h₁ : LiesAbovePrime2 w' w'' := rfl
      have h₂ : LiesAbovePrime2 w'' w := by
        show Ideal.comap _ (Ideal.comap _ _) = w.asIdeal
        rw [← hw', Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
      have hloc := relative_ramification_bound ι hp τ j ξ hτ hζ hComp41 hΔ P hJEq11 γ₀ hDetNe65 κ' hκ' hModular6 hR ψ hψ e
        hle H hH hLocalForm2 ρ hρ hRhoNonneg22 w w'' w' h₁ h₂ (g w) (hDataZ w hW)
      have he : e ≤ 10 ^ 8 * N := heLe4.trans (Nat.div_le_of_le_mul (by
        calc A ≤ 10 ^ 8 * p * N := hR.pole
          _ = p * (10 ^ 8 * N) := by ring))
      have hAux := fourth_root_bound_le_floor_sub_error (E := relativeRamificationIndex (F := M) w' * relativeRamificationIndex (F := L) w'')
        hp he (hDataZ w hW).2.2.1
      have hpb : weightedNegativeJOrders p A w' (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) ≤ 0 := by
        unfold weightedNegativeJOrders
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (add_nonpos (min_le_left _ _) (min_le_left _ _))
      rw [hsum, relative_ramification_index_tower w w'' w' h₁ h₂]
      linarith
    · have hsum : (∑ v ∈ Z, if LiesAbovePrime2 w' v then g v * (relativeRamificationIndex (F := L) w' : ℝ)
          else 0) = 0 :=
        Finset.sum_eq_zero fun v hWitness => by
          simp [show ¬ LiesAbovePrime2 w' v from fun h => hex ⟨v, hWitness, h⟩]
      rw [hsum, mul_zero, mul_zero, add_zero]
      exact hbase
  · have h := log_norm_specialized_root_le hp hR Q hQ
      (fun σ' => by
        obtain ⟨φ', h1, -, h3⟩ := hφ σ'
        exact ⟨φ', h1, h3⟩) κ'.fieldRange hE _ _ _ e hDividesPower hSpec
      (σ.comp κ'.rangeRestrictFieldEquiv.symm.toRingHom)
    simpa only [RingHom.comp_apply, hsymm] using h

end ArithmeticResults.DegreeTheory
