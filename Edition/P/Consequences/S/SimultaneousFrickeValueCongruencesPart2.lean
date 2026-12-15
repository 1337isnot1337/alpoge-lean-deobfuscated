/- Reading edition
Uses orbit polynomial congruences to find a single modular transformation matching all
scaled analytic Fricke values with their algebraic counterparts modulo a prime under the
stated hypotheses.
-/

module
public import P.Consequences.F.FrickeValuesFromScaledPeriodLatticesPart2
public import P.Consequences.J.JFunctionMatchesCurveInvariantPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private noncomputable def orbitPolynomial {M ι : Type} [CommRing M] [Fintype ι] (E : Finset (Equiv.Perm ι))
    (z : ι → M) : MvPolynomial (Option ι) M :=
  ∏ σ ∈ E, (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (z (σ a)))

private theorem map_orbit_polynomial3 {M M' ι : Type} [CommRing M] [CommRing M'] [Fintype ι] (f : M →+* M')
    (E : Finset (Equiv.Perm ι)) (z : ι → M) :
    MvPolynomial.map f (orbitPolynomial E z) = orbitPolynomial E (fun a => f (z a)) := by
  simp [orbitPolynomial, map_prod, map_sub, map_sum, map_mul]

private theorem valuation_le_one_of_orbit_coeff {M ι Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype ι] [DecidableEq ι] (v : Valuation M Γ₀) (E : Finset (Equiv.Perm ι)) (hE : 1 ∈ E)
    (z : ι → M) (hz : ∀ m, v ((orbitPolynomial E z).coeff m) ≤ 1) (a : ι) : v (z a) ≤ 1 := by
  let s : Option ι → Polynomial M := fun o => Option.elim o Polynomial.X (fun b => if b = a then 1 else 0)
  have hQ : MvPolynomial.aeval s (orbitPolynomial E z) = ∏ σ ∈ E, (Polynomial.X - Polynomial.C (z (σ a))) := by
    simp [s, orbitPolynomial, map_prod, Finset.sum_ite_eq']
  have hlift : MvPolynomial.aeval s (orbitPolynomial E z) ∈ Polynomial.lifts (algebraMap v.integer M) := by
    rw [(orbitPolynomial E z).as_sum, map_sum]
    refine Subsemiring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.aeval_monomial]
    refine Subsemiring.mul_mem _ ?_ ?_
    · have h := Polynomial.C_mem_lifts (algebraMap v.integer M) ⟨_, hz m⟩
      exact h
    · refine Subsemiring.prod_mem _ fun o _ => Subsemiring.pow_mem _ ?_ _
      cases o with
      | none => exact Polynomial.X_mem_lifts _
      | some b =>
        by_cases hb : b = a
        · simp [s, hb]
        · simp [s, hb]
  have hMon : (MvPolynomial.aeval s (orbitPolynomial E z)).Monic := by
    rw [hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun σ _ => Polynomial.monic_X_sub_C _
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hMon
  have hint : IsIntegral v.integer (z a) := by
    refine ⟨q, hqm, ?_⟩
    rw [Polynomial.eval₂_eq_eval_map, hq, hQ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hE (by simp)
  exact (Valuation.integer.integers v).mem_of_integral hint

private theorem exists_perm_of_orbit_coeff_congr {M ι Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    [Fintype ι] [DecidableEq ι] (v : Valuation M Γ₀) (E : Finset (Equiv.Perm ι)) (hE : 1 ∈ E)
    (x y : ι → M) (hx : ∀ a, v (x a) ≤ 1) (hy : ∀ a, v (y a) ≤ 1)
    (hxy : ∀ m, v ((orbitPolynomial E x).coeff m - (orbitPolynomial E y).coeff m) < 1) :
    ∃ σ ∈ E, ∀ a, v (x a - y (σ a)) < 1 := by
  let O := v.valuationSubring
  have hlt : ∀ c : O, c ∈ IsLocalRing.maximalIdeal O ↔ v c < 1 := fun c => by
    rw [ValuationSubring.valuation_lt_one_iff]
    exact (v.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one).symm
  let x' : ι → O := fun a => ⟨x a, hx a⟩
  let y' : ι → O := fun a => ⟨y a, hy a⟩
  let r := IsLocalRing.residue O
  have hr : MvPolynomial.map r (orbitPolynomial E x') = MvPolynomial.map r (orbitPolynomial E y') := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    refine Ideal.Quotient.eq.2 ((hlt _).2 ?_)
    have h1 := congrArg (fun P : MvPolynomial (Option ι) M => P.coeff m) (map_orbit_polynomial3 O.subtype E x')
    have h2 := congrArg (fun P : MvPolynomial (Option ι) M => P.coeff m) (map_orbit_polynomial3 O.subtype E y')
    rw [MvPolynomial.coeff_map] at h1 h2
    have h := hxy m
    simp only [x', y', ValuationSubring.coe_subtype] at h1 h2
    rw [← h1, ← h2] at h
    simpa using h
  let θ := MvPolynomial.aeval (R := IsLocalRing.ResidueField O) (fun o : Option ι =>
    Option.elim o (∑ a, MvPolynomial.X (some a) * MvPolynomial.C (r (x' a))) (fun a => MvPolynomial.X (some a)))
  have h0 : θ (MvPolynomial.map r (orbitPolynomial E x')) = 0 := by
    rw [map_orbit_polynomial3, orbitPolynomial, map_prod]
    exact Finset.prod_eq_zero hE (by simp [θ])
  have h1 := congrArg θ hr
  rw [h0, map_orbit_polynomial3, orbitPolynomial, map_prod, eq_comm, Finset.prod_eq_zero_iff] at h1
  obtain ⟨σ, hσ, hz⟩ := h1
  refine ⟨σ, hσ, fun a => ?_⟩
  have hc := congrArg (fun P : MvPolynomial (Option ι) (IsLocalRing.ResidueField O) => P.coeff (Finsupp.single (some a) 1)) hz
  simp [θ, MvPolynomial.coeff_X_mul'] at hc
  have : x' a - y' (σ a) ∈ IsLocalRing.maximalIdeal O := Ideal.Quotient.eq.1 (sub_eq_zero.1 hc)
  simpa using (hlt _).1 this

@[instance_reducible]
private noncomputable def frickeIndexAction (p : ℕ) : MulAction SL(2, ℤ) (Fin 3 × (Fin 2 → ZMod p)) where
  smul g b := (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec b.2)
  one_smul b := by
    show (b.1, ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b.2) = b
    simp
  mul_smul g h b := by
    show (b.1, ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b.2) =
      (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b.2))
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (fun N => (b.1, N *ᵥ b.2)) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private theorem mulVec_map_ne_zero2 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have hDetAux4 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hDetAux4, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private noncomputable def scaledFrickeFamily (p : ℕ) (b : Fin 3 × (Fin 2 → ZMod p)) (τ : ℍ) : ℂ :=
  if b.2 = 0 then 0 else frickeScale b.1 p * frickeFunction b.1 p b.2 τ

private theorem exists_cyclotomic_qExpansion (hE : frickeIntegralExpansion) (p : ℕ) [Fact p.Prime]
    (b : Fin 3 × (Fin 2 → ZMod p)) :
    ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomicIntegers p) ∧ HasShiftedQExpansion p p (scaledFrickeFamily p b) β := by
  by_cases h : b.2 = 0
  · refine ⟨0, fun n => zero_mem _, ?_⟩
    have hf : scaledFrickeFamily p b = fun _ => 0 := funext fun τ => by simp [scaledFrickeFamily, h]
    rw [hf]
    exact ⟨mdifferentiable_const, fun τ => by simp⟩
  · obtain ⟨β, hβ, hf⟩ := hE b.1 p b.2 h
    refine ⟨β, hβ, ?_⟩
    have hf' : scaledFrickeFamily p b = fun τ => (frickeScale b.1 p : ℂ) * frickeFunction b.1 p b.2 τ :=
      funext fun τ => by simp [scaledFrickeFamily, h]
    rwa [hf']

private theorem scaled_fricke_smul (hL : frickeInvariance) (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ))
    (b : Fin 3 × (Fin 2 → ZMod p)) (τ : ℍ) :
    scaledFrickeFamily p (b.1, (g.1.map ((↑) : ℤ → ZMod p)).mulVec b.2) (g • τ) = scaledFrickeFamily p b τ := by
  by_cases h : b.2 = 0
  · simp [scaledFrickeFamily, h]
  · simp only [scaledFrickeFamily, h, mulVec_map_ne_zero2 g h, ite_false]
    rw [hL b.1 p g b.2 τ]

private theorem exists_integral_lift_of_mem_cyclotomic {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = rootOfUnity p)
    {c : ℂ} (hc : c ∈ cyclotomicIntegers p) : ∃ m : M, v m ≤ 1 ∧ ιM m = c := by
  obtain ⟨z, hz⟩ := hζ
  have hp : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hRoot5 : rootOfUnity p ^ p = 1 := by
    rw [rootOfUnity, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hFAux6 : z ^ p = 1 := ιM.injective (by rw [map_pow, hz, hRoot5, map_one])
  have hValNe : v z ≤ 1 := (pow_le_one_iff hp).1 (by rw [← map_pow, hFAux6, map_one])
  refine Subring.closure_induction (p := fun c _ => ∃ m : M, v m ≤ 1 ∧ ιM m = c) ?_ ?_ ?_ ?_ ?_ ?_ hc
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact ⟨z, hValNe, hz.trans hx.symm⟩
  · exact ⟨0, by simp, map_zero ιM⟩
  · exact ⟨1, by simp, map_one ιM⟩
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, v.map_add_le ha hb, map_add ιM a b⟩
  · rintro x - ⟨a, ha, rfl⟩
    exact ⟨-a, by rwa [Valuation.map_neg], map_neg ιM a⟩
  · rintro x y - - ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact mul_le_one' ha hb, map_mul ιM a b⟩

private theorem exists_integral_cyclotomic_coeff_lift {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hζ : ∃ z : M, ιM z = rootOfUnity p)
    (c : Polynomial (cyclotomicIntegers p)) : ∃ d : ℕ → M, (∀ i, v (d i) ≤ 1) ∧ ∀ t : M,
      ιM (∑ i ∈ c.support, d i * t ^ i) = Polynomial.eval₂ (cyclotomicIntegers p).subtype (ιM t) c := by
  choose d hBasicBound hDistLe5 using fun i => exists_integral_lift_of_mem_cyclotomic v ιM p hζ (c.coeff i).2
  refine ⟨d, hBasicBound, fun t => ?_⟩
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, hDistLe5]
  rfl

private theorem valuation_sum_mul_pow_le_one {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (s : Finset ℕ) (d : ℕ → M) (hd : ∀ i, v (d i) ≤ 1) {a : M} (ha : v a ≤ 1) :
    v (∑ i ∈ s, d i * a ^ i) ≤ 1 :=
  v.map_sum_le fun i _ => by rw [map_mul, map_pow]; exact mul_le_one' (hd i) (pow_le_one' ha i)

private theorem nonarch_sum_sub_lt_one {M Γ₀ : Type} [Field M] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation M Γ₀) (s : Finset ℕ) (d : ℕ → M) (hd : ∀ i, v (d i) ≤ 1) {a b : M}
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hab : v (a - b) < 1) :
    v (∑ i ∈ s, d i * a ^ i - ∑ i ∈ s, d i * b ^ i) < 1 := by
  rw [← Finset.sum_sub_distrib]
  refine v.map_sum_lt one_ne_zero fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  refine mul_lt_of_le_one_of_lt (hd i) (mul_lt_of_le_one_of_lt ?_ hab)
  refine v.map_sum_le fun k _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

open Classical in
theorem exists_smul_scaled_fricke_congr (hT : KroneckerFrickeInputs) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, IsCompatiblePeriodPair (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0) (l : ℕ) (hl : l.Prime) (hLogBound10 : 5 ≤ l) (hLogHeight2 : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (hCardLt : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = rootOfUnity p)
    (hExpFactor : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → IsMobiusTransform A τ₀ τ₀ →
      ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M, ιM x = frickeScale k p * frickeFunction k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) (hjValLeOne : q.valuation K (jInv2 W) ≤ 1) (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A.det = l) (hATau : IsMobiusTransform A τ₀ τ₀) (j₀ : M) (hjZero : ιM j₀ = modularJ τ₀)
    (hApprox2 : w'.valuation M (algebraMap L M (algebraMap K L (jInv2 W)) - j₀) < 1) :
    ∃ g : SL(2, ℤ), ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = frickeScale k p * frickeFunction k p v (g • τ₀) ∧
      w'.valuation M (algebraMap L M (algebraicFrickeValue k p W (e v)) - x) < 1 := by
  classical
  obtain ⟨Λ, hΛ, hLambdaSpec7, -⟩ := id hτ
  set V := w'.valuation M
  set isAction_left := algebraMap L M (algebraMap K L (jInv2 W)) with hValMap3
  have hIotaJ : ιM isAction_left = modularJ τ := by
    have h1 : ιM isAction_left = ι (algebraMap K L (jInv2 W)) := RingHom.congr_fun hCardLt _
    have hDeltaAux : (W.map (ι.comp (algebraMap K L))).Δ ≠ 0 := by
      rw [WeierstrassCurve.map_Δ]
      exact (map_ne_zero _).2 hΔ
    rw [h1, jFunction_eq_jInvariant_of_ratio hT.latticeJ _ hDeltaAux Λ hΛ τ hLambdaSpec7]
    simp [jInv2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have hPowLeRight : V isAction_left ≤ 1 := by
    have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
    have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
    rw [hValMap3, ← HeightOneSpectrum.valuation_liesOver M w w',
      ← HeightOneSpectrum.valuation_liesOver L q w]
    exact pow_le_one' (pow_le_one' hjValLeOne _) _
  have hj0 : V j₀ ≤ 1 := by
    rw [show j₀ = isAction_left - (isAction_left - j₀) by ring]
    exact V.map_sub_le hPowLeRight hApprox2.le
  let _ := frickeIndexAction p
  obtain ⟨H, hH⟩ := hT.symmetric (cyclotomicIntegers p) (Fin 3 × (Fin 2 → ZMod p)) p p (scaledFrickeFamily p)
    (Fact.out : p.Prime).pos (exists_cyclotomic_qExpansion hT.frickeExpansion p)
    (fun g b τ => scaled_fricke_smul hT.frickeInvariant p g b τ)
  set E := Finset.univ.filter
    (fun σ : Equiv.Perm (Fin 3 × (Fin 2 → ZMod p)) => ∃ g : SL(2, ℤ), ∀ a, g • a = σ a) with hEEq
  have hOneMem : 1 ∈ E := Finset.mem_filter.2 ⟨Finset.mem_univ _, 1, fun a => one_smul _ a⟩
  let outsidePoint : Fin 3 × (Fin 2 → ZMod p) → M := fun b =>
    if b.2 = 0 then 0 else algebraMap L M (algebraicFrickeValue b.1 p W (e b.2))
  have hxv : ∀ b, ιM (outsidePoint b) = scaledFrickeFamily p b τ := by
    intro b
    by_cases h : b.2 = 0
    · simp [outsidePoint, scaledFrickeFamily, h]
    · simp only [outsidePoint, scaledFrickeFamily, h, ite_false]
      rw [← map_algebraicFrickeValue ι p W e he τ hτ hΔ b.1 b.2 h]
      exact RingHom.congr_fun hCardLt _
  have hy : ∀ b : Fin 3 × (Fin 2 → ZMod p), ∃ y : M, ιM y = scaledFrickeFamily p b τ₀ := by
    intro b
    by_cases h : b.2 = 0
    · exact ⟨0, by simp [scaledFrickeFamily, h]⟩
    · obtain ⟨y, hy⟩ := hExpFactor τ₀ A hA hATau b.1 b.2 h
      exact ⟨y, by simp [scaledFrickeFamily, h, hy]⟩
  choose conicParam hyv using hy
  have hPMap2 : ∀ (z : Fin 3 × (Fin 2 → ZMod p) → M) (t : ℍ), (∀ b, ιM (z b) = scaledFrickeFamily p b t) →
      MvPolynomial.map ιM (orbitPolynomial E z) =
        MvPolynomial.map (Polynomial.eval₂RingHom (cyclotomicIntegers p).subtype (modularJ t)) H := by
    intro z t hz
    rw [map_orbit_polynomial3]
    simp only [hz, orbitPolynomial]
    convert hH t
  have hcoeff : ∀ m, ∃ d : ℕ → M, (∀ i, V (d i) ≤ 1) ∧
      (orbitPolynomial E outsidePoint).coeff m = ∑ i ∈ (H.coeff m).support, d i * isAction_left ^ i ∧
      (orbitPolynomial E conicParam).coeff m = ∑ i ∈ (H.coeff m).support, d i * j₀ ^ i := by
    intro m
    obtain ⟨d, hd, hdt⟩ := exists_integral_cyclotomic_coeff_lift V ιM p hζ (H.coeff m)
    refine ⟨d, hd, ιM.injective ?_, ιM.injective ?_⟩
    · rw [hdt, hIotaJ, ← MvPolynomial.coeff_map, hPMap2 outsidePoint τ hxv, MvPolynomial.coeff_map]
      rfl
    · rw [hdt, hjZero, ← MvPolynomial.coeff_map, hPMap2 conicParam τ₀ hyv, MvPolynomial.coeff_map]
      rfl
  have hIntegral := valuation_le_one_of_orbit_coeff V E hOneMem outsidePoint fun m => by
    obtain ⟨d, hd, h1, -⟩ := hcoeff m
    rw [h1]
    exact valuation_sum_mul_pow_le_one V _ d hd hPowLeRight
  have hyIntegral := valuation_le_one_of_orbit_coeff V E hOneMem conicParam fun m => by
    obtain ⟨d, hd, -, h2⟩ := hcoeff m
    rw [h2]
    exact valuation_sum_mul_pow_le_one V _ d hd hj0
  obtain ⟨σ, hσ, hSigmaSpec17⟩ := exists_perm_of_orbit_coeff_congr V E hOneMem outsidePoint conicParam hIntegral hyIntegral fun m => by
    obtain ⟨d, hd, h1, h2⟩ := hcoeff m
    rw [h1, h2]
    exact nonarch_sum_sub_lt_one V _ d hd hPowLeRight hj0 hApprox2
  obtain ⟨g, hg⟩ := (Finset.mem_filter.1 hσ).2
  refine ⟨g⁻¹, fun k v hWitness => ⟨conicParam (σ (k, v)), ?_, ?_⟩⟩
  · rw [hyv, ← hg, ← scaled_fricke_smul hT.frickeInvariant p g⁻¹ (g • (k, v)) τ₀]
    have h2 : (((g • (k, v)).1, ((g⁻¹).1.map ((↑) : ℤ → ZMod p)).mulVec (g • (k, v)).2) :
        Fin 3 × (Fin 2 → ZMod p)) = (k, v) := inv_smul_smul g (k, v)
    rw [h2]
    simp [scaledFrickeFamily, hWitness]
  · simpa [outsidePoint, hWitness] using hSigmaSpec17 (k, v)

end ArithmeticResults
