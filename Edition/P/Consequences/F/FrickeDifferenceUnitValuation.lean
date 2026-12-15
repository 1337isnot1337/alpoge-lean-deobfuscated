/- Reading edition
Shows that differences of normalized Fricke values at distinct, non-opposite nonzero
torsion vectors are units at primes away from 6p, assuming j0 and j0 − 1728 are units
there.
-/

module
public import P.Consequences.F.FrobeniusConditionAndFrickeInputs
public import P.Consequences.C.ConstantOrbitProductsOfWpRatios
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical WithZero

@[instance_reducible]
private noncomputable def modularVectorAction (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    show ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    show ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma modular_mul_vec_ne_zero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have hDetAux4 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, hDetAux4, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

private lemma eval2_prod_specialize_eq_prod {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset (Equiv.Perm ι))
    (f : ι → ℍ → ℂ) (τ : ℍ) (a : ι) (g : Option ι → Polynomial ℂ) (hg0 : g none = Polynomial.X)
    (hg1 : ∀ b, g (some b) = if b = a then 1 else 0) :
    MvPolynomial.eval₂Hom Polynomial.C g (∏ e ∈ S, (MvPolynomial.X none -
      ∑ b, MvPolynomial.X (some b) * MvPolynomial.C (f (e b) τ))) =
    ∏ e ∈ S, (Polynomial.X - Polynomial.C (f (e a) τ)) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, hg0,
    hg1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma is_integral_of_mem_cyclotomic_integers {p : ℕ} [Fact p.Prime] {y : ℂ}
    (hy : y ∈ cyclotomicIntegers p) : IsIntegral ℤ y := by
  have hle : cyclotomicIntegers p ≤ (integralClosure ℤ ℂ).toSubring := by
    unfold cyclotomicIntegers
    refine Subring.closure_le.2 (Set.singleton_subset_iff.2 ?_)
    have hPowBound8 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    show IsIntegral ℤ _
    refine ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 (Fact.out : p.Prime).ne_zero, ?_⟩
    simp [hPowBound8]
  exact hle hy

private lemma valuation_fricke_value_le_one (hT : KroneckerFrickeInputs) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (w' : HeightOneSpectrum (𝓞 M)) (τ₀ : ℍ) (j₀ : M)
    (hjZero : ιM j₀ = modularJ τ₀) (hj₁ : w'.valuation M j₀ ≤ 1) {a : Fin 2 → ZMod p} (ha : a ≠ 0)
    (y : M) (hy : ιM y = frickeScale 0 p * frickeFunction 0 p a τ₀) : w'.valuation M y ≤ 1 := by
  set T := (w'.valuation M).integer
  have hIntegers : (w'.valuation M).Integers T := Valuation.integer.integers _
  have hinj : Function.Injective ιM := ιM.injective
  set R : Subring ℂ := T.map ιM
  set B : Subalgebra R ℂ := integralClosure R ℂ
  have hAB : ∀ z ∈ cyclotomicIntegers p, z ∈ B := fun z hz =>
    (is_integral_of_mem_cyclotomic_integers hz).tower_top
  have hjSuccLe : modularJ τ₀ ∈ R := hjZero ▸ ⟨j₀, hj₁, rfl⟩
  have hjB : modularJ τ₀ ∈ B := isIntegral_algebraMap (R := R) (x := ⟨modularJ τ₀, hjSuccLe⟩)
  let _ := modularVectorAction p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (frickeScale 0 p : ℂ) * frickeFunction 0 p b τ
  have hExp : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ cyclotomicIntegers p) ∧ HasShiftedQExpansion2 p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := hT.frickeExpansion 0 p b hb
      have h1 : Ξ b = fun τ => (frickeScale 0 p : ℂ) * frickeFunction 0 p b τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, modular_mul_vec_ne_zero g hb, ↓reduceIte]
      rw [hT.frickeInvariant 0 p g b τ]
  obtain ⟨H, hH⟩ := hT.symmetric (cyclotomicIntegers p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos hExp hinv
  let ψ : Polynomial (cyclotomicIntegers p) →+* B :=
    Polynomial.eval₂RingHom ((cyclotomicIntegers p).subtype.codRestrict B fun z => hAB z z.2)
      ⟨modularJ τ₀, hjB⟩
  have hψ : (algebraMap B ℂ).comp ψ =
      Polynomial.eval₂RingHom (cyclotomicIntegers p).subtype (modularJ τ₀) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp [ψ]
      rfl
    · simp [ψ]
  let hRename2 : Option (Fin 2 → ZMod p) → Polynomial B :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let hShiftEq3 : Option (Fin 2 → ZMod p) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial B := MvPolynomial.eval₂Hom Polynomial.C hRename2 (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option (Fin 2 → ZMod p)) B,
      (MvPolynomial.eval₂Hom Polynomial.C hRename2 Hc).map (algebraMap B ℂ) =
        MvPolynomial.eval₂Hom Polynomial.C hShiftEq3 (MvPolynomial.map (algebraMap B ℂ) Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [hRename2, hShiftEq3]
      | some b => by_cases h : b = a <;> simp [hRename2, hShiftEq3, h]
  have hQ := congrArg (MvPolynomial.eval₂Hom Polynomial.C hShiftEq3) (hH τ₀)
  rw [← hψ, ← MvPolynomial.map_map, ← key,
    eval2_prod_specialize_eq_prod _ _ _ a hShiftEq3 rfl fun b => rfl] at hQ
  have hMon : (Q.map (algebraMap B ℂ)).Monic := by
    rw [← hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have hQ2 : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective hMon
  have hRoot5 : (Q.map (algebraMap B ℂ)).eval (Ξ a τ₀) = 0 := by
    rw [← hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    refine Finset.mem_filter.2 ⟨?_, 1, fun b => one_smul _ b⟩
    convert Finset.mem_univ (Equiv.refl (Fin 2 → ZMod p))
  have hNotMem : IsIntegral B (Ξ a τ₀) := ⟨Q, hQ2, by rw [← Polynomial.eval_map]; exact hRoot5⟩
  obtain ⟨P, hPm, hP⟩ : IsIntegral R (Ξ a τ₀) := isIntegral_trans _ hNotMem
  let eT : T ≃+* R := T.equivMapOfInjective ιM hinj
  have hIotaY2 : ιM y = Ξ a τ₀ := by simp only [hy, Ξ, ha, ↓reduceIte]
  have hint : IsIntegral T y := by
    refine ⟨P.map (eT.symm : R →+* T), hPm.map _, hinj ?_⟩
    rw [Polynomial.hom_eval₂, map_zero, hIotaY2, Polynomial.eval₂_map, ← hP]
    congr 1
    ext x
    change ιM ((eT.symm x : T) : M) = (x : ℂ)
    rw [← Subring.coe_equivMapOfInjective_apply T ιM hinj, RingEquiv.apply_symm_apply]
  exact hIntegers.mem_of_integral hint

private lemma valuation_natCast_of_dvd_eq_one {M : Type} [Field M] [NumberField M] {p : ℕ}
    {w' : HeightOneSpectrum (𝓞 M)} (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) {n : ℕ}
    (hn : n ∣ 6 * p) : w'.valuation M (n : M) = 1 := by
  obtain ⟨k, hk⟩ := hn
  rw [← map_natCast (algebraMap (𝓞 M) M), HeightOneSpectrum.valuation_eq_one_iff_notMem]
  intro h
  exact hw' (by rw [hk, Nat.cast_mul]; exact w'.asIdeal.mul_mem_right _ h)

private lemma eq_one_of_pow_twelve_eq_one {x : ℤᵐ⁰} (h : x ^ 12 = 1) : x = 1 := by
  rcases lt_trichotomy x 1 with hx | hx | hx
  · exact absurd h (pow_lt_one₀ zero_le hx (by norm_num)).ne
  · exact hx
  · exact absurd h (one_lt_pow' hx (by norm_num)).ne'

theorem valuation_fricke_sub_eq_one (hT : KroneckerFrickeInputs) {M : Type} [Field M] [NumberField M]
    (ιM : M →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (w' : HeightOneSpectrum (𝓞 M))
    (hw' : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal) (τ₀ : ℍ) (j₀ : M) (hjZero : ιM j₀ = modularJ τ₀)
    (hjUnit : w'.valuation M j₀ = 1) (hjSub1728Unit : w'.valuation M (j₀ - 1728) = 1)
    (Ξ : (Fin 2 → ZMod p) → M) (hXiSpec : ∀ v, v ≠ 0 → ιM (Ξ v) = frickeScale 0 p * frickeFunction 0 p v τ₀)
    (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    w'.valuation M (Ξ a - Ξ b) = 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hinj : Function.Injective ιM := ιM.injective
  have hValEq25 : w'.valuation M ((12 * p : ℕ) : M) = 1 := by
    rw [show 12 * p = 2 * (6 * p) by ring, Nat.cast_mul, map_mul,
      valuation_natCast_of_dvd_eq_one hw' (Dvd.dvd.mul_right (by norm_num) p),
      valuation_natCast_of_dvd_eq_one hw' dvd_rfl, one_mul]
  have hvp : w'.valuation M (p : M) = 1 := valuation_natCast_of_dvd_eq_one hw' (dvd_mul_left p 6)
  have hj0 : j₀ ≠ 0 := fun h => by simp [h] at hjUnit
  have hj1 : j₀ - 1728 ≠ 0 := fun h => by simp [h] at hjSub1728Unit
  set c₄ := latticeC4 τ₀ with hRightEq3
  set c₆ := latticeC6 τ₀ with hMiddleEq2
  set Δ := latticeDiscriminant τ₀ with hLeftEq4
  have hIndexJ : c₄ ^ 3 / Δ = ιM j₀ := by rw [hjZero, ← hT.latticeJ τ₀]; rfl
  have hIotaJ : ιM j₀ ≠ 0 := (map_ne_zero ιM).2 hj0
  have hΔ : Δ ≠ 0 := fun h => hIotaJ (by rw [← hIndexJ, h, div_zero])
  have hc₄ : c₄ ≠ 0 := fun h => hIotaJ (by rw [← hIndexJ, h]; simp)
  have hrel : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2 := by
    rw [hLeftEq4, latticeDiscriminant]; ring
  have hJ' : c₆ ^ 2 / Δ = ιM (j₀ - 1728) := by
    rw [map_sub, ← hIndexJ, map_ofNat, eq_comm, eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]
    linear_combination -hrel
  have hC6 : c₆ ≠ 0 := fun h =>
    (map_ne_zero ιM).2 hj1 (by rw [← hJ', h]; simp)
  set D : M := ((12 * p : ℕ) : M) ^ 12 * j₀ ^ 4 * (j₀ - 1728) ^ 6 with hDDef2
  have hValEq3 : w'.valuation M D = 1 := by
    simp only [hDDef2, map_mul, map_pow, hValEq25, hjUnit, hjSub1728Unit, one_pow, one_mul]
  have hD0 : D ≠ 0 := fun h => by simp [h] at hValEq3
  let U : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) → M := fun x => (Ξ x.1 - Ξ x.2) ^ 12 / D
  have hNonzeroPair : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      ιM (U x) = wpDifferenceRatio p x.1 x.2 τ₀ := by
    intro x h₁ h₂
    have hIotaAction : ιM D = ((12 * p : ℕ) : ℂ) ^ 12 * (c₄ ^ 3 / Δ) ^ 4 * (c₆ ^ 2 / Δ) ^ 6 := by
      rw [hIndexJ, hJ', hDDef2]; simp only [map_mul, map_pow, map_natCast]
    have h12 : ((12 * p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
    simp only [U, map_div₀, map_pow, map_sub, hXiSpec _ h₁, hXiSpec _ h₂, hIotaAction]
    simp only [frickeScale, frickeFunction, wpDifferenceRatio, Fin.val_zero, zero_add, pow_one]
    rw [← hRightEq3, ← hMiddleEq2, ← hLeftEq4]
    field_simp
  have hXiValLeOne : ∀ v, v ≠ 0 → w'.valuation M (Ξ v) ≤ 1 := fun v hWitness =>
    valuation_fricke_value_le_one hT ιM p w' τ₀ j₀ hjZero hjUnit.le hWitness (Ξ v) (hXiSpec v hWitness)
  have hint : ∀ x : (Fin 2 → ZMod p) × (Fin 2 → ZMod p), x.1 ≠ 0 → x.2 ≠ 0 →
      w'.valuation M (U x) ≤ 1 := by
    intro x h₁ h₂
    simp only [U, map_div₀, map_pow, hValEq3, div_one]
    refine pow_le_one' ((w'.valuation M).map_sub _ _ |>.trans (max_le (hXiValLeOne _ h₁) (hXiValLeOne _ h₂))) _
  obtain ⟨s, k, m, c, y, has_transfer, hk, hs, -, hy, hCoeff3, hProdBound⟩ :=
    wp_ratio_orbit_product_constant hT.symmetric hT.hReduction7 p a b ha hb hab hab'
  set u : M := (∏ x ∈ s, (p : M) ^ 24 * U x) ^ k with hu
  have hIotaU2 : ιM u = c := by
    rw [← hProdBound τ₀, hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [map_mul, map_pow, map_natCast]
    exact congrArg _ (hNonzeroPair x (hs x hx).1 (hs x hx).2.1)
  have hc0 : c ≠ 0 := by
    intro h
    have hp' : ((p : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp0)
    exact hp' (by rw [← hCoeff3, h, zero_mul])
  have hu0 : u ≠ 0 := fun h => hc0 (by rw [← hIotaU2, h, map_zero])
  set y' : M := (p : M) ^ m / u with hyPrimeDef
  have hMapY4 : ιM y' = y := by
    rw [hyPrimeDef, map_div₀, map_pow, map_natCast, hIotaU2, ← hCoeff3]
    field_simp
  have hyIntegral3 : IsIntegral ℤ y' :=
    (isIntegral_algHom_iff ιM.toIntAlgHom hinj).1 (hMapY4 ▸ is_integral_of_mem_cyclotomic_integers hy)
  have hyPrimeSpec3 : w'.valuation M y' ≤ 1 := w'.valuation_le_one (⟨y', hyIntegral3⟩ : 𝓞 M)
  have huy : u * y' = (p : M) ^ m := by rw [hyPrimeDef, mul_div_cancel₀ _ hu0]
  have hControl4 : 1 ≤ w'.valuation M u := by
    refine not_lt.1 fun hlt => ?_
    have h := congrArg (w'.valuation M) huy
    rw [map_mul, map_pow (w'.valuation M) (p : M) m, hvp, one_pow] at h
    exact (mul_lt_one_of_lt_of_le hlt hyPrimeSpec3).ne h
  have hvu : w'.valuation M u = (∏ x ∈ s, w'.valuation M (U x)) ^ k := by
    rw [hu, map_pow, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_mul, map_pow, hvp, one_pow, one_mul]
  have hFull4 : w'.valuation M (U (a, b)) = 1 := by
    refine le_antisymm (hint (a, b) ha hb) (not_lt.1 fun hlt => ?_)
    have hlt' : ∏ x ∈ s, w'.valuation M (U x) < 1 := by
      rw [← Finset.mul_prod_erase s _ has_transfer]
      refine mul_lt_one_of_lt_of_le hlt (Finset.prod_le_one fun x hx => ?_)
      have hxs := hs x (Finset.mem_of_mem_erase hx)
      exact hint x hxs.1 hxs.2.1
    have h := pow_lt_one₀ zero_le hlt' hk.ne'
    rw [← hvu] at h
    exact absurd hControl4 (not_le.2 h)
  have hPowBound8 : (Ξ a - Ξ b) ^ 12 = U (a, b) * D := by
    simp only [U]
    rw [div_mul_cancel₀ _ hD0]
  have h12 : w'.valuation M (Ξ a - Ξ b) ^ 12 = 1 := by
    rw [← map_pow, hPowBound8, map_mul, hFull4, hValEq3, one_mul]
  exact eq_one_of_pow_twelve_eq_one h12

end ArithmeticResults
