/- Reading edition
Develops q-expansions with coefficients in a subring for Fricke functions, proving closure
under products and SL2(ℤ) equivariance, then shows a product of Fricke differences
vanishes near orbit points and is a unit.
-/

module
public import P.Consequences.E.EllipticReferencePointsAndFrickeCongruences
public import P.Consequences.Q.QExpansionPolynomialInJStatements
import P.Consequences.E.EllipticFrickeOrbitSeparation
import P.Consequences.R.RamificationSumOverPrimesAbove
import P.Consequences.M.ModularInvariantPolynomialWrappers
import P.AdditionalResults.Q.QExpansionArithmeticAndUniqueness

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal Manifold

section Helpers

private lemma mulVec_reduction_mul {p : ℕ} (g h : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
  exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma mulVec_reduction_one {p : ℕ} (b : Fin 2 → ZMod p) :
    ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b := by
  simp

private lemma mulVec_reduction_inv_right {p : ℕ} (g : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b) = b := by
  rw [← mulVec_reduction_mul, mul_inv_cancel, mulVec_reduction_one]

private lemma mulVec_reduction_inv_left {p : ℕ} (g : SL(2, ℤ)) (b : Fin 2 → ZMod p) :
    (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) = b := by
  rw [← mulVec_reduction_mul, inv_mul_cancel, mulVec_reduction_one]

private lemma mulVec_reduction_ne_zero {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := fun h =>
  hb (by rw [← mulVec_reduction_inv_left g b, h, Matrix.mulVec_zero])

private lemma frickeFunction_smul (hW8 : frickeInvariance) (k : Fin 3) {p : ℕ} [Fact p.Prime] (γ : SL(2, ℤ))
    (a : Fin 2 → ZMod p) (z : ℍ) :
    frickeFunction k p a (γ • z) = frickeFunction k p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) z := by
  have h := hW8 k p γ ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) z
  rwa [mulVec_reduction_inv_right] at h

private lemma valuation_natCast_le_one11 {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

private theorem hasShiftedQExpansion_one (p : ℕ) :
    HasShiftedQExpansion2 p 0 (fun _ => (1 : ℂ)) fun n => if n = 0 then 1 else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
  · funext n
    split_ifs with hn <;> simp [hn]
  · simp

private theorem HasShiftedQExpansion2.sub_const2 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : HasShiftedQExpansion2 p B f φ) (c : ℂ) :
    HasShiftedQExpansion2 p B (fun τ => f τ - c) fun n => φ n - if n = B then c else 0 := by
  refine ⟨hf.1.sub mdifferentiable_const, fun τ => ?_⟩
  have hc : HasSum (fun n => (if n = B then c else 0) * Function.Periodic.qParam p τ ^ n)
      (Function.Periodic.qParam p τ ^ B * c) := by
    convert hasSum_ite_eq B (c * Function.Periodic.qParam p τ ^ B) using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · ring
  convert (hf.2 τ).sub hc using 1
  · funext n
    ring
  · ring

private theorem HasShiftedQExpansion2.const_mul7 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : HasShiftedQExpansion2 p B f φ) (u : ℂ) :
    HasShiftedQExpansion2 p B (fun τ => u * f τ) fun n => u * φ n := by
  refine ⟨mdifferentiable_const.mul hf.1, fun τ => ?_⟩
  convert (hf.2 τ).mul_left u using 1
  · funext n
    ring
  · ring

private theorem HasShiftedQExpansion2.mul13 {p a b : ℕ} {f g : ℍ → ℂ} {φ ψ : ℕ → ℂ}
    (hf : HasShiftedQExpansion2 p a f φ) (hg : HasShiftedQExpansion2 p b g ψ) :
    HasShiftedQExpansion2 p (a + b) (fun τ => f τ * g τ)
      fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, φ x.1 * ψ x.2 := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  convert ModularForm.hasSum_cauchy_product_pow (hf.2 τ) (hg.2 τ) using 1
  beta_reduce
  ring

private def HasCoeffsInQExpansion (p : ℕ) (A : Subring ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧ HasShiftedQExpansion2 p B f φ

private lemma hasCoeffsInQExpansion_one (p : ℕ) (A : Subring ℂ) : HasCoeffsInQExpansion p A fun _ => 1 :=
  ⟨0, fun n => if n = 0 then 1 else 0, fun n => by beta_reduce; split_ifs; exacts [A.one_mem, A.zero_mem],
    hasShiftedQExpansion_one p⟩

private lemma HasCoeffsInQExpansion.mul {p : ℕ} {A : Subring ℂ} {f g : ℍ → ℂ}
    (hf : HasCoeffsInQExpansion p A f) (hg : HasCoeffsInQExpansion p A g) :
    HasCoeffsInQExpansion p A fun z => f z * g z := by
  obtain ⟨B, φ, hφ, h⟩ := hf
  obtain ⟨B', ψ, hψ, h'⟩ := hg
  exact ⟨B + B', _, fun n => A.sum_mem fun x _ => A.mul_mem (hφ _) (hψ _), HasShiftedQExpansion2.mul13 h h'⟩

private lemma HasCoeffsInQExpansion.pow {p : ℕ} {A : Subring ℂ} {f : ℍ → ℂ}
    (hf : HasCoeffsInQExpansion p A f) (μ : ℕ) : HasCoeffsInQExpansion p A fun z => f z ^ μ := by
  induction μ with
  | zero => simpa using hasCoeffsInQExpansion_one p A
  | succ m ih => simpa only [pow_succ] using ih.mul hf

private lemma hasCoeffsInQExpansion_prod {p : ℕ} {A : Subring ℂ} {ι : Type} (s : Finset ι)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ s, HasCoeffsInQExpansion p A (f i)) :
    HasCoeffsInQExpansion p A fun z => ∏ i ∈ s, f i z := by
  induction s using Finset.induction_on with
  | empty => simpa using hasCoeffsInQExpansion_one p A
  | insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma hasCoeffsInQExpansion_fricke_sub (hWBound : frickeIntegralExpansion) (k : Fin 3) {p : ℕ}
    [Fact p.Prime] (A : Subring ℂ) (hA : (cyclotomicIntegers p : Set ℂ) ⊆ A)
    (hM : ((frickeScale k p : ℂ))⁻¹ ∈ A) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) {c : ℂ}
    (hc : c ∈ A) : HasCoeffsInQExpansion p A fun z => frickeFunction k p v z - c := by
  obtain ⟨β, hβ, hExp⟩ := hWBound k p v hWitness
  have hMBound : (frickeScale k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  refine ⟨p, fun n => ((frickeScale k p : ℂ))⁻¹ *
    (β n - if n = p then (frickeScale k p : ℂ) * c else 0), fun n => ?_, ?_⟩
  · refine A.mul_mem hM (A.sub_mem (hA (hβ n)) ?_)
    split_ifs
    exacts [A.mul_mem (natCast_mem A _) hc, A.zero_mem]
  · convert HasShiftedQExpansion2.const_mul7 (HasShiftedQExpansion2.sub_const2 hExp ((frickeScale k p : ℂ) * c))
      ((frickeScale k p : ℂ))⁻¹ using 1
    funext τ
    field_simp

private lemma frickeFunction_mdifferentiable (hWBound : frickeIntegralExpansion) (k : Fin 3) {p : ℕ} [Fact p.Prime]
    {b : Fin 2 → ZMod p} (hb : b ≠ 0) : MDiff (frickeFunction k p b) := by
  obtain ⟨β, -, hExp⟩ := hWBound k p b hb
  have hMBound : (frickeScale k p : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.mul_ne_zero (by norm_num) (Fact.out : p.Prime).ne_zero))
  have h := (HasShiftedQExpansion2.const_mul7 hExp ((frickeScale k p : ℂ))⁻¹).1
  convert h using 1
  funext τ
  field_simp

private lemma locally_lipschitz_of_mdifferentiable {f : ℍ → ℂ} (hf : MDiff f) (z₀ : ℍ) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ z : ℍ, dist z z₀ < ε → ‖f z - f z₀‖ ≤ C * dist z z₀ := by
  have hd : DifferentiableAt ℂ (f ∘ ofComplex) (z₀ : ℂ) := UpperHalfPlane.mdifferentiableAt_iff.1 (hf z₀)
  obtain ⟨c, hc, hO⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hO.bound
  have hMapAux4 := z₀.im_pos
  refine ⟨c * (2 * z₀.im), min 1 (ε / (4 * z₀.im)), by positivity,
    lt_min one_pos (by positivity), fun z hz => ?_⟩
  have hLt : dist z z₀ ≤ 1 := (hz.trans_le (min_le_left _ _)).le
  have hz2 : dist z z₀ < ε / (4 * z₀.im) := hz.trans_le (min_le_right _ _)
  have hdNonneg : 0 ≤ dist z z₀ := dist_nonneg
  have hExp : Real.exp (dist z z₀) - 1 ≤ 2 * dist z z₀ := by
    have h := Real.abs_exp_sub_one_le (x := dist z z₀) (by rw [abs_of_nonneg hdNonneg]; exact hLt)
    rw [abs_of_nonneg hdNonneg] at h
    exact (le_abs_self _).trans h
  have hcoe : dist (z : ℂ) z₀ ≤ z₀.im * (2 * dist z z₀) :=
    (dist_coe_le z z₀).trans (mul_le_mul_of_nonneg_left hExp hMapAux4.le)
  have hlt : dist (z : ℂ) z₀ < ε := by
    refine hcoe.trans_lt ?_
    have : z₀.im * (2 * dist z z₀) < z₀.im * (2 * (ε / (4 * z₀.im))) := by gcongr
    refine this.trans_le (le_of_eq_of_le ?_ (half_le_self hε.le))
    field_simp
    ring
  have h := hball hlt
  simp only [Function.comp_apply, ofComplex_apply] at h
  calc ‖f z - f z₀‖ ≤ c * ‖(z : ℂ) - z₀‖ := h
    _ = c * dist (z : ℂ) z₀ := by rw [dist_eq_norm]
    _ ≤ c * (z₀.im * (2 * dist z z₀)) := mul_le_mul_of_nonneg_left hcoe hc.le
    _ = c * (2 * z₀.im) * dist z z₀ := by ring

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem frickeProduct_vanishing_and_unit
    (hW8 : frickeInvariance) (hWBound : frickeIntegralExpansion) (hScale : wpDifferenceUnits) (hHoms : matrixAgreementRigidity)
    (hIndexJ : latticeJEqJ) (hQProp : SymmetricFunctionsPolynomialInJ) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p)
    {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v) (hvSix : projectiveVanishingOrder v (6 * p : F) = 0)
    {c : ℕ} (hc : c = 0 ∨ c = 1728) {τ : ℍ} {g : SL(2, ℤ)} (K : Subfield ℂ)
    (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) (hLimit4 : ValuationExtendsPrimeOrder ι w K hK v')
    (hSpecialJSpec : ContainsEllipticModularValues K p c)
    (hm : FrickeValuesCongruentAtTranslate ι w p (ellipticFrickeIndex c) τ (ellipticReferencePoint c) g K v') (μ₀ : ℕ) :
    ∃ T : ℍ → ℂ,
      (∀ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T (γ • z) = T z) ∧
      (∀ γ : SL(2, ℤ), ∃ (B : ℕ) (φ : ℕ → ℂ), HasShiftedQExpansion2 p B (fun z => T (γ • z)) φ ∧
        ∀ k, ∃ h : φ k ∈ K, v' ⟨φ k, h⟩ ≤ 1) ∧
      (∀ γ : SL(2, ℤ), (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 →
          δ • g • ellipticReferencePoint c ≠ γ • g • ellipticReferencePoint c) →
        ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (r : ℝ), r < r₀ → dist z (γ • g • ellipticReferencePoint c) ≤ r →
          ‖T z‖ ≤ C * r ^ μ₀) ∧
      ∃ h : T τ ∈ K, v' ⟨T τ, h⟩ = 1 := by
  classical
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  set A : Subring ℂ := (v'.integer).map K.subtype with hA
  have hMemFamily : ∀ {x : ℂ} (hx : x ∈ K), v' ⟨x, hx⟩ ≤ 1 → x ∈ A := fun hx h =>
    Subring.mem_map.2 ⟨⟨_, hx⟩, h, rfl⟩
  have ofA : ∀ {x : ℂ}, x ∈ A → ∃ h : x ∈ K, v' ⟨x, h⟩ ≤ 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 hx
    exact ⟨y.2, hy⟩
  have hValSixPOne : v' ((6 * p : ℕ) : K) = 1 := by
    have h0 : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by norm_num) hp0)
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ := by
      ext
      change (((6 * p : ℕ) : K) : ℂ) = ι ((6 * p : ℕ) : L)
      rw [map_natCast]
      rfl
    have e' : ((6 * p : ℕ) : L) = algebraMap F L (6 * p : F) := by simp [map_ofNat]
    rw [e, hLimit4 _ h0, e', vanishing_order_algebraMap_eq_mul_ramification hwv, hvSix]
    simp
  have hVSpec3 : v' (2 : K) = 1 := by
    have e : ((6 * p : ℕ) : K) = 2 * ((3 * p : ℕ) : K) := by
      push_cast
      ring
    rw [e, map_mul] at hValSixPOne
    refine le_antisymm (by simpa using valuation_natCast_le_one11 v' 2) ?_
    calc (1 : ℝ≥0) = v' 2 * v' ((3 * p : ℕ) : K) := hValSixPOne.symm
      _ ≤ v' 2 := mul_le_of_le_one_right (by positivity) (valuation_natCast_le_one11 v' _)
  have hvAux5 : v' ((frickeScale (ellipticFrickeIndex c) p : ℕ) : K) = 1 := by
    have e : ((frickeScale (ellipticFrickeIndex c) p : ℕ) : K) =
        (2 * ((6 * p : ℕ) : K)) ^ ((ellipticFrickeIndex c).val + 1) := by
      rw [frickeScale]
      push_cast
      ring
    rw [e, map_pow, map_mul, hVSpec3, hValSixPOne, mul_one, one_pow]
  have hAddBound2 : ((frickeScale (ellipticFrickeIndex c) p : ℂ))⁻¹ ∈ A := by
    refine Subring.mem_map.2 ⟨((frickeScale (ellipticFrickeIndex c) p : ℕ) : K)⁻¹, ?_, ?_⟩
    · rw [Valuation.mem_integer_iff, map_inv₀, hvAux5, inv_one]
    · simp
  have hcyc : (cyclotomicIntegers p : Set ℂ) ⊆ A := by
    have hFAux6 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
        AddChar.map_zero_eq_one]
    obtain ⟨i, -, hi⟩ := (hζ.map_of_injective ι.injective).eq_pow_of_pow_eq_one hFAux6
    have hAlgebraic : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ K := by
      rw [← hi, ← map_pow]
      exact hK _
    have hAnalyticAux : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ A := by
      refine hMemFamily hAlgebraic (not_lt.1 fun hlt => ?_)
      have h1 := one_lt_pow₀ hlt hp0
      have e : (⟨_, hAlgebraic⟩ : K) ^ p = 1 := by
        ext
        simpa using hFAux6
      rw [← map_pow, e, map_one] at h1
      exact lt_irrefl _ h1
    have hle : cyclotomicIntegers p ≤ A := by
      unfold cyclotomicIntegers
      exact Subring.closure_le.2 (Set.singleton_subset_iff.2 hAnalyticAux)
    exact hle
  have hIntegral17 : ∀ {x : ℂ} (hx : x ∈ K), IsIntegral (cyclotomicIntegers p) x → v' ⟨x, hx⟩ ≤ 1 := by
    intro x hx ⟨P, hPm, hP0⟩
    let e := (v'.integer).equivMapOfInjective K.subtype Subtype.val_injective
    let φ : cyclotomicIntegers p →+* v'.integer :=
      e.symm.toRingHom.comp (Subring.inclusion (show cyclotomicIntegers p ≤ A from hcyc))
    have hφ : ∀ y, ((φ y : K) : ℂ) = y := by
      intro y
      have h := Subring.coe_equivMapOfInjective_apply (v'.integer) K.subtype Subtype.val_injective
        (e.symm (Subring.inclusion (show cyclotomicIntegers p ≤ A from hcyc) y))
      rw [RingEquiv.apply_symm_apply] at h
      exact h.symm
    have hint : IsIntegral v'.integer (⟨x, hx⟩ : K) := by
      refine ⟨P.map φ, hPm.map φ, Subtype.val_injective ?_⟩
      change K.subtype _ = K.subtype 0
      rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map]
      convert hP0 using 2
      all_goals first
        | rfl
        | (ext y; exact hφ y)
    exact (Valuation.integer.integers v').isIntegral_iff_v_le_one.1 hint
  have hsep : ∀ a b : Fin 2 → ZMod p, a ≠ 0 → b ≠ 0 →
      (∀ U ∈ ellipticStabilizer c, (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠
        (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a)) →
      ∀ (ha : frickeFunction (ellipticFrickeIndex c) p a (g • ellipticReferencePoint c) ∈ K)
        (hb : frickeFunction (ellipticFrickeIndex c) p b (g • ellipticReferencePoint c) ∈ K),
        v' (⟨_, ha⟩ - ⟨_, hb⟩) = 1 := by
    intro a b ha0 hNonneg6 hab ha hb
    have ha' := mulVec_reduction_ne_zero g⁻¹ ha0
    have hb' := mulVec_reduction_ne_zero g⁻¹ hNonneg6
    obtain ⟨hNonzero, m, hint⟩ :=
      elliptic_fricke_orbit_separation exists_polynomial_in_j ha' hb' hab
    rw [← frickeFunction_smul hW8, ← frickeFunction_smul hW8] at hNonzero hint
    set d : K := ⟨_, hb⟩ - ⟨_, ha⟩ with hd
    have hdc : (d : ℂ) = frickeFunction (ellipticFrickeIndex c) p b (g • ellipticReferencePoint c) -
        frickeFunction (ellipticFrickeIndex c) p a (g • ellipticReferencePoint c) := rfl
    have hdNonneg : d ≠ 0 := fun h => hNonzero (sub_eq_zero.1 (by rw [← hdc, h]; rfl))
    set y : K := ((6 * p : ℕ) : K) ^ m / d with hy
    have hyc : (y : ℂ) = ((6 * p : ℕ) : ℂ) ^ m / (frickeFunction (ellipticFrickeIndex c) p b (g • ellipticReferencePoint c) -
        frickeFunction (ellipticFrickeIndex c) p a (g • ellipticReferencePoint c)) := by
      rw [hy, Subfield.coe_div, SubmonoidClass.coe_pow, hdc]
      rfl
    have hy1 : v' y ≤ 1 := hIntegral17 y.2 (by rw [hyc]; push_cast; exact hint)
    have hdy : d * y = ((6 * p : ℕ) : K) ^ m := by
      rw [hy, mul_div_cancel₀ _ hdNonneg]
    have hControl4 : 1 ≤ v' d := by
      refine not_lt.1 fun hlt => ?_
      have h := congrArg v' hdy
      rw [map_mul, map_pow, hValSixPOne, one_pow] at h
      exact (mul_lt_one_of_lt_of_le hlt hy1).ne h
    obtain ⟨-, h₂, hle₂, -⟩ := hm a ha0
    obtain ⟨-, h₂', hValFirstLe, -⟩ := hm b hNonneg6
    have hle : v' d ≤ 1 := (v'.map_sub _ _).trans (max_le hValFirstLe hle₂)
    rw [Valuation.map_sub_swap, ← hd]
    exact le_antisymm hle hControl4
  obtain ⟨P, hP⟩ : ∃ P : Finset ((Fin 2 → ZMod p) × (Fin 2 → ZMod p)), ∀ exists_fourth_roots, exists_fourth_roots ∈ P ↔
      exists_fourth_roots.1 ≠ 0 ∧ exists_fourth_roots.2 ≠ 0 ∧ ∀ U ∈ ellipticStabilizer c,
        (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec exists_fourth_roots.2 ≠
          (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec exists_fourth_roots.1) :=
    ⟨Finset.univ.filter fun exists_fourth_roots => exists_fourth_roots.1 ≠ 0 ∧ exists_fourth_roots.2 ≠ 0 ∧ ∀ U ∈ ellipticStabilizer c,
        (g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec exists_fourth_roots.2 ≠
          (U.1.map ((↑) : ℤ → ZMod p)).mulVec ((g⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec exists_fourth_roots.1),
      fun exists_fourth_roots => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]⟩
  obtain ⟨T, hT⟩ : ∃ T : ℍ → ℂ, ∀ z, T z = ∏ exists_fourth_roots ∈ P, (frickeFunction (ellipticFrickeIndex c) p exists_fourth_roots.1 z -
      frickeFunction (ellipticFrickeIndex c) p exists_fourth_roots.2 (g • ellipticReferencePoint c)) ^ μ₀ := ⟨_, fun _ => rfl⟩
  have hFrickeMDiff : ∀ b : Fin 2 → ZMod p, b ≠ 0 → MDiff (frickeFunction (ellipticFrickeIndex c) p b) :=
    fun b hb => frickeFunction_mdifferentiable hWBound _ hb
  refine ⟨T, ?_, ?_, ?_, ?_⟩
  · intro δ hδ z
    rw [hT, hT]
    refine Finset.prod_congr rfl fun exists_fourth_roots _ => ?_
    have h := hW8 (ellipticFrickeIndex c) p δ exists_fourth_roots.1 z
    rw [hδ, Matrix.one_mulVec] at h
    rw [h]
  · intro γ
    have hFun : (fun z => T (γ • z)) = fun z => ∏ exists_fourth_roots ∈ P,
        (frickeFunction (ellipticFrickeIndex c) p ((γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec exists_fourth_roots.1) z -
          frickeFunction (ellipticFrickeIndex c) p exists_fourth_roots.2 (g • ellipticReferencePoint c)) ^ μ₀ := by
      funext z
      rw [hT]
      exact Finset.prod_congr rfl fun exists_fourth_roots _ => by rw [frickeFunction_smul hW8 _ γ]
    obtain ⟨B, φ, hφ, hExp⟩ := hasCoeffsInQExpansion_prod P _ fun exists_fourth_roots hab => by
      obtain ⟨ha, hb, -⟩ := (hP exists_fourth_roots).1 hab
      obtain ⟨-, h₂, hle, -⟩ := hm exists_fourth_roots.2 hb
      exact (hasCoeffsInQExpansion_fricke_sub hWBound _ A hcyc hAddBound2 (mulVec_reduction_ne_zero γ⁻¹ ha)
        (hMemFamily h₂ hle)).pow μ₀
    exact ⟨B, φ, hFun ▸ hExp, fun n => ofA (hφ n)⟩
  · intro γ hγ
    obtain ⟨a, ha, hmem⟩ : ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧
        (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a) ∈ P := by
      by_contra hno
      push Not at hno
      have imported_bound_spec : ∀ a' : Fin 2 → ZMod p, ∃ U ∈ (ellipticStabilizer c).image
          (fun U : SL(2, ℤ) => U.1.map ((↑) : ℤ → ZMod p)),
          ((g⁻¹ * γ⁻¹ * g).1.map ((↑) : ℤ → ZMod p)).mulVec a' =
            U.mulVec ((1 : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec a') := by
        intro a'
        rw [Matrix.one_mulVec]
        by_cases ha' : a' = 0
        · exact ⟨_, Finset.mem_image_of_mem _ (one_mem_elliptic_stabilizer c), by simp [ha']⟩
        · have ha0 := mulVec_reduction_ne_zero g ha'
          have hnot := hno _ ha0
          rw [hP] at hnot
          simp only [not_and, not_forall, not_not] at hnot
          obtain ⟨U, hU, hPowEq3⟩ := hnot ha0 (mulVec_reduction_ne_zero _ ha0)
          refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
          rw [mulVec_reduction_mul, mulVec_reduction_mul, hPowEq3, mulVec_reduction_inv_left]
      obtain ⟨U, hU, hPowEq3⟩ := hHoms p _ _ 1 (by omega)
        (Finset.card_image_le.trans (elliptic_stabilizer_card_le_six c)) imported_bound_spec
      obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hU
      rw [mul_one] at hPowEq3
      let red := Matrix.SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom (ZMod p))
      have hReductionBound : red (g⁻¹ * γ⁻¹ * g) = red U₀ := Subtype.ext hPowEq3
      have hδ : red (γ * g * U₀ * g⁻¹) = 1 := by
        rw [map_mul, map_mul, map_mul, ← hReductionBound]
        simp only [map_mul, map_inv]
        group
      refine hγ (γ * g * U₀ * g⁻¹) (congrArg Subtype.val hδ) ?_
      rw [mul_smul, mul_smul, mul_smul, inv_smul_smul, (fixes_reference_iff_mem_stabilizer c U₀).2 hU₀]
    obtain ⟨R, hR⟩ : ∃ R : ℍ → ℂ, ∀ z, R z = ∏ exists_fourth_roots ∈ P.erase (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a),
        (frickeFunction (ellipticFrickeIndex c) p exists_fourth_roots.1 z -
          frickeFunction (ellipticFrickeIndex c) p exists_fourth_roots.2 (g • ellipticReferencePoint c)) ^ μ₀ := ⟨_, fun _ => rfl⟩
    have hTR : ∀ z, T z = (frickeFunction (ellipticFrickeIndex c) p a z -
        frickeFunction (ellipticFrickeIndex c) p a (γ • g • ellipticReferencePoint c)) ^ μ₀ * R z := by
      intro z
      rw [hT, hR, ← Finset.mul_prod_erase P _ hmem, frickeFunction_smul hW8 _ γ a]
    have hWeighted2 : Continuous R := by
      have : R = fun z => ∏ exists_fourth_roots ∈ P.erase (a, (γ⁻¹.1.map ((↑) : ℤ → ZMod p)).mulVec a),
          (frickeFunction (ellipticFrickeIndex c) p exists_fourth_roots.1 z -
            frickeFunction (ellipticFrickeIndex c) p exists_fourth_roots.2 (g • ellipticReferencePoint c)) ^ μ₀ := funext hR
      rw [this]
      refine continuous_finsetProd _ fun exists_fourth_roots hab => ?_
      have hSumNe := ((hP exists_fourth_roots).1 (Finset.mem_of_mem_erase hab)).1
      exact ((hFrickeMDiff _ hSumNe).continuous.sub continuous_const).pow μ₀
    set z₀ := γ • g • ellipticReferencePoint c with hz₀
    obtain ⟨C₁, ε₁, hC₁, hε₁, hlip⟩ := locally_lipschitz_of_mdifferentiable (hFrickeMDiff a ha) z₀
    obtain ⟨ε₂, hε₂, hApprox2⟩ := Metric.continuous_iff.1 hWeighted2 z₀ 1 one_pos
    refine ⟨C₁ ^ μ₀ * (‖R z₀‖ + 1), min ε₁ ε₂, lt_min hε₁ hε₂, fun z r hr hzr => ?_⟩
    have hBasicBound : dist z z₀ < ε₁ := hzr.trans_lt (hr.trans_le (min_le_left _ _))
    have hDistLe5 : dist z z₀ < ε₂ := hzr.trans_lt (hr.trans_le (min_le_right _ _))
    have hFiltration : ‖R z‖ ≤ ‖R z₀‖ + 1 := by
      have h1 := hApprox2 z hDistLe5
      rw [dist_eq_norm] at h1
      have h2 := norm_sub_norm_le (R z) (R z₀)
      linarith
    have hfz : ‖frickeFunction (ellipticFrickeIndex c) p a z - frickeFunction (ellipticFrickeIndex c) p a z₀‖ ≤ C₁ * r :=
      (hlip z hBasicBound).trans (mul_le_mul_of_nonneg_left hzr hC₁)
    rw [hTR, norm_mul, norm_pow]
    calc ‖frickeFunction (ellipticFrickeIndex c) p a z - frickeFunction (ellipticFrickeIndex c) p a z₀‖ ^ μ₀ * ‖R z‖
        ≤ (C₁ * r) ^ μ₀ * (‖R z₀‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) hFiltration (norm_nonneg _)
            (pow_nonneg (mul_nonneg hC₁ (dist_nonneg.trans hzr)) _)
      _ = C₁ ^ μ₀ * (‖R z₀‖ + 1) * r ^ μ₀ := by ring
  · have hfac : ∀ exists_fourth_roots ∈ P, ∃ h : frickeFunction (ellipticFrickeIndex c) p exists_fourth_roots.1 τ -
        frickeFunction (ellipticFrickeIndex c) p exists_fourth_roots.2 (g • ellipticReferencePoint c) ∈ K, v' ⟨_, h⟩ = 1 := by
      intro exists_fourth_roots hab
      obtain ⟨ha, hb, hab'⟩ := (hP exists_fourth_roots).1 hab
      obtain ⟨h₁, h₂, -, hlt⟩ := hm exists_fourth_roots.1 ha
      obtain ⟨-, h₂', -, -⟩ := hm exists_fourth_roots.2 hb
      refine ⟨K.sub_mem h₁ h₂', ?_⟩
      have e : (⟨_, K.sub_mem h₁ h₂'⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        ext
        simp
      have hu := hsep exists_fourth_roots.1 exists_fourth_roots.2 ha hb hab' h₂ h₂'
      have hlt' : v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < v' (⟨_, h₂⟩ - ⟨_, h₂'⟩) := by
        rw [hu]
        exact hlt
      rw [e, v'.map_add_eq_of_lt_right hlt', hu]
    have hTK : T τ ∈ K := by
      rw [hT]
      exact K.prod_mem fun exists_fourth_roots hab => K.pow_mem (hfac exists_fourth_roots hab).1 _
    refine ⟨hTK, ?_⟩
    have e : (⟨T τ, hTK⟩ : K) = ∏ exists_fourth_roots ∈ P.attach, (⟨_, (hfac exists_fourth_roots.1 exists_fourth_roots.2).1⟩ : K) ^ μ₀ := by
      apply Subtype.ext
      change T τ = K.subtype _
      rw [map_prod, hT]
      simp only [map_pow]
      exact (Finset.prod_attach P (fun exists_fourth_roots => (frickeFunction (ellipticFrickeIndex c) p exists_fourth_roots.1 τ -
        frickeFunction (ellipticFrickeIndex c) p exists_fourth_roots.2 (g • ellipticReferencePoint c)) ^ μ₀)).symm
    rw [e, map_prod]
    exact Finset.prod_eq_one fun exists_fourth_roots _ => by rw [map_pow, (hfac exists_fourth_roots.1 exists_fourth_roots.2).2, one_pow]

end ArithmeticResults
