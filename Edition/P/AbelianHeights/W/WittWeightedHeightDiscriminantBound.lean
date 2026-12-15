/- Reading edition
Develops weight filtrations on Witt coordinate polynomials, Frobenius lifts and integer
Witt points, then combines them with regularity hypotheses to bound frame heights by theta
heights plus a discriminant term.
-/

module
public import P.AbelianHeights.A.AtlasCoordinatesAndStageEquations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials NumberField Height Module AtlasAssembly

private def JacobianPresentation.mulDelta {ι : Type} [DecidableEq ι] (V : JacobianPresentation ι)
    (D : MvPolynomial ι ℤ) : JacobianPresentation ι where
  dependent := V.dependent
  eqn := V.eqn
  Δ := V.Δ * D
  dvd2 := V.dvd2.mul_right D

private theorem integer_log_height_eval_le {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ l, ArithmeticCore.integerLogHeight (z l) ≤ B) :
    ArithmeticCore.integerLogHeight (eval z F) ≤
      F.totalDegree * B + Real.log (1 + ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|) := by
  set E := Real.exp B with hEEq
  have hEOne : 1 ≤ E := Real.one_le_exp hB
  have hzBound : ∀ l, |((z l : ℤ) : ℝ)| ≤ E := by
    intro l
    have h := hz l
    unfold ArithmeticCore.integerLogHeight at h
    have hpos : 0 < max 1 |((z l : ℤ) : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
    calc |((z l : ℤ) : ℝ)| ≤ max 1 |((z l : ℤ) : ℝ)| := le_max_right _ _
      _ = Real.exp (Real.log (max 1 |((z l : ℤ) : ℝ)|)) := (Real.exp_log hpos).symm
      _ ≤ E := Real.exp_le_exp.mpr h
  set D := F.totalDegree
  set T := ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)|
  have hMonoBound : ∀ m ∈ F.support, |∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| ≤ E ^ D := by
    intro m hm
    rw [Finset.abs_prod]
    calc ∏ i ∈ m.support, |((z i : ℤ) : ℝ) ^ m i| ≤ ∏ i ∈ m.support, E ^ m i := by
          gcongr with i
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hzBound i) _
      _ = E ^ (m.sum fun _ e => e) := by rw [Finset.prod_pow_eq_pow_sum]; rfl
      _ ≤ E ^ D := pow_le_pow_right₀ hEOne (le_totalDegree hm)
  have habs : |((eval z F : ℤ) : ℝ)| ≤ T * E ^ D := by
    rw [eval_eq]
    push_cast
    calc _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ) * ∏ i ∈ m.support, ((z i : ℤ) : ℝ) ^ m i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ F.support, |((F.coeff m : ℤ) : ℝ)| * E ^ D := Finset.sum_le_sum fun m hm => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hMonoBound m hm) (abs_nonneg _)
      _ = T * E ^ D := by rw [Finset.sum_mul]
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hEPowGe : 1 ≤ E ^ D := one_le_pow₀ hEOne
  have hmax : max 1 |((eval z F : ℤ) : ℝ)| ≤ (1 + T) * E ^ D :=
    max_le (by nlinarith) (by nlinarith)
  unfold ArithmeticCore.integerLogHeight
  calc Real.log (max 1 |((eval z F : ℤ) : ℝ)|) ≤ Real.log ((1 + T) * E ^ D) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = D * B + Real.log (1 + T) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, hEEq, Real.log_exp]
        ring

private theorem mul_mem_weight_at_most4 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} {F G : CoordPolynomial K dep} (hF : F ∈ weightAtMost p dep K ω γ) (hG : G ∈ weightAtMost p dep K ω γ') :
    F * G ∈ weightAtMost p dep K ω (γ + γ') := by
  classical
  rw [weightAtMost, mem_restrictSupport_iff] at hF hG ⊢
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul F G (Finset.mem_coe.mp hm))
  have h₁ : indexWeight p ω m₁ ≤ γ := hF (Finset.mem_coe.mpr hm₁)
  have h₂ : indexWeight p ω m₂ ≤ γ' := hG (Finset.mem_coe.mpr hm₂)
  change indexWeight p ω (m₁ + m₂) ≤ γ + γ'
  simp only [indexWeight, map_add] at h₁ h₂ ⊢
  exact add_le_add h₁ h₂

private theorem mem_weight_at_most_of_le29 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : CoordPolynomial K dep} (hF : F ∈ weightAtMost p dep K ω γ) : F ∈ weightAtMost p dep K ω γ' := by
  rw [weightAtMost, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show indexWeight p ω m ≤ γ from hF hm).trans h

private theorem wittVariables_coeff_zero_eq_X2 {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : CoordIndex (fun _ : ι => 2), v.1 = (l, 0) ∧
      (wittVariables p (fun _ : ι => 2) K l).coeff 0 = (X v : CoordPolynomial K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [wittVariables, WittVector.coeff_mk]⟩

private theorem frobenius_lift_X_mem_weight_at_most9 {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => 2) K (X l) ∈ weightAtMost p (fun _ : ι => 2) K 1 1 := by
  obtain ⟨v, hWitness, hu⟩ := wittVariables_coeff_zero_eq_X2 (p := p) (K := K) l
  rw [wittFrobeniusSubstitution, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, X_pow_eq_monomial, weightAtMost,
    mem_restrictSupport_iff]
  intro m hm
  have hm' := support_monomial_subset (Finset.mem_coe.mp hm)
  rw [Finset.mem_singleton] at hm'
  subst hm'
  change indexWeight p 1 _ ≤ 1
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [indexWeight, coordWeight, Pi.one_apply, one_mul, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp), hWitness, nsmul_eq_mul]
  field_simp
  simp

private theorem mem_weightAtMost_of_uniform_weight {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {c γ : ℝ} {T : ι → Prop} {F : CoordPolynomial K dep} (hF : F ∈ weightAtMost p dep K 1 γ)
    (hT : ∀ v ∈ F.vars, T v.1.1) (hω : ∀ l, T l → ω l = c) (hc : 0 ≤ c) :
    F ∈ weightAtMost p dep K ω (c * γ) := by
  rw [weightAtMost, mem_restrictSupport_iff] at hF ⊢
  intro m hm
  have h₁ : indexWeight p 1 m ≤ γ := hF hm
  have h₂ : indexWeight p ω m = c * indexWeight p 1 m := by
    simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hWitness => ?_
    rw [hω _ (hT v ((mem_vars_iff_mem_support v).2 ⟨m, Finset.mem_coe.mp hm, hWitness⟩))]
    simp only [Pi.one_apply]
    ring
  change indexWeight p ω m ≤ c * γ
  rw [h₂]
  exact mul_le_mul_of_nonneg_left h₁ hc

private theorem aeval_integer_witt_point {p : ℕ} [Fact p.Prime] {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (integerWittPoint p K z) F = ((eval z F : ℤ) : WittVector p K) := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, integerWittPoint]

private theorem witt_int_cast_coeff_zero {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (n : ℤ) :
    (n : WittVector p K).coeff 0 = (n : K) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := K)) n

private theorem ev_frobenius_lift_x_eq_coeff_zero_pow {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : CoordinateFamily p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (wittFrobeniusSubstitution p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, hWitness, hu⟩ := wittVariables_coeff_zero_eq_X2 (p := p) (K := K) l
  rw [wittFrobeniusSubstitution, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, hWitness]

private theorem exists_auxiliary_polys_of_regular {𝒞 : Cone} {g e b : ℕ} (hRegular49 : 𝒞.WittLiftProperty g e b) (d : ℕ) :
    ∃ p₁ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d → CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) (PrimeCoordinates.PrimeFieldClosure p), (∀ j, 𝒞.IsPoint2 (x j)) →
        ∃ P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsAdmissibleForms p g e b P ∧
          ∀ j, ∃ f, ev (PrimeCoordinates.PrimeFieldClosure p) _ (x j) (P f) ≠ 0 := by
  obtain ⟨p₀, hp₀⟩ := hRegular49 d
  refine ⟨p₀, fun p _ hp x hx => ?_⟩
  obtain ⟨P, h₁, h₂, h₃⟩ := hp₀ p hp x hx
  exact ⟨P, ⟨h₁, h₃⟩, h₂⟩

private theorem isUnit_coeff_zero_of_dvd {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : CoordinateFamily p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

private theorem presentation_unit_compatibility {𝒞 : Cone} {d₀ d' g e b a a' k : ℕ} {a₀ : 𝒞.θ} {α : 𝒞.A}
    [DecidableEq (AtlasAssembly 𝒞 d₀ d')] (V : JacobianPresentation (AtlasAssembly 𝒞 d₀ d'))
    (hV : ∀ j, V.Δ * allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j ∈
      Ideal.span (Set.range V.eqn))
    (hsplit : splittingRootsExist) (hPrimeBound14 : rootGivesConePoint) {p₁ p₂ p₃ p₄ : ℕ}
    (hp₁ : ∀ (p : ℕ) [Fact p.Prime], p₁ < p →
      ∀ x : Fin d' → CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) (PrimeCoordinates.PrimeFieldClosure p), (∀ j, 𝒞.IsPoint2 (x j)) →
        ∃ P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsAdmissibleForms p g e b P ∧
          ∀ j, ∃ f, ev (PrimeCoordinates.PrimeFieldClosure p) _ (x j) (P f) ≠ 0)
    (hp₂ : ∀ (p : ℕ) [Fact p.Prime], p₂ < p → a * b ≤ p →
      ∀ P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsAdmissibleForms p g e b P →
        ∀ c : Bool, ∃ R, IsNormLiftPoly (d₀ := d₀) (d' := d') p g a b a' a₀ c P R)
    (hp₃ : ∀ (p : ℕ) [Fact p.Prime], p₃ < p → a * b ≤ p →
      ∀ (P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth), 𝒞.IsAdmissibleForms p g e b P →
      ∀ R R' : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d'),
        IsNormLiftPoly p g a b a' a₀ true P R → IsNormLiftPoly p g a b a' a₀ false P R' →
        ∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S),
          (∀ i, aeval x (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
          IsUnit ((aeval x (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
          ev (PrimeCoordinates.PrimeFieldClosure p) _ x (wittFrobeniusSubstitution p _ _ (X (stageFactor 1)) * R) =
            ev (PrimeCoordinates.PrimeFieldClosure p) _ x (wittFrobeniusSubstitution p _ _ (X (stageFactor 0)) * R'))
    (hp₄ : ∀ (p : ℕ) [Fact p.Prime], p₄ < p → a * b ≤ p →
      ∀ (P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth), 𝒞.IsAdmissibleForms p g e b P →
      ∀ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (constantDepthTwo 𝒞 d₀ d'), IsNormLiftPoly p g a b a' a₀ true P R →
      ∀ (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') (PrimeCoordinates.PrimeFieldClosure p))
        (ρ : Fin d' → WittVector p (PrimeCoordinates.PrimeFieldClosure p)),
        (∀ i, aeval x (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0) →
        IsUnit ((aeval x (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) →
        (extMinpoly true).map (evalAtPoint3 x) = ∏ σ, (Polynomial.X - Polynomial.C (ρ σ)) →
        (∀ σ, ∃ f, ev (PrimeCoordinates.PrimeFieldClosure p) _ (copyPointAt true x (ρ σ)) (P f) ≠ 0) →
        ev (PrimeCoordinates.PrimeFieldClosure p) _ x R ≠ 0)
    (ζ : AtlasAssembly 𝒞 d₀ d' → ℤ)
    (hζ : ∀ i, eval ζ (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0)
    (τ : AtlasAssembly 𝒞 d₀ d' → ℝ) (τ₀ : ℝ) (hτ : ∀ l, InComponent true l → τ l = τ₀) (hTauNonneg12 : 0 ≤ τ₀)
    (hk₁ : p₁ ≤ k) (hk₂ : p₂ ≤ k) (hk₃ : p₃ ≤ k) (hk₄ : p₄ ≤ k) (hab : a * b ≤ k)
    (hka : a' + 2 ≤ k) (p : ℕ) [Fact p.Prime] (hkp : k < p)
    (hM : ¬ (p : ℤ) ∣ eval ζ (V.Δ * nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)) :
    ∃ P R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : AtlasAssembly 𝒞 d₀ d' => 2),
      P ∈ weightAtMost p _ _ 1 k ∧ R ∈ weightAtMost p _ _ 1 k ∧ P ∈ weightAtMost p _ _ τ (a' * τ₀) ∧
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) ζ) P ≠ 0 ∧
      ∀ (S : Type) [Field S] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S),
        (V.mulDelta (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).IsPoint2 x →
        ev (PrimeCoordinates.PrimeFieldClosure p) _ x P = ev (PrimeCoordinates.PrimeFieldClosure p) _ x (wittFrobeniusSubstitution p _ _ (X (stageFactor 2)) * R) := by
  classical
  set x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') (PrimeCoordinates.PrimeFieldClosure p) := integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) ζ with hx
  have hEqns : ∀ i, aeval x (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' i) = 0 := by
    intro i
    rw [hx, aeval_integer_witt_point, hζ i, Int.cast_zero]
  have hnd : ¬ (p : ℤ) ∣ eval ζ (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α) := by
    intro h
    apply hM
    rw [eval_mul]
    exact Dvd.dvd.mul_left h _
  have hunit : IsUnit ((aeval x (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff 0) := by
    rw [hx, aeval_integer_witt_point, witt_int_cast_coeff_zero, isUnit_iff_ne_zero]
    intro h
    exact hnd ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p _).mp h)
  have hDivisible : (X (den true) : CoordPoly 𝒞 d₀ d') ∣
      nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold nondegeneracyPoly
    exact ((((((dvd_mul_right _ _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
  have hMinpolyProp : homogenizeAll (resultantDet (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true) d'
      (aeval (coordinatePolynomial2 true) (𝒞.Δ α))) ∣ nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α := by
    unfold nondegeneracyPoly
    exact (dvd_mul_left _ _).mul_right _
  have hden : IsUnit ((x (den true)).coeff 0) := by
    have := isUnit_coeff_zero_of_dvd hDivisible x hunit
    rwa [aeval_X] at this
  have hΔ := isUnit_coeff_zero_of_dvd hMinpolyProp x hunit
  obtain ⟨ρ, hρ, -, -⟩ := hsplit 𝒞 d₀ d' a₀ α true p (PrimeCoordinates.PrimeFieldClosure p) x hunit
  have hEvalAll : ∀ σ, ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true).map (evalAtPoint3 x)).eval
      (ρ σ) = 0 := by
    intro σ
    rw [hρ, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
  have hy : ∀ σ, 𝒞.IsPoint2 (copyPointAt true x (ρ σ)) := fun σ =>
    hPrimeBound14 𝒞 d₀ d' g α p (PrimeCoordinates.PrimeFieldClosure p) x (ρ σ) (fun i => hEqns (Sum.inl (true, i))) hden hΔ
      (hEvalAll σ)
  obtain ⟨P, hPConditions, hPSpec⟩ := hp₁ p (by omega) (fun σ => copyPointAt true x (ρ σ)) hy
  have hab' : a * b ≤ p := by omega
  obtain ⟨R, hR⟩ := hp₂ p (by omega) hab' P hPConditions true
  obtain ⟨R', hR'⟩ := hp₂ p (by omega) hab' P hPConditions false
  have hkLarge : ((a' : ℝ) + 2) ≤ k := by exact_mod_cast hka
  refine ⟨R, wittFrobeniusSubstitution p _ _ (X (stageFactor 4)) * wittFrobeniusSubstitution p _ _ (X (stageFactor 3)) * R' +
    wittFrobeniusSubstitution p _ _ (X (stageFactor 5)) * R, ?_, ?_, ?_, ?_, ?_⟩
  · exact mem_weight_at_most_of_le29 (by linarith) hR.1
  · have h4 := frobenius_lift_X_mem_weight_at_most9 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (stageFactor 4 : AtlasAssembly 𝒞 d₀ d')
    have h3 := frobenius_lift_X_mem_weight_at_most9 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (stageFactor 3 : AtlasAssembly 𝒞 d₀ d')
    have h5 := frobenius_lift_X_mem_weight_at_most9 (p := p) (K := PrimeCoordinates.PrimeFieldClosure p) (stageFactor 5 : AtlasAssembly 𝒞 d₀ d')
    refine Submodule.add_mem _ ?_ ?_
    · exact mem_weight_at_most_of_le29 (by linarith) (mul_mem_weight_at_most4 (mul_mem_weight_at_most4 h4 h3) hR'.1)
    · exact mem_weight_at_most_of_le29 (by linarith) (mul_mem_weight_at_most4 h5 hR.1)
  · rw [mul_comm]
    exact mem_weightAtMost_of_uniform_weight hR.1 hR.2.1 hτ hTauNonneg12
  · exact hp₄ p (by omega) hab' P hPConditions R hR x ρ hEqns hunit hρ hPSpec
  · intro S _ _ y hy'
    have : CharP S p :=
      charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
    obtain ⟨heq, hu⟩ := hy'
    have hu' : IsUnit ((aeval y (V.Δ * nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)).coeff
        0) := hu
    have hDeltaNe : aeval y V.Δ ≠ 0 := by
      intro h0
      have := isUnit_coeff_zero_of_dvd (dvd_mul_right V.Δ _) y hu'
      rw [h0, WittVector.zero_coeff] at this
      exact not_isUnit_zero this
    have hUy := isUnit_coeff_zero_of_dvd (dvd_mul_left _ V.Δ) y hu'
    have hEvalZero : ∀ j, aeval y (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 := by
      intro j
      have hle : Ideal.span (Set.range V.eqn) ≤ RingHom.ker (aeval y).toRingHom :=
        Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (heq i))
      have h0 : aeval y (V.Δ * allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a' j) = 0 :=
        RingHom.mem_ker.mp (hle (hV j))
      rw [map_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hDeltaNe
    have hNormEq35 := hp₃ p (by omega) hab' P hPConditions R R' hR hR' S y hEvalZero hUy
    have h1 := hEvalZero (Sum.inr (Sum.inr 1))
    have h2 := hEvalZero (Sum.inr (Sum.inr 2))
    simp only [allEquations, stageEquation, map_sub, map_mul, map_add, aeval_X, map_one] at h1 h2
    have hCoeffMul : (y (stageFactor 0)).coeff 0 = (y (stageFactor 2)).coeff 0 * (y (stageFactor 3)).coeff 0 := by
      rw [← WittVector.mul_coeff_zero, sub_eq_zero.mp h1]
    have h2' : (y (stageFactor 4)).coeff 0 * (y (stageFactor 1)).coeff 0 +
        (y (stageFactor 5)).coeff 0 * (y (stageFactor 2)).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, ← WittVector.mul_coeff_zero, ← WittVector.add_coeff_zero,
        sub_eq_zero.mp h2, WittVector.one_coeff_zero]
    have hCoeffEq : ((y (stageFactor 4)).coeff 0) ^ p * ((y (stageFactor 1)).coeff 0) ^ p +
        ((y (stageFactor 5)).coeff 0) ^ p * ((y (stageFactor 2)).coeff 0) ^ p = 1 := by
      rw [← mul_pow, ← mul_pow, ← add_pow_char, h2', one_pow]
    have h0p : ((y (stageFactor 0)).coeff 0) ^ p =
        ((y (stageFactor 2)).coeff 0) ^ p * ((y (stageFactor 3)).coeff 0) ^ p := by
      rw [hCoeffMul, mul_pow]
    simp only [map_mul, map_add, ev_frobenius_lift_x_eq_coeff_zero_pow] at hNormEq35 ⊢
    linear_combination (-(ev (PrimeCoordinates.PrimeFieldClosure p) _ y R)) * hCoeffEq +
      ((y (stageFactor 4)).coeff 0) ^ p * hNormEq35 +
      ((y (stageFactor 4)).coeff 0) ^ p * (ev (PrimeCoordinates.PrimeFieldClosure p) _ y R') * h0p

private theorem aeval_intCast_eq_eval2 {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (fun l => (z l : K)) F = ((eval z F : ℤ) : K) := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => simp [hF, hG]
  | mul_X F l hF => simp [hF]

private theorem integer_log_height_nonneg7 (x : ℤ) : 0 ≤ ArithmeticCore.integerLogHeight x := Real.log_nonneg (le_max_left _ _)

private theorem integerLogHeight_of_pos2 {x : ℤ} (hx : 0 < x) : ArithmeticCore.integerLogHeight x = Real.log ((x : ℤ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  unfold ArithmeticCore.integerLogHeight
  rw [abs_of_pos (by linarith), max_eq_right h1]

private theorem theta_height_bound_with_discriminant (hL : WittChartCoordinateHeightBound) (hS : HasTriangularDecomposition) (hsplit : splittingRootsExist)
    (hnorm : normLiftExists) (hNormEq35 : liftsAgreeOnStage) (hnz : normLiftNonvanishing)
    (hPrimeBound14 : rootGivesConePoint) (hAux65 : stageHeightBound) (hcone : weightedHeightBound)
    (𝒞 : Cone) (g e b : ℕ) (hg : 0 < g) (hRegular49 : 𝒞.WittLiftProperty g e b) (d : ℕ) (ε : ℝ) (hε : 0 < ε)
    (d₀ d' : ℕ) (a₀ : 𝒞.θ) (α : 𝒞.A) :
    ∃ coeffs22 : ℝ, ∀ (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
      [Algebra L L'], finrank ℚ L = d₀ → finrank ℚ L' = d' → d' ≤ d →
      ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'), IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.combineConeCoordinates t y) G = 0) → aeval (𝒞.combineConeCoordinates t y) (𝒞.Δ α) ≠ 0 →
      t a₀ ≠ 0 →
      g * logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / finrank ℚ L' ≤
        (e + ε) * logHeight t / finrank ℚ L +
          (g * (Real.log |(discr L : ℝ)| / finrank ℚ L) + coeffs22) := by
  classical
  obtain ⟨a₁, ha₁⟩ := hAux65 𝒞 g e d ε hg hε
  set a : ℕ := max a₁ 1 with haDef
  have ha : (1 : ℝ) ≤ a := by exact_mod_cast le_max_right a₁ 1
  obtain ⟨C₁, hC₁⟩ := hcone 𝒞
  obtain ⟨a', p₂, hp₂⟩ := hnorm 𝒞 d₀ d' g e b a a₀
  obtain ⟨p₃, hp₃⟩ := hNormEq35 𝒞 d₀ d' g e b a a' a₀ α
  obtain ⟨p₄, hp₄⟩ := hnz 𝒞 d₀ d' g e b a a' a₀ α
  obtain ⟨p₁, hp₁⟩ := exists_auxiliary_polys_of_regular hRegular49 d'
  obtain ⟨C, hC⟩ := ha₁ a (le_max_left _ _) d₀ d' a' a₀ α
  obtain ⟨m, V, -, hNotSupp, hChange⟩ := hS (AtlasAssembly 𝒞 d₀ d') (EquationIndex 𝒞 d')
    (allEquations (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g e a a')
  set constMax : ℝ := max C 1
  have hOneLeConst2 : 1 ≤ constMax := le_max_right _ _
  have hCLeConst : C ≤ constMax := le_max_left _ _
  set V' : Fin m → JacobianPresentation (AtlasAssembly 𝒞 d₀ d') :=
    fun s => (V s).mulDelta (nondegeneracyPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') a₀ α)
  set k : ℕ := (1 + a * b + (a' + 2) + p₁ + p₂ + p₃ + p₄) + ∑ s, ((V' s).Δ.totalDegree +
    ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊) with hk
  have hKPos : 0 < k := by omega
  set η : ℝ := ε * a / (32 * constMax) with hEtaDef2
  have hη : 0 < η := by positivity
  have hJ₀ := fun s => hL (AtlasAssembly 𝒞 d₀ d') (V' s) k hKPos η hη
  choose J₀ hJ₀ using hJ₀
  set J₁ : ℝ := ∑ s, |J₀ s| + 4 * a' * constMax / (ε * a) + 1 with hJ₁
  have hSumNonneg : 0 ≤ ∑ s, |J₀ s| := Finset.sum_nonneg fun s _ => abs_nonneg _
  refine ⟨max C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1), ?_⟩
  intro L L' _ _ _ _ _ hDegree hDegreeBound hd' t y hadj hrel hα ht
  have hDegPos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hHeightNonneg : 0 ≤ logHeight t / finrank ℚ L := div_nonneg (logHeight_nonneg _) hDegPos.le
  have hdisc : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) hDegPos.le
    have h := discr_ne_zero L
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs h
    exact_mod_cast this
  by_cases hIndexJ : logHeight t / finrank ℚ L ≤ J₁
  · have h1 := hC₁ L L' t y hrel
    rw [mul_div_assoc] at h1
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    have hK1Nonneg : (0 : ℝ) ≤ 𝒞.k₁ := Nat.cast_nonneg _
    have h2 : (g : ℝ) * (logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / finrank ℚ L') ≤
        g * (𝒞.k₁ * J₁ + |C₁|) := by
      refine mul_le_mul_of_nonneg_left (h1.trans ?_) hg0
      gcongr
      exact le_abs_self _
    have h3 : 0 ≤ (e + ε) * logHeight t / finrank ℚ L := by
      rw [mul_div_assoc]; exact mul_nonneg (by positivity) hHeightNonneg
    have h4 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg0 hdisc
    have h5 := le_max_right C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1)
    rw [mul_div_assoc]
    nlinarith
  · push Not at hIndexJ
    by_contra hNoPair
    push Not at hNoPair
    have hWitness : (e + ε) * (logHeight t / d₀) + g * (Real.log |(discr L : ℝ)| / d₀) + C <
        g * (logHeight (fun f => aeval (𝒞.combineConeCoordinates t y) (𝒞.W f)) / d') := by
      rw [← hDegree, ← hDegreeBound]
      rw [mul_div_assoc, mul_div_assoc] at hNoPair
      linarith [le_max_left C (g * 𝒞.k₁ * J₁ + g * |C₁| + 1)]
    obtain ⟨ζ, hZetaZero, hEvalNeZero, hZetaMem, hZetaUpper, hZetaEstimate, hZetaBound⟩ :=
      hC L L' hDegree hDegreeBound hd' t y hadj hrel hα ht hWitness
    rw [hDegree] at hIndexJ hHeightNonneg
    set J : ℝ := logHeight t / d₀ with hJDef2
    obtain ⟨s, hS2, hDeltaRatNe⟩ := hChange ℚ (fun l => (ζ l : ℚ)) (by
      intro j; rw [aeval_intCast_eq_eval2, hZetaZero j, Int.cast_zero])
    have hEvalEqnZero : ∀ i, eval ζ ((V s).eqn i) = 0 := by
      intro i; have := hS2 i; rw [aeval_intCast_eq_eval2] at this; exact_mod_cast this
    have hEvalDeltaNe : eval ζ (V s).Δ ≠ 0 := by
      intro h; apply hDeltaRatNe; rw [aeval_intCast_eq_eval2, h, Int.cast_zero]
    set J' : ℝ := 8 * constMax * (J + 1) with hJ'
    have hJ1 : 1 ≤ J + 1 := by linarith
    have hConstLe : constMax ≤ constMax * (J + 1) := le_mul_of_one_le_right (by linarith) hJ1
    have hJLe : J + 1 ≤ J' :=
      (one_mul (J + 1)).symm.le.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have hEightLeJPrime : 8 ≤ J' := by
      have := mul_le_mul_of_nonneg_left hConstLe (show (0 : ℝ) ≤ 8 by norm_num)
      rw [hJ']; linarith
    set τ₀ : ℝ := (ArithmeticCore.integerLogHeight (ζ (den true)) + constMax) / J' with hTauNonneg12
    have hTauEq : τ₀ * J' = ArithmeticCore.integerLogHeight (ζ (den true)) + constMax := div_mul_cancel₀ _ (by linarith)
    have hHeightBound := integer_log_height_nonneg7 (ζ (den true))
    have hTauNonneg : 0 ≤ τ₀ := div_nonneg (by linarith) (by linarith)
    set τ : AtlasAssembly 𝒞 d₀ d' → ℝ := fun l => if InComponent true l then τ₀ else 1 / 4 with hτ
    have hHeightLe : ∀ l, ArithmeticCore.integerLogHeight (ζ l) ≤ constMax * (J + 1) := fun l =>
      (hZetaUpper l).trans (mul_le_mul_of_nonneg_right hCLeConst (by linarith))
    have hJ0 := hJ₀ s J' ζ τ (stageFactor 2) (a' * τ₀) (eval ζ (V' s).Δ) ?_ ?_ ?_ hZetaMem
      (by positivity) ?_ dvd_rfl ?_ ?_
    · rw [integerLogHeight_of_pos2 hZetaMem] at hJ0
      have hEtaEq : η * J' = ε * a * (J + 1) / 4 := by
        rw [hEtaDef2, hJ']; field_simp; ring
      have h1 : ((a' : ℝ) * τ₀ + η) * J' = a' * (ArithmeticCore.integerLogHeight (ζ (den true)) + constMax) +
          ε * a * (J + 1) / 4 := by
        rw [add_mul, mul_assoc, hTauEq, hEtaEq]
      rw [h1] at hJ0
      have hEpsAPos : 0 < ε * a := by positivity
      have h2 : 4 * a' * constMax / (ε * a) < J - 1 := by linarith
      rw [div_lt_iff₀ hEpsAPos] at h2
      linarith
    · have : J₀ s ≤ ∑ s, |J₀ s| := (le_abs_self _).trans
        (Finset.single_le_sum (f := fun s => |J₀ s|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ s))
      have : 0 ≤ 4 * a' * constMax / (ε * a) := by positivity
      linarith
    · intro l
      by_cases hl : InComponent true l
      · simp only [hτ, hl, ↓reduceIte]
        refine ⟨?_, hTauNonneg, ?_⟩
        · rw [hTauEq]; linarith [hZetaEstimate l hl, hCLeConst]
        · rw [div_le_iff₀ (by linarith), hJ']
          linarith [hHeightLe (den true)]
      · simp only [hτ, hl, ↓reduceIte]
        refine ⟨?_, by norm_num, le_rfl⟩
        rw [hJ']
        linarith [hHeightLe l]
    · intro i; exact hEvalEqnZero i
    · change eval ζ ((V s).Δ * nondegeneracyPoly a₀ α) ≠ 0
      rw [eval_mul]; exact mul_ne_zero hEvalDeltaNe hEvalNeZero
    · have hB : 0 ≤ constMax * (J + 1) := mul_nonneg (by linarith) (by linarith)
      have hDeltaBound := integer_log_height_eval_le (V' s).Δ ζ _ hB hHeightLe
      have hDeltaSize : ((V' s).Δ.totalDegree : ℝ) +
          Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) ≤ k := by
        have h1 := Finset.single_le_sum (f := fun s => (V' s).Δ.totalDegree +
          ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
        have h2 := Nat.le_ceil (Real.log (1 + ∑ n ∈ (V' s).Δ.support,
          |(((V' s).Δ.coeff n : ℤ) : ℝ)|))
        have h3 : (V' s).Δ.totalDegree + ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support,
            |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊ ≤ k := by
          omega
        have h4 : (((V' s).Δ.totalDegree + ⌈Real.log (1 + ∑ n ∈ (V' s).Δ.support,
            |(((V' s).Δ.coeff n : ℤ) : ℝ)|)⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast h3
        push_cast at h4
        linarith
      have hs0 : 0 ≤ ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)| :=
        Finset.sum_nonneg (fun n _ => abs_nonneg _)
      have hLogNonneg : 0 ≤ Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) :=
        Real.log_nonneg (by linarith)
      have hDegNonneg : (0 : ℝ) ≤ (V' s).Δ.totalDegree := Nat.cast_nonneg _
      have hConstJLe : constMax * (J + 1) ≤ J' := by rw [hJ']; linarith
      have e1 := mul_le_mul_of_nonneg_left hConstJLe hDegNonneg
      have e2 : Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) ≤
          Real.log (1 + ∑ n ∈ (V' s).Δ.support, |(((V' s).Δ.coeff n : ℤ) : ℝ)|) * J' :=
        le_mul_of_one_le_right hLogNonneg (by linarith)
      have hMulLe := mul_le_mul_of_nonneg_right hDeltaSize (show (0 : ℝ) ≤ J' by linarith)
      linarith
    · intro p _ hkp hP
      exact presentation_unit_compatibility (V s) (hNotSupp s) hsplit hPrimeBound14 hp₁ hp₂ hp₃ hp₄ ζ hZetaZero τ τ₀
        (fun l hl => by simp only [hτ, hl, ↓reduceIte]) hTauNonneg (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) p hkp hP

theorem cone_height_discriminant_bound : mainAssembly := by
  intro hL hS hsplit hnorm hNormEq35 hnz hPrimeBound14 hAux65 hgen hcone 𝒞 g e b hg hRegular49 d ε hε
  have key := theta_height_bound_with_discriminant hL hS hsplit hnorm hNormEq35 hnz hPrimeBound14 hAux65 hcone 𝒞 g e b hg hRegular49 d ε hε
  choose coeffs22 hCs using key
  refine ⟨∑ i : Fin (d + 1) × Fin (d + 1) × 𝒞.θ × 𝒞.A, |coeffs22 i.1 i.2.1 i.2.2.1 i.2.2.2|,
    hgen 𝒞 g e d ε _ ?_⟩
  intro L L' _ _ _ _ _ hd' t y hadj hrel hΔ ht
  obtain ⟨α, hα⟩ := hΔ
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, t a₀ ≠ 0 := by
    by_contra h; push Not at h; exact ht (funext h)
  have hd₀ : finrank ℚ L ≤ finrank ℚ L' :=
    LinearMap.finrank_le_finrank_of_injective
      (f := (algebraMap L L').toRatAlgHom.toLinearMap) (algebraMap L L').injective
  have h1 := hCs (finrank ℚ L) (finrank ℚ L') a₀ α L L' rfl rfl hd' t y hadj hrel hα ha₀
  refine h1.trans ?_
  gcongr
  exact (le_abs_self _).trans (Finset.single_le_sum
    (f := fun i : Fin (d + 1) × Fin (d + 1) × 𝒞.θ × 𝒞.A => |coeffs22 i.1 i.2.1 i.2.2.1 i.2.2.2|)
    (fun _ _ => abs_nonneg _)
    (Finset.mem_univ (⟨finrank ℚ L, by omega⟩, ⟨finrank ℚ L', by omega⟩, a₀, α)))

end ArithmeticCore.AbelianHeights2
