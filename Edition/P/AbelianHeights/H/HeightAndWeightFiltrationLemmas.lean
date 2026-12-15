/- Reading edition
Collects estimates for logarithmic heights of integer polynomial values, monotonicity of
weight filtrations and boundedness predicates, and specialises the existence of explicit
forms to fewer points.
-/

module
public import P.AbelianHeights.M.MarkedChartSystemComputableBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.HeightWeightLemmas

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials

theorem integer_log_height_eval_le2 {ι : Type} (F : MvPolynomial ι ℤ) (z : ι → ℤ) (B : ℝ) (hB : 0 ≤ B)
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

theorem log_coeff_sum_le_of_bounded2 {ι : Type} [Fintype ι] (D : MvPolynomial ι ℤ)
    (s : ℕ) (hι : Fintype.card ι ≤ s) (hIndexWeightEq : D.totalDegree ≤ s) (hc : ∀ m, |D.coeff m| ≤ s) :
    Real.log (1 + ∑ m ∈ D.support, |((D.coeff m : ℤ) : ℝ)|) ≤ s * (s + 1) := by
  classical
  have hle : ∀ m ∈ D.support, ∀ i, m i ≤ s := fun m hm i =>
    ((monomial_le_degreeOf i hm).trans (degreeOf_le_totalDegree D i)).trans hIndexWeightEq
  have hcard : D.support.card ≤ (s + 1) ^ s := by
    have h1 : D.support.card ≤ (Finset.univ : Finset (ι → Fin (s + 1))).card := by
      refine Finset.card_le_card_of_injOn (fun m i => (⟨min (m i) s, by omega⟩ : Fin (s + 1)))
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
      intro m hm m' hm' h
      ext i
      have h2 := congrArg Fin.val (congrFun h i)
      simp only at h2
      rwa [min_eq_left (hle m hm i), min_eq_left (hle m' hm' i)] at h2
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h1
    exact h1.trans (Nat.pow_le_pow_right (by omega) hι)
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hsum : ∑ m ∈ D.support, |((D.coeff m : ℤ) : ℝ)| ≤ (s + 1 : ℝ) ^ s * s := by
    calc _ ≤ ∑ _m ∈ D.support, (s : ℝ) := Finset.sum_le_sum fun m _ => by
          rw [← Int.cast_abs]; exact_mod_cast hc m
      _ = D.support.card * s := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (s + 1 : ℝ) ^ s * s := by gcongr; exact_mod_cast hcard
  have hPowOne : (1 : ℝ) ≤ (s + 1) ^ s := one_le_pow₀ (by linarith)
  have hPowSucc : 1 + (s + 1 : ℝ) ^ s * s ≤ (s + 1 : ℝ) ^ (s + 1) := by
    rw [pow_succ]; nlinarith
  have hLogLe : Real.log (s + 1 : ℝ) ≤ s := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s + 1 by positivity)
    linarith
  have hSumNonneg : 0 ≤ ∑ m ∈ D.support, |((D.coeff m : ℤ) : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc Real.log (1 + ∑ m ∈ D.support, |((D.coeff m : ℤ) : ℝ)|)
      ≤ Real.log ((s + 1 : ℝ) ^ (s + 1)) := Real.log_le_log (by linarith) (by linarith)
    _ = (s + 1) * Real.log (s + 1) := by rw [Real.log_pow]; push_cast; ring
    _ ≤ (s + 1) * s := by gcongr
    _ = s * (s + 1) := by ring
theorem mul_mem_weightAtMost {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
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

theorem mem_weight_at_most_mono8 {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') {F : CoordPolynomial K dep} (hF : F ∈ weightAtMost p dep K ω γ) : F ∈ weightAtMost p dep K ω γ' := by
  rw [weightAtMost, mem_restrictSupport_iff] at hF ⊢
  exact fun m hm => (show indexWeight p ω m ≤ γ from hF hm).trans h

theorem exists_witt_variables_coeff_zero_eq_X {p : ℕ} {ι K : Type} [Field K] (l : ι) :
    ∃ v : CoordIndex (fun _ : ι => 2), v.1 = (l, 0) ∧
      (wittVariables p (fun _ : ι => 2) K l).coeff 0 = (X v : CoordPolynomial K fun _ : ι => 2) :=
  ⟨⟨(l, 0), by norm_num⟩, rfl, by simp [wittVariables, WittVector.coeff_mk]⟩

theorem frobenius_lift_X_mem_weight_at_most_one6 {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => 2) K (X l) ∈ weightAtMost p (fun _ : ι => 2) K 1 1 := by
  obtain ⟨v, hWitness, hu⟩ := exists_witt_variables_coeff_zero_eq_X (p := p) (K := K) l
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

theorem mem_weight_at_most_of_const_on_vars {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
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

theorem aeval_integer_witt_point2 {p : ℕ} [Fact p.Prime] {ι K : Type} [CommRing K] (z : ι → ℤ)
    (F : MvPolynomial ι ℤ) : aeval (integerWittPoint p K z) F = ((eval z F : ℤ) : WittVector p K) := by
  induction F using MvPolynomial.induction_on with
  | C n => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, integerWittPoint]

theorem int_cast_coeff_zero {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (n : ℤ) :
    (n : WittVector p K).coeff 0 = (n : K) :=
  map_intCast (WittVector.constantCoeff (p := p) (R := K)) n

theorem ev_frobenius_X {p : ℕ} {ι S K : Type} [Field K] [CommRing S]
    [Algebra K S] (x : CoordinateFamily p ι S) (l : ι) :
    ev K (fun _ : ι => 2) x (wittFrobeniusSubstitution p (fun _ : ι => 2) K (X l)) = (x l).coeff 0 ^ p := by
  obtain ⟨v, hWitness, hu⟩ := exists_witt_variables_coeff_zero_eq_X (p := p) (K := K) l
  rw [wittFrobeniusSubstitution, aeval_X, hu, show (2 : ℕ) - 1 = 1 from rfl, pow_one, map_pow, ev, aeval_X, hWitness]

theorem is_unit_aeval_coeff_zero_of_dvd {p : ℕ} [Fact p.Prime] {ι S : Type} [CommRing S]
    {F G : MvPolynomial ι ℤ} (hFG : F ∣ G) (y : CoordinateFamily p ι S) (h : IsUnit ((aeval y G).coeff 0)) :
    IsUnit ((aeval y F).coeff 0) := by
  obtain ⟨H, rfl⟩ := hFG
  rw [map_mul, WittVector.mul_coeff_zero] at h
  exact isUnit_of_mul_isUnit_left h

theorem integerLogHeight_nonneg (x : ℤ) : 0 ≤ ArithmeticCore.integerLogHeight x := Real.log_nonneg (le_max_left _ _)

theorem integer_log_height_of_pos {x : ℤ} (hx : 0 < x) : ArithmeticCore.integerLogHeight x = Real.log ((x : ℤ) : ℝ) := by
  have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  unfold ArithmeticCore.integerLogHeight
  rw [abs_of_pos (by linarith), max_eq_right h1]


theorem exists_forms_of_large_prime_le {𝒞 : Cone} {g e b : ℕ} {p₀ : ℕ → ℕ}
    (hPrimeAdmissible : 𝒞.RegularFunctionsWithPrimeBound g e b p₀) {d d' : ℕ} (hd : d' ≤ d) (hd' : 0 < d') :
    ∀ (p : ℕ) [Fact p.Prime], p₀ d < p →
      ∀ x : Fin d' → CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) (PrimeCoordinates.PrimeFieldClosure p), (∀ j, 𝒞.IsPoint2 (x j)) →
        ∃ P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth, 𝒞.IsAdmissibleForms p g e b P ∧
          ∀ j, ∃ f, ev (PrimeCoordinates.PrimeFieldClosure p) _ (x j) (P f) ≠ 0 := by
  intro p _ hp x hx
  obtain ⟨P, h₁, h₂, h₃⟩ :=
    hPrimeAdmissible d p hp (fun j => x ⟨min (j : ℕ) (d' - 1), by omega⟩) (fun j => hx _)
  refine ⟨P, ⟨h₁, h₃⟩, fun j => ?_⟩
  obtain ⟨f, hf⟩ := h₂ ⟨j, by omega⟩
  have hj : (⟨min (j : ℕ) (d' - 1), by omega⟩ : Fin d') = j := Fin.ext (by simp; omega)
  exact ⟨f, by simpa [hj] using hf⟩

theorem isBounded_mono2 {𝒞 : Cone} {s s' : ℕ} (h : 𝒞.HasComplexityAtMost s) (hs : s ≤ s') :
    𝒞.HasComplexityAtMost s' := by
  obtain ⟨coneGenerators, q, h1, h2, h3, h4, h5, hValBounds, h7, hAuxBound, hGrowth, hAux, hExtraBound, h12, h13⟩ := h
  have hz : (s : ℤ) ≤ s' := by exact_mod_cast hs
  refine ⟨coneGenerators, q, h1, h2.trans hs,
    fun G hG => ⟨(h3 G hG).1.trans hs, fun a => ((h3 G hG).2 a).trans hz⟩,
    fun y => ⟨(h4 y).1, (h4 y).2.1, (h4 y).2.2.1.trans hs,
      fun k => ⟨((h4 y).2.2.2 k).1.trans hs, fun a => (((h4 y).2.2.2 k).2 a).trans hz⟩⟩,
    h5.trans hs, hValBounds.trans hs, h7.trans hs, hAuxBound.trans hs, fun y => (hGrowth y).trans hs, hAux.trans hs,
    fun f => ⟨(hExtraBound f).1.trans hs, fun a => ((hExtraBound f).2 a).trans hz⟩,
    fun α => ⟨(h12 α).1.trans hs, fun a => ((h12 α).2 a).trans hz⟩,
    fun α i => ⟨(h13 α i).1.trans hs, fun a => ((h13 α i).2 a).trans hz⟩⟩

theorem relationsBounded_mono {ι κ : Type} [Fintype ι] [Fintype κ]
    {ρ : κ → MvPolynomial ι ℤ} {s s' : ℕ} (h : isBoundedPolynomialFamily ρ s) (hs : s ≤ s') :
    isBoundedPolynomialFamily ρ s' := by
  have hz : (s : ℤ) ≤ s' := by exact_mod_cast hs
  exact ⟨h.1.trans hs, h.2.1.trans hs,
    fun j => ⟨(h.2.2 j).1.trans hs, fun a => ((h.2.2 j).2 a).trans hz⟩⟩

end ArithmeticCore.AbelianHeights2.HeightWeightLemmas
