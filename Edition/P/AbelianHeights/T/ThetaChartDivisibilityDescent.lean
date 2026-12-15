/- Reading edition
Relates abstract chart coordinates to analytic theta ratios and combines independence,
algebraic specialization and local divisibility hypotheses to derive the stated theta
conclusion.
-/

module
public import P.AbelianHeights.T.ThetaRatioLocalAlgebra
public import P.AbelianHeights.T.ThetaFunctionFieldRealization
public import P.AbelianHeights.A.AnalyticZeroSetsAreNull
public import P.AbelianHeights.A.AnalyticThetaPolynomialEvaluation

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory Filter Topology ThetaFunctionField

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F}
  {hM : 0 < M} {b : ThetaCharacteristic g M}

private abbrev thetaRatiosAt (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (b : ThetaCharacteristic g M)
    (z : Fin g → ℂ) : ThetaCharacteristic g M → ℂ :=
  fun c => thetaSeries M τ z c / thetaSeries M τ z b

private def chartRatio7 (hM : 0 < M) (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (b c : ThetaCharacteristic g M) : chartRing hM ρ b :=
  ⟨thetaRatio2 hM ρ c / thetaRatio2 hM ρ b, Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩

private def chartPolynomial2 (hM : 0 < M) (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (b : ThetaCharacteristic g M) (Q : MvPolynomial (ThetaCharacteristic g M) L) : chartRing hM ρ b :=
  aeval (chartRatio7 hM ρ b) Q

private theorem coordinate_images_ne_zero (hb : thetaRatio2 hM ρ b ≠ 0) :
    ρ (X b) ≠ 0 ∧ ρ (X (zeroCharacteristic hM)) ≠ 0 := by
  have h1 : ((thetaRatio2 hM ρ b : thetaFunctionField hM ρ) : F) ≠ 0 := fun h =>
    hb (Subtype.ext h)
  exact div_ne_zero_iff.mp h1

private theorem coe_chart_ratio_eq_div (hb : thetaRatio2 hM ρ b ≠ 0) (c : ThetaCharacteristic g M) :
    ((thetaRatio2 hM ρ c / thetaRatio2 hM ρ b : thetaFunctionField hM ρ) : F) =
      ρ (X c) / ρ (X b) := by
  have h0 := (coordinate_images_ne_zero hb).2
  change (ρ (X c) / ρ (X (zeroCharacteristic hM))) / (ρ (X b) / ρ (X (zeroCharacteristic hM))) = _
  exact div_div_div_cancel_right₀ h0 _ _

private theorem eventually_realize_chart_ratio (hS : AnalyticThetaCone i τ ρ) (hb : thetaRatio2 hM ρ b ≠ 0)
    (c : ThetaCharacteristic g M) :
    ∀ᶠ z in conullOpenFilter g, realizeSubfieldElement i τ (thetaRatio2 hM ρ c / thetaRatio2 hM ρ b) z =
      thetaSeries M τ z c / thetaSeries M τ z b := by
  filter_upwards [eventually_realize_eq_div hS (coordinate_images_ne_zero hb).1 (coe_chart_ratio_eq_div hb c)]
    with z hz
  change realizeFieldElement i τ ρ
    ((thetaRatio2 hM ρ c / thetaRatio2 hM ρ b : thetaFunctionField hM ρ) : F) z = _
  rw [hz.2]
  simp [thetaPolynomialEval2, evalThetaPolynomial]

private theorem eventually_realize_chart_polynomial (hS : AnalyticThetaCone i τ ρ) (hb : thetaRatio2 hM ρ b ≠ 0)
    (Q : MvPolynomial (ThetaCharacteristic g M) L) :
    ∀ᶠ z in conullOpenFilter g,
      realizeSubfieldElement i τ ((chartPolynomial2 hM ρ b Q : chartRing hM ρ b) : thetaFunctionField hM ρ) z =
        eval (thetaRatiosAt M τ b z) (map i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_realize_algebraMap (hM := hM) hS a] with z hz
    simpa [chartPolynomial2] using hz
  | add p q hp hq =>
    filter_upwards [hp, hq, eventually_realize_add hS (chartPolynomial2 hM ρ b p : thetaFunctionField hM ρ)
      (chartPolynomial2 hM ρ b q)] with z h1 h2 h3
    have : ((chartPolynomial2 hM ρ b (p + q) : chartRing hM ρ b) : thetaFunctionField hM ρ) =
        (chartPolynomial2 hM ρ b p : thetaFunctionField hM ρ) + chartPolynomial2 hM ρ b q := by
      simp [chartPolynomial2]
    rw [this, h3, h1, h2, map_add, eval_add]
  | mul_X p c hp =>
    filter_upwards [hp, eventually_realize_chart_ratio hS hb c,
      eventually_realize_mul hS (chartPolynomial2 hM ρ b p : thetaFunctionField hM ρ)
        (thetaRatio2 hM ρ c / thetaRatio2 hM ρ b)] with z h1 h2 h3
    have : ((chartPolynomial2 hM ρ b (p * X c) : chartRing hM ρ b) : thetaFunctionField hM ρ) =
        (chartPolynomial2 hM ρ b p : thetaFunctionField hM ρ) *
          (thetaRatio2 hM ρ c / thetaRatio2 hM ρ b) := by
      simp [chartPolynomial2, chartRatio7]
    rw [this, h3, h1, h2, map_mul, eval_mul, map_X, eval_X]

private theorem map_chartPolynomial_eq_eval (φ : chartRing hM ρ b →+* ℂ) (z₀ : Fin g → ℂ)
    (hPhiAlg2 : ∀ a : L, φ (algebraMap L (chartRing hM ρ b) a) = i a)
    (hPhiEval8 : ∀ c, φ (chartRatio7 hM ρ b c) = thetaSeries M τ z₀ c / thetaSeries M τ z₀ b)
    (Q : MvPolynomial (ThetaCharacteristic g M) L) :
    φ (chartPolynomial2 hM ρ b Q) = eval (thetaRatiosAt M τ b z₀) (map i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [chartPolynomial2, hPhiAlg2]
  | add p q hp hq => simp only [chartPolynomial2, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p c hp =>
    simp only [chartPolynomial2, map_mul, aeval_X, map_X, eval_X] at hp ⊢
    rw [hp, hPhiEval8]

private theorem exists_chart_polynomial_fraction (hb : thetaRatio2 hM ρ b ≠ 0) (r : thetaFunctionField hM ρ) :
    ∃ Qs denomPoly3 : MvPolynomial (ThetaCharacteristic g M) L,
      ((chartPolynomial2 hM ρ b denomPoly3 : chartRing hM ρ b) : thetaFunctionField hM ρ) ≠ 0 ∧
      r * (chartPolynomial2 hM ρ b denomPoly3 : chartRing hM ρ b) = chartPolynomial2 hM ρ b Qs := by
  have h0 := (coordinate_images_ne_zero hb).2
  have hNormOne : thetaRatio2 hM ρ (zeroCharacteristic hM) = 1 := Subtype.ext (div_self h0)
  obtain ⟨x, hx⟩ := r
  refine IntermediateField.adjoin_induction (F := L)
    (s := Set.range fun c => ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)))
    (p := fun x hx => ∃ Qs denomPoly3 : MvPolynomial (ThetaCharacteristic g M) L,
      ((chartPolynomial2 hM ρ b denomPoly3 : chartRing hM ρ b) : thetaFunctionField hM ρ) ≠ 0 ∧
      (⟨x, hx⟩ : thetaFunctionField hM ρ) * (chartPolynomial2 hM ρ b denomPoly3 : chartRing hM ρ b) =
        chartPolynomial2 hM ρ b Qs) ?_ ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨c, rfl⟩
    refine ⟨X c, X (zeroCharacteristic hM), ?_, ?_⟩
    · simp only [chartPolynomial2, aeval_X, chartRatio7, hNormOne]
      exact div_ne_zero one_ne_zero hb
    · simp only [chartPolynomial2, aeval_X, chartRatio7, hNormOne]
      change thetaRatio2 hM ρ c * (1 / thetaRatio2 hM ρ b) = thetaRatio2 hM ρ c / thetaRatio2 hM ρ b
      rw [mul_one_div]
  · intro a
    refine ⟨C a, 1, by simp [chartPolynomial2], ?_⟩
    simp only [chartPolynomial2, map_one, aeval_C, OneMemClass.coe_one, mul_one]
    rfl
  · rintro x y hx hy ⟨s₁, t₁, ht₁, h₁⟩ ⟨s₂, t₂, ht₂, h₂⟩
    refine ⟨s₁ * t₂ + s₂ * t₁, t₁ * t₂, ?_, ?_⟩
    · simp only [chartPolynomial2, map_mul, MulMemClass.coe_mul] at ht₁ ht₂ ⊢
      exact mul_ne_zero ht₁ ht₂
    · simp only [chartPolynomial2, map_mul, map_add, MulMemClass.coe_mul, AddMemClass.coe_add]
        at h₁ h₂ ⊢
      change ((⟨x, hx⟩ : thetaFunctionField hM ρ) + ⟨y, hy⟩) * _ = _
      linear_combination
        (↑(aeval (chartRatio7 hM ρ b) t₂) : thetaFunctionField hM ρ) * h₁ +
        (↑(aeval (chartRatio7 hM ρ b) t₁) : thetaFunctionField hM ρ) * h₂
  · rintro x hx ⟨s₁, t₁, ht₁, h₁⟩
    by_cases hs : ((chartPolynomial2 hM ρ b s₁ : chartRing hM ρ b) : thetaFunctionField hM ρ) = 0
    · refine ⟨0, 1, by simp [chartPolynomial2], ?_⟩
      have hx0 : (⟨x, hx⟩ : thetaFunctionField hM ρ) = 0 := by
        rw [hs] at h₁
        exact (mul_eq_zero.mp h₁).resolve_right ht₁
      change (⟨x, hx⟩ : thetaFunctionField hM ρ)⁻¹ * _ = _
      rw [hx0, inv_zero, zero_mul, chartPolynomial2, map_zero, ZeroMemClass.coe_zero]
    · refine ⟨t₁, s₁, hs, ?_⟩
      have hx0 : (⟨x, hx⟩ : thetaFunctionField hM ρ) ≠ 0 := by
        rintro h
        rw [h, zero_mul] at h₁
        exact hs h₁.symm
      change (⟨x, hx⟩ : thetaFunctionField hM ρ)⁻¹ * _ = _
      rw [← h₁, ← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
  · rintro x y hx hy ⟨s₁, t₁, ht₁, h₁⟩ ⟨s₂, t₂, ht₂, h₂⟩
    refine ⟨s₁ * s₂, t₁ * t₂, ?_, ?_⟩
    · simp only [chartPolynomial2, map_mul, MulMemClass.coe_mul] at ht₁ ht₂ ⊢
      exact mul_ne_zero ht₁ ht₂
    · simp only [chartPolynomial2, map_mul, MulMemClass.coe_mul] at h₁ h₂ ⊢
      change ((⟨x, hx⟩ : thetaFunctionField hM ρ) * ⟨y, hy⟩) * _ = _
      linear_combination
        ((⟨y, hy⟩ : thetaFunctionField hM ρ) *
          (↑(aeval (chartRatio7 hM ρ b) t₂) : thetaFunctionField hM ρ)) * h₁ +
        (↑(aeval (chartRatio7 hM ρ b) s₁) : thetaFunctionField hM ρ) * h₂

private theorem local_divisibility_of_fin_relation (hS : AnalyticThetaCone i τ ρ)
    (sumExpansion : ∀ (n : ℕ) (r : Fin n → thetaFunctionField hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ ((r j : _) : F) z = 0) →
        ∃ e : Fin n → thetaFunctionField hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (φ : chartRing hM ρ b →+* ℂ)
    (hAlg : ∀ k : chartRing hM ρ b, IsAlgebraic L (k : thetaFunctionField hM ρ) →
      ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : thetaFunctionField hM ρ)) : F) z = φ k)
    (s t : chartRing hM ρ b) :
    ∀ (n : ℕ) (c : Fin n → ℂ) (x y : Fin n → chartRing hM ρ b),
      (∀ᵐ z, ∑ j, c j *
        realizeSubfieldElement i τ ((s * x j - t * y j : chartRing hM ρ b) : thetaFunctionField hM ρ) z = 0) →
      ∑ j, c j * φ (x j) ≠ 0 → ∃ u v : chartRing hM ρ b, φ u ≠ 0 ∧ s * u = t * v := by
  intro n
  induction n with
  | zero => intro c x y _ h; simp at h
  | succ n ih =>
    intro c x y hz hNonzero
    set w : Fin (n + 1) → chartRing hM ρ b := fun k => s * x k - t * y k with hw
    have hc : c ≠ 0 := by rintro rfl; simp at hNonzero
    obtain ⟨e, he, hLinComb, hsum⟩ := sumExpansion (n + 1) (fun k => (w k : thetaFunctionField hM ρ)) c hc hz
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hLinComb
    have halg : ∀ k, IsAlgebraic L (e k / e j) := fun k =>
      mem_algebraicClosure_iff.mp (div_mem (mem_algebraicClosure_iff.mpr (he k))
        (mem_algebraicClosure_iff.mpr (he j)))
    set a : Fin (n + 1) → chartRing hM ρ b :=
      fun k => ⟨e k / e j, Algebra.subset_adjoin (Or.inl (halg k))⟩ with ha
    have haj : a j = 1 := Subtype.ext (div_self hj)
    have hW : ((∑ k, a k * w k : chartRing hM ρ b) : thetaFunctionField hM ρ) = 0 := by
      have : ((∑ k, a k * w k : chartRing hM ρ b) : thetaFunctionField hM ρ) =
          (∑ k, e k * (w k : thetaFunctionField hM ρ)) / e j := by
        rw [Finset.sum_div]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        change e k / e j * _ = _
        ring
      rw [this, hsum, zero_div]
    set X' := ∑ k, a k * x k
    set Y' := ∑ k, a k * y k
    have hrel : s * X' = t * Y' := by
      have h1 : s * X' - t * Y' = ∑ k, a k * w k := by
        simp only [X', Y', hw, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [← sub_eq_zero, h1]
      exact Subtype.ext hW
    by_cases hX : φ X' = 0
    swap
    · exact ⟨X', Y', hX, hrel⟩
    have hX2 : φ (x j) + ∑ k, φ (a (j.succAbove k)) * φ (x (j.succAbove k)) = 0 := by
      have := hX
      simp only [X', map_sum, map_mul] at this
      rw [Fin.sum_univ_succAbove _ j, haj, map_one, one_mul] at this
      exact this
    have hA : ∀ᵐ z, ∑ k, φ (a k) * realizeSubfieldElement i τ (w k : thetaFunctionField hM ρ) z = 0 := by
      have h0 : ∀ᶠ z in conullOpenFilter g, realizeSubfieldElement i τ (0 : thetaFunctionField hM ρ) z = 0 := by
        filter_upwards [eventually_realize_algebraMap (hM := hM) hS 0] with z hz
        simpa using hz
      filter_upwards [ae_of_eventually_conullOpen (eventually_realize_sum hS Finset.univ
          (fun k => (a k : thetaFunctionField hM ρ) * (w k : thetaFunctionField hM ρ))),
        ae_of_eventually_conullOpen ((Filter.eventually_all (ι := Fin (n + 1))).2 fun k =>
          eventually_realize_mul hS (a k : thetaFunctionField hM ρ) (w k)),
        ae_all_iff.2 fun k => hAlg (a k) (halg k), ae_of_eventually_conullOpen h0] with z h1 h2 h3 h4
      have hW' : (∑ k, (a k : thetaFunctionField hM ρ) * (w k : thetaFunctionField hM ρ)) = 0 := by
        rw [← hW]
        push_cast
        rfl
      rw [hW', h4] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h2 k, show realizeSubfieldElement i τ (a k : thetaFunctionField hM ρ) z = φ (a k) from h3 k]
    refine ih (fun k => c (j.succAbove k) - c j * φ (a (j.succAbove k)))
      (fun k => x (j.succAbove k)) (fun k => y (j.succAbove k)) ?_ ?_
    · filter_upwards [hz, hA] with z h1 h2
      rw [Fin.sum_univ_succAbove _ j] at h1 h2
      rw [haj, map_one, one_mul] at h2
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
      change c j * _ + ∑ k, c (j.succAbove k) * _ = 0 at h1
      linear_combination h1 - c j * h2
    · intro h
      apply hNonzero
      rw [Fin.sum_univ_succAbove _ j]
      simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at h
      linear_combination h + c j * hX2

private theorem local_divisibility_of_finite_relation (hS : AnalyticThetaCone i τ ρ)
    (sumExpansion : ∀ (n : ℕ) (r : Fin n → thetaFunctionField hM ρ) (c : Fin n → ℂ), c ≠ 0 →
      (∀ᵐ z, ∑ j, c j * evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ ((r j : _) : F) z = 0) →
        ∃ e : Fin n → thetaFunctionField hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
          ∑ j, e j * r j = 0)
    (φ : chartRing hM ρ b →+* ℂ)
    (hAlg : ∀ k : chartRing hM ρ b, IsAlgebraic L (k : thetaFunctionField hM ρ) →
      ∀ᵐ z, evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : thetaFunctionField hM ρ)) : F) z = φ k)
    (s t : chartRing hM ρ b) {ι : Type} [Fintype ι] (c : ι → ℂ) (x y : ι → chartRing hM ρ b)
    (hz : ∀ᵐ z, ∑ j, c j *
        realizeSubfieldElement i τ ((s * x j - t * y j : chartRing hM ρ b) : thetaFunctionField hM ρ) z = 0)
    (hNonzero : ∑ j, c j * φ (x j) ≠ 0) : ∃ u v : chartRing hM ρ b, φ u ≠ 0 ∧ s * u = t * v := by
  set e := Fintype.equivFin ι
  refine local_divisibility_of_fin_relation hS sumExpansion φ hAlg s t (Fintype.card ι) (c ∘ e.symm) (x ∘ e.symm)
    (y ∘ e.symm) ?_ ?_
  · filter_upwards [hz] with z hz
    rw [← hz]
    exact e.symm.sum_comp (fun j => c j *
      realizeSubfieldElement i τ ((s * x j - t * y j : chartRing hM ρ b) : thetaFunctionField hM ρ) z)
  · rwa [show ∑ k, (c ∘ e.symm) k * φ ((x ∘ e.symm) k) = ∑ j, c j * φ (x j) from
      e.symm.sum_comp (fun j => c j * φ (x j))]

private theorem eval_eq_sum_coeff_mul_monomial2 {σ : Type} (v : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval v P = ∑ d ∈ P.support, P.coeff d * eval v (monomial d 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [eval_monomial, eval_monomial, one_mul]

private theorem aeval_thetaRatio_apply (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (b : ThetaCharacteristic g M) (P : MvPolynomial (ThetaCharacteristic g M) ℂ) (w : thetaNonvanishingSet M τ b) :
    aeval (thetaRatio M τ b) P w = eval (thetaRatiosAt M τ b w) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p c hp => simp [hp, thetaRatio, thetaRatiosAt]

theorem theta_conclusion_of_local_divisibility : thetaConclusionFromLocalDivisibility := by
  intro hAn sumExpansion hDiv g
  obtain ⟨M₁, hM₁, sumExpansion⟩ := sumExpansion g
  obtain ⟨M₂, hM₂, hDiv⟩ := hDiv g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b φ z₀ hPhiAlg2 hAlg hz₀ hPhiEval8 r hr
  obtain ⟨H, U, hU, hUSpec, hContinuous4, hae⟩ := hr
  have hIndep := sumExpansion M hM ((Dvd.intro _ rfl).trans hdvd) τ hτ L i y hy F ρ hρ
  have hDiv' := hDiv M hM ((Dvd.intro_left _ rfl).trans hdvd) τ hτ b
  have hθ : ∀ c, Continuous fun z => thetaSeries M τ z c := fun c =>
    (differentiableOn_univ.mp (hAn g M τ hτ c).differentiableOn).continuous
  have hS : AnalyticThetaCone i τ ρ :=
    ⟨hρ, fun c => differentiableOn_univ.mp (hAn g M τ hτ c).differentiableOn,
      fun Q hQ => theta_poly_analytic_consequence hAn analytic_zero_set_null g M τ hτ L i Q hQ⟩
  have hPhiRatio : ∀ c, φ (chartRatio7 hM ρ b c) =
      thetaSeries M τ z₀ c / thetaSeries M τ z₀ b := hPhiEval8
  have hb : thetaRatio2 hM ρ b ≠ 0 := by
    intro h0
    have h1 := hPhiRatio b
    have h2 : chartRatio7 hM ρ b b = 0 := Subtype.ext (by simp [chartRatio7, h0])
    rw [h2, map_zero, div_self hz₀] at h1
    exact zero_ne_one h1
  obtain ⟨Qs, denomPoly3, hQsSpec, hQsBound⟩ := exists_chart_polynomial_fraction hb r
  set Ps := map i Qs
  set mappedData := map i denomPoly3
  set V := U ∩ {z | thetaSeries M τ z b ≠ 0} with hV
  have hVo : IsOpen V := hU.inter (isOpen_ne_fun (hθ b) continuous_const)
  have hcont : ∀ P : MvPolynomial (ThetaCharacteristic g M) ℂ,
      ContinuousOn (fun z => eval (thetaRatiosAt M τ b z) P)
        {z | thetaSeries M τ z b ≠ 0} := fun P =>
    (continuous_eval P).comp_continuousOn
      (continuousOn_pi.2 fun c => (hθ c).continuousOn.div (hθ b).continuousOn fun _ hz => hz)
  have hEqOn : Set.EqOn (fun z => eval (thetaRatiosAt M τ b z) Ps)
      (fun z => eval (thetaRatiosAt M τ b z) mappedData * H z) V := by
    refine Measure.eqOn_open_of_ae_eq (μ := (volume : Measure (Fin g → ℂ))) ?_ hVo
      ((hcont Ps).mono Set.inter_subset_right)
      (((hcont mappedData).mono Set.inter_subset_right).mul
        (hContinuous4.continuousOn.mono Set.inter_subset_left))
    have h1 : ∀ᵐ z ∂(volume.restrict V), realizeSubfieldElement i τ r z = H z :=
      ae_restrict_of_ae_restrict_of_subset Set.inter_subset_left hae
    filter_upwards [h1, ae_restrict_of_ae (ae_of_eventually_conullOpen (eventually_realize_chart_polynomial hS hb Qs)),
      ae_restrict_of_ae (ae_of_eventually_conullOpen (eventually_realize_chart_polynomial hS hb denomPoly3)),
      ae_restrict_of_ae (ae_of_eventually_conullOpen (eventually_realize_mul hS r
        (chartPolynomial2 hM ρ b denomPoly3 : thetaFunctionField hM ρ)))] with z h1 h2 h3 h4
    rw [← h2, ← hQsBound, h4, h1, h3, mul_comm]
  have hmem : ∀ P, aeval (thetaRatio M τ b) P ∈ thetaRatioAlgebra M τ b := fun P => by
    rw [thetaRatioAlgebra, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  obtain ⟨u, v, hu0, huv⟩ := hDiv' ⟨z₀, hz₀⟩ ⟨_, hmem Ps⟩ ⟨_, hmem mappedData⟩ ⟨H, hContinuous4 z₀ hUSpec, by
    filter_upwards [(hU.preimage continuous_subtype_val).mem_nhds
      (show (⟨z₀, hz₀⟩ : thetaNonvanishingSet M τ b) ∈ Subtype.val ⁻¹' U from hUSpec)] with w hw
    rw [aeval_thetaRatio_apply, aeval_thetaRatio_apply]
    exact hEqOn ⟨hw, w.2⟩⟩
  have hsurj : ∀ u : thetaRatioAlgebra M τ b, ∃ P,
      (u : thetaNonvanishingSet M τ b → ℂ) = aeval (thetaRatio M τ b) P := fun u => by
    have : (u : thetaNonvanishingSet M τ b → ℂ) ∈ Algebra.adjoin ℂ (Set.range (thetaRatio M τ b)) :=
      u.2
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨P, hP⟩ := this
    exact ⟨P, hP.symm⟩
  obtain ⟨preimageU, hPreimageU⟩ := hsurj u
  obtain ⟨preimageV, hPreimageV⟩ := hsurj v
  have hEvalMul : ∀ z, thetaSeries M τ z b ≠ 0 →
      eval (thetaRatiosAt M τ b z) Ps * eval (thetaRatiosAt M τ b z) preimageU =
        eval (thetaRatiosAt M τ b z) mappedData * eval (thetaRatiosAt M τ b z) preimageV := by
    intro z hz
    have := congrFun (congrArg Subtype.val huv) ⟨z, hz⟩
    simp only [MulMemClass.coe_mul, Pi.mul_apply, hPreimageU, hPreimageV] at this
    change aeval (thetaRatio M τ b) Ps _ * _ = aeval (thetaRatio M τ b) mappedData _ * _
      at this
    simpa only [aeval_thetaRatio_apply] using this
  have hEvalNe : eval (thetaRatiosAt M τ b z₀) preimageU ≠ 0 := by
    have := hu0
    rw [hPreimageU, aeval_thetaRatio_apply] at this
    exact this
  set ι := preimageU.support ⊕ preimageV.support
  set c : ι → ℂ := Sum.elim (fun d => preimageU.coeff d) (fun d => preimageV.coeff d)
  set monomialFamily2 : ι → MvPolynomial (ThetaCharacteristic g M) L :=
    Sum.elim (fun d => monomial (d : ThetaCharacteristic g M →₀ ℕ) 1) (fun _ => 0)
  set monomialFamily : ι → MvPolynomial (ThetaCharacteristic g M) L :=
    Sum.elim (fun _ => 0) (fun d => monomial (d : ThetaCharacteristic g M →₀ ℕ) 1)
  have hAeNonzero : ∀ᵐ z, thetaSeries M τ z b ≠ 0 := by
    have := analytic_zero_set_null g (fun z => thetaSeries M τ z b) (hAn g M τ hτ b)
      ⟨z₀, hz₀⟩
    exact ae_iff.2 (by simpa using this)
  refine (local_divisibility_of_finite_relation hS hIndep φ hAlg (chartPolynomial2 hM ρ b Qs)
    (chartPolynomial2 hM ρ b denomPoly3) c (fun k => chartPolynomial2 hM ρ b (monomialFamily2 k))
    (fun k => chartPolynomial2 hM ρ b (monomialFamily k)) ?_ ?_).elim fun u' huv' => ?_
  · filter_upwards [hAeNonzero, ae_of_eventually_conullOpen (eventually_realize_chart_polynomial hS hb Qs),
      ae_of_eventually_conullOpen (eventually_realize_chart_polynomial hS hb denomPoly3),
      ae_of_eventually_conullOpen ((Filter.eventually_all (ι := ι)).2 fun k =>
        eventually_realize_chart_polynomial hS hb (monomialFamily2 k)),
      ae_of_eventually_conullOpen ((Filter.eventually_all (ι := ι)).2 fun k =>
        eventually_realize_chart_polynomial hS hb (monomialFamily k)),
      ae_of_eventually_conullOpen ((Filter.eventually_all (ι := ι)).2 fun k =>
        eventually_realize_add hS ((chartPolynomial2 hM ρ b Qs : thetaFunctionField hM ρ) *
          (chartPolynomial2 hM ρ b (monomialFamily2 k) : thetaFunctionField hM ρ))
          (-((chartPolynomial2 hM ρ b denomPoly3 : thetaFunctionField hM ρ) *
          (chartPolynomial2 hM ρ b (monomialFamily k) : thetaFunctionField hM ρ)))),
      ae_of_eventually_conullOpen ((Filter.eventually_all (ι := ι)).2 fun k =>
        eventually_realize_neg hS ((chartPolynomial2 hM ρ b denomPoly3 : thetaFunctionField hM ρ) *
          (chartPolynomial2 hM ρ b (monomialFamily k) : thetaFunctionField hM ρ))),
      ae_of_eventually_conullOpen ((Filter.eventually_all (ι := ι)).2 fun k =>
        eventually_realize_mul hS (chartPolynomial2 hM ρ b Qs : thetaFunctionField hM ρ)
          (chartPolynomial2 hM ρ b (monomialFamily2 k) : thetaFunctionField hM ρ)),
      ae_of_eventually_conullOpen ((Filter.eventually_all (ι := ι)).2 fun k =>
        eventually_realize_mul hS (chartPolynomial2 hM ρ b denomPoly3 : thetaFunctionField hM ρ)
          (chartPolynomial2 hM ρ b (monomialFamily k) : thetaFunctionField hM ρ))]
      with z hz hs ht hx hy hEntryEq7 hneg hm1 hHalfBound
    have hk : ∀ k, realizeSubfieldElement i τ ((chartPolynomial2 hM ρ b Qs * chartPolynomial2 hM ρ b (monomialFamily2 k) -
        chartPolynomial2 hM ρ b denomPoly3 * chartPolynomial2 hM ρ b (monomialFamily k) : chartRing hM ρ b) :
          thetaFunctionField hM ρ) z =
        eval (thetaRatiosAt M τ b z) Ps * eval (thetaRatiosAt M τ b z) (map i (monomialFamily2 k)) -
        eval (thetaRatiosAt M τ b z) mappedData * eval (thetaRatiosAt M τ b z) (map i (monomialFamily k)) := by
      intro k
      have : ((chartPolynomial2 hM ρ b Qs * chartPolynomial2 hM ρ b (monomialFamily2 k) -
          chartPolynomial2 hM ρ b denomPoly3 * chartPolynomial2 hM ρ b (monomialFamily k) : chartRing hM ρ b) :
            thetaFunctionField hM ρ) =
          (chartPolynomial2 hM ρ b Qs : thetaFunctionField hM ρ) *
            (chartPolynomial2 hM ρ b (monomialFamily2 k) : thetaFunctionField hM ρ) +
          -((chartPolynomial2 hM ρ b denomPoly3 : thetaFunctionField hM ρ) *
            (chartPolynomial2 hM ρ b (monomialFamily k) : thetaFunctionField hM ρ)) := by
        push_cast
        ring
      rw [this, hEntryEq7 k, hneg k, hm1 k, hHalfBound k, hs, ht, hx k, hy k]
      ring
    simp only [hk]
    rw [Fintype.sum_sum_type]
    simp only [c, monomialFamily2, monomialFamily, Sum.elim_inl, Sum.elim_inr, map_zero, mul_zero, zero_sub,
      sub_zero, map_monomial, map_one, mul_neg, Finset.sum_neg_distrib]
    rw [Finset.sum_coe_sort preimageU.support (fun d => preimageU.coeff d * (eval (thetaRatiosAt M τ b z) Ps *
        eval (thetaRatiosAt M τ b z) (monomial d 1))),
      Finset.sum_coe_sort preimageV.support (fun d => preimageV.coeff d * (eval (thetaRatiosAt M τ b z) mappedData *
        eval (thetaRatiosAt M τ b z) (monomial d 1)))]
    have e1 := eval_eq_sum_coeff_mul_monomial2 (thetaRatiosAt M τ b z) preimageU
    have e2 := eval_eq_sum_coeff_mul_monomial2 (thetaRatiosAt M τ b z) preimageV
    have h := hEvalMul z hz
    rw [e1, e2, Finset.mul_sum, Finset.mul_sum] at h
    rw [← sub_eq_add_neg, sub_eq_zero]
    convert h using 2 <;> ring
  · rw [Fintype.sum_sum_type]
    simp only [c, monomialFamily2, Sum.elim_inl, Sum.elim_inr, map_chartPolynomial_eq_eval φ z₀ hPhiAlg2 hPhiRatio, map_zero,
      mul_zero, Finset.sum_const_zero, add_zero, map_monomial, map_one]
    rw [Finset.sum_coe_sort preimageU.support (fun d => preimageU.coeff d *
      eval (thetaRatiosAt M τ b z₀) (monomial d 1)), ← eval_eq_sum_coeff_mul_monomial2]
    exact hEvalNe
  obtain ⟨v', hu', huv'⟩ := huv'
  refine ⟨v', u', hu', mul_left_cancel₀ hQsSpec ?_⟩
  have h := congrArg Subtype.val huv'
  simp only [MulMemClass.coe_mul] at h
  calc _ = (r * (chartPolynomial2 hM ρ b denomPoly3 : thetaFunctionField hM ρ)) * (u' : _) := by ring
    _ = _ := by rw [hQsBound, h]

end ArithmeticCore.AbelianHeights2
