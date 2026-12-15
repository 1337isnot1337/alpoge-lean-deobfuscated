/- Reading edition
Uses differentiability along symmetric matrix directions and convexity of the Siegel
domain to prove that the vanishing ideal of the scaled theta frame cone is prime.
-/

module

public import P.AbelianHeights.T.ThetaFrameConeIdealAndClosure

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix MvPolynomial Filter Topology

private def scaledThetaFrameCoordinates {g : ℕ} (M : ℕ) (s : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    ThetaCharacteristic g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => s * thetaConstant M τ c) (fun f => s ^ thetaFrameExponent g * thetaFrameDeterminant M τ f)

private lemma symmetricDirection_apply3 {g : ℕ} (p : SymmetricIndex g) (a b : Fin g) :
    symmetricDirection p a b =
      (if p.1.1 = a ∧ p.1.2 = b then 1 else 0) + (if p.1.2 = a ∧ p.1.1 = b then 1 else 0) := by
  simp [symmetricDirection, Matrix.single_apply]

private lemma exists_sum_symmetric_directions {g : ℕ} {X : Matrix (Fin g) (Fin g) ℂ}
    (hX : X.IsSymm) : ∃ t : SymmetricIndex g → ℂ, ∑ q, t q • symmetricDirection q = X := by
  refine ⟨fun q => if q.1.1 = q.1.2 then X q.1.1 q.1.1 / 2 else X q.1.1 q.1.2, ?_⟩
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, symmetricDirection_apply3]
  rcases le_or_gt a b with hab | hab
  · rw [Fintype.sum_eq_single (⟨(a, b), hab⟩ : SymmetricIndex g)]
    · by_cases h : a = b
      · subst h; simp; ring
      · simp [h, Ne.symm h]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      have h2 : ¬ (d = a ∧ c = b) := by
        rintro ⟨rfl, rfl⟩
        exact hq (Subtype.ext (Prod.ext (le_antisymm hcd hab) (le_antisymm hab hcd)))
      simp [h1, h2]
  · rw [Fintype.sum_eq_single (⟨(b, a), hab.le⟩ : SymmetricIndex g)]
    · simp [hab.ne, hab.ne', hX.apply a b]
    · rintro ⟨⟨c, d⟩, hcd⟩ hq
      have h1 : ¬ (c = a ∧ d = b) := by
        rintro ⟨rfl, rfl⟩
        exact absurd hcd (not_le.2 hab)
      have h2 : ¬ (d = a ∧ c = b) := fun h => hq (by obtain ⟨rfl, rfl⟩ := h; rfl)
      simp [h1, h2]

private lemma source_siegel_I_smul_one (g : ℕ) : sourceSiegel (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨Matrix.isSymm_one.smul _, ?_⟩
  have e : (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  rw [e]
  exact PosDef.one

private lemma sourceSiegel_convex_combination {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℂ} (hA : sourceSiegel A)
    (hB : sourceSiegel B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    sourceSiegel (a • A + b • B) := by
  refine ⟨(hA.1.smul a).add (hB.1.smul b), ?_⟩
  have e : (a • A + b • B).map Complex.im = a • A.map Complex.im + b • B.map Complex.im := by
    ext i j
    simp
  rw [e]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = 1 := by linarith
    simpa using hB.2
  · exact (hA.2.smul ha').add_posSemidef (hB.2.posSemidef.smul hb)

private lemma eventually_siegel_and_differentiable_theta {g M : ℕ} (hθ : thetaConstantLocalSmoothness) (hW : frameValuesSmooth)
    {τ₀ D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) {z₀ : ℂ} (hz₀ : sourceSiegel (τ₀ + z₀ • D)) :
    (∀ᶠ z in 𝓝 z₀, sourceSiegel (τ₀ + z • D)) ∧
    (∀ c : ThetaCharacteristic g M,
      DifferentiableAt ℂ (fun z => thetaConstant M (τ₀ + z • D) c) z₀) ∧
    ∀ f : Frame g M, DifferentiableAt ℂ (fun z => thetaFrameDeterminant M (τ₀ + z • D) f) z₀ := by
  obtain ⟨t, ht⟩ := exists_sum_symmetric_directions hD
  set σ := τ₀ + z₀ • D with hσ
  have hTauLineEq : ∀ z : ℂ, τ₀ + z • D = perturbedPeriod σ ((z - z₀) • t) := by
    intro z
    have e : ∑ p, ((z - z₀) • t) p • symmetricDirection p = (z - z₀) • D := by
      rw [← ht, Finset.smul_sum]
      simp [mul_smul]
    rw [perturbedPeriod, hσ, e, sub_smul]
    abel
  have hdiff : Differentiable ℂ fun z : ℂ => (z - z₀) • t := by fun_prop
  have h0 : (z₀ - z₀) • t = 0 := by simp
  obtain ⟨ε, hε, hS, hC⟩ := hθ g M σ hz₀
  obtain ⟨ε', hε', -, hF⟩ := hW g M σ hz₀
  refine ⟨?_, fun c => ?_, fun f => ?_⟩
  · have hball : ∀ᶠ z in 𝓝 z₀, (z - z₀) • t ∈ Metric.ball (0 : SymmetricIndex g → ℂ) ε :=
      hdiff.continuous.continuousAt.preimage_mem_nhds (by rw [h0]; exact Metric.ball_mem_nhds 0 hε)
    filter_upwards [hball] with z hz
    rw [hTauLineEq]
    exact hS _ (by simpa using hz)
  · have hd : DifferentiableAt ℂ (fun u => thetaConstant M (perturbedPeriod σ u) c)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hC c).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε)
    have e : (fun z => thetaConstant M (τ₀ + z • D) c) =
        (fun u => thetaConstant M (perturbedPeriod σ u) c) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, hTauLineEq z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)
  · have hd : DifferentiableAt ℂ (fun u => thetaFrameDeterminant M (perturbedPeriod σ u) f)
        ((z₀ - z₀) • t) := by
      rw [h0]
      exact ((hF f).differentiableOn one_ne_zero).differentiableAt (Metric.ball_mem_nhds 0 hε')
    have e : (fun z => thetaFrameDeterminant M (τ₀ + z • D) f) =
        (fun u => thetaFrameDeterminant M (perturbedPeriod σ u) f) ∘ fun z : ℂ => (z - z₀) • t := by
      funext z
      simp only [Function.comp_apply, hTauLineEq z]
    rw [e]
    exact hd.comp z₀ (hdiff z₀)

private lemma differentiable_at_aeval {ι : Type*} {x : ℂ → ι → ℂ} {z₀ : ℂ}
    (hx : ∀ i, DifferentiableAt ℂ (fun z => x z i) z₀) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℂ (fun z => aeval (x z) P) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p n hp =>
    simp only [map_mul, aeval_X]
    exact hp.mul (hx n)

private lemma vanish_on_cone_of_mul_vanish {g M : ℕ} (hθ : thetaConstantLocalSmoothness) (hW : frameValuesSmooth)
    {P Q : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ}
    (hPQ : ∀ x ∈ thetaConeSet g M, aeval x (P * Q) = 0) {τ₀ τ₁ : Matrix (Fin g) (Fin g) ℂ}
    (hSymm10 : sourceSiegel τ₀) (hτ₁ : sourceSiegel τ₁) {s₀ : ℂ} (s₁ : ℂ)
    (hP : aeval (scaledThetaFrameCoordinates M s₀ τ₀) P ≠ 0) : aeval (scaledThetaFrameCoordinates M s₁ τ₁) Q = 0 := by
  set D := τ₁ - τ₀ with hDDef
  have hD : D.IsSymm := hτ₁.1.sub hSymm10.1
  set Ω : Set ℂ := {z | sourceSiegel (τ₀ + z • D)} with hPos22
  have hopen : IsOpen Ω := isOpen_iff_mem_nhds.2 fun z hz => (eventually_siegel_and_differentiable_theta (M := M) hθ hW hD hz).1
  have hconv : Convex ℝ Ω := by
    intro z hz w hw a b ha hb hab
    have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
    have e : τ₀ + (a • z + b • w) • D = a • (τ₀ + z • D) + b • (τ₀ + w • D) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      linear_combination (-τ₀ i j) * hab'
    show sourceSiegel _
    rw [e]
    exact sourceSiegel_convex_combination hz hw ha hb hab
  have hPolyAnalytic : ∀ R : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ,
      DifferentiableOn ℂ
        (fun z => aeval (scaledThetaFrameCoordinates M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) R) Ω := by
    intro R z hz
    obtain ⟨-, hc, hf⟩ := eventually_siegel_and_differentiable_theta (M := M) hθ hW hD hz
    have hs : DifferentiableAt ℂ (fun z : ℂ => s₀ + z * (s₁ - s₀)) z := by fun_prop
    refine (differentiable_at_aeval (fun i => ?_) R).differentiableWithinAt
    rcases i with c | f
    · exact hs.mul (hc c)
    · exact (hs.pow _).mul (hf f)
  set evalP := fun z => aeval (scaledThetaFrameCoordinates M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) P
  set evalQ := fun z => aeval (scaledThetaFrameCoordinates M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) Q
  have h0 : (0 : ℂ) ∈ Ω := by simpa [hPos22] using hSymm10
  have h1 : (1 : ℂ) ∈ Ω := by simpa [hPos22, hDDef] using hτ₁
  have hProductZero : ∀ z ∈ Ω, evalP z * evalQ z = 0 := by
    intro z hz
    have := hPQ (scaledThetaFrameCoordinates M (s₀ + z * (s₁ - s₀)) (τ₀ + z • D)) ⟨_, hz, _, rfl⟩
    simpa [evalP, evalQ, scaledThetaFrameCoordinates] using this
  have hP0 : evalP 0 ≠ 0 := by simpa [evalP] using hP
  have hEventuallyNeZero : ∀ᶠ z in 𝓝 (0 : ℂ), evalP z ≠ 0 :=
    ((hPolyAnalytic P).differentiableAt (hopen.mem_nhds h0)).continuousAt.eventually_ne hP0
  have hEvalQEventuallyZero : evalQ =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [hEventuallyNeZero, hopen.mem_nhds h0] with z hz hInDomain
    exact (mul_eq_zero.1 (hProductZero z hInDomain)).resolve_left hz
  have hEvalQZeroOn := ((hPolyAnalytic Q).analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hconv.isPreconnected h0 hEvalQEventuallyZero h1
  simpa [evalQ, hDDef] using hEvalQZeroOn

public theorem theta_frame_cone_ideal_isPrime : primeIdealFromSmoothness := by
  intro hθ hW g M
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (ThetaCharacteristic g M ⊕ Frame g M) ℂ) ∈ thetaConeIdeal g M := by
      rw [htop]
      exact Submodule.mem_top
    rw [thetaConeIdeal, mem_vanishingIdeal_iff] at h1
    have := h1 _ ⟨_, source_siegel_I_smul_one g, 0, rfl⟩
    simp at this
  · intro P Q hPQ
    rw [or_iff_not_imp_left]
    intro hP
    simp only [thetaConeIdeal, mem_vanishingIdeal_iff] at hPQ hP ⊢
    push Not at hP
    obtain ⟨_, ⟨τ₀, hSymm10, s₀, rfl⟩, hx₀⟩ := hP
    rintro _ ⟨τ₁, hτ₁, s₁, rfl⟩
    exact vanish_on_cone_of_mul_vanish hθ hW hPQ hSymm10 hτ₁ s₁ hx₀

end ArithmeticCore.AbelianHeights2
