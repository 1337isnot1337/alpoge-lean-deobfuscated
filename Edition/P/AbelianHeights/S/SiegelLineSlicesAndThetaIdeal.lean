/- Reading edition
Shows that Siegel space is convex and open along complex lines, that theta constants are
differentiable on these slices, and uses this to deduce a structural property of the theta
vanishing ideal.
-/

module
public import P.AbelianHeights.T.ThetaStructureRoadmapStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

private theorem exists_coords_of_symmetric (D : Matrix (Fin g) (Fin g) ℂ) (hD : D.IsSymm) :
    ∃ v : SymmetricIndex g → ℂ, ∑ p, v p • symmetricDirection p = D := by
  refine ⟨fun p => if p.1.1 = p.1.2 then D p.1.1 p.1.2 / 2 else D p.1.1 p.1.2, ?_⟩
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single (⟨(min a b, max a b), min_le_max⟩ : SymmetricIndex g)]
  · rcases lt_trichotomy a b with h | rfl | h
    · simp [symmetricDirection, min_eq_left h.le, max_eq_right h.le, h.ne, h.ne']
    · simp only [symmetricDirection, min_self, max_self, ite_true, Matrix.smul_apply,
        Matrix.add_apply, single_apply, and_self, smul_eq_mul]
      ring
    · simp [symmetricDirection, min_eq_right h.le, max_eq_left h.le, h.ne, h.ne', hD.apply b a]
  · rintro ⟨⟨i, j⟩, hij⟩ - hp
    have h1 : ¬(i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact hp (Subtype.ext (by simp [min_eq_left hij, max_eq_right hij]))
    have h2 : ¬(j = a ∧ i = b) := by
      rintro ⟨rfl, rfl⟩
      exact hp (Subtype.ext (by simp [min_eq_right hij, max_eq_left hij]))
    simp [symmetricDirection, h1, h2]
  · simp

private theorem siegel_convex_combination {A B : Matrix (Fin g) (Fin g) ℂ} (hA : sourceSiegel A)
    (hB : sourceSiegel B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    sourceSiegel ((a : ℂ) • A + (b : ℂ) • B) := by
  unfold sourceSiegel at *
  obtain ⟨hA1, hA2⟩ := hA
  obtain ⟨hB1, hBSecond⟩ := hB
  refine ⟨(hA1.smul _).add (hB1.smul _), ?_⟩
  have hImEq : ((a : ℂ) • A + (b : ℂ) • B).map Complex.im =
      a • A.map Complex.im + b • B.map Complex.im := by
    ext i j
    simp
  rw [hImEq]
  rcases ha.lt_or_eq with ha' | rfl
  · exact (hA2.smul ha').add_posSemidef (hBSecond.posSemidef.smul hb)
  · have hb' : b = 1 := by linarith
    subst hb'
    simpa using hBSecond

private theorem siegel_line_slice_convex (τ₀ D : Matrix (Fin g) (Fin g) ℂ) :
    Convex ℝ {z : ℂ | sourceSiegel (τ₀ + z • D)} := by
  intro x hx y hy a b ha hb hab
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have key : τ₀ + (a • x + b • y) • D = (a : ℂ) • (τ₀ + x • D) + (b : ℂ) • (τ₀ + y • D) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    linear_combination (-(τ₀ i j)) * hab'
  rw [Set.mem_ofPred_eq, key]
  exact siegel_convex_combination hx hy ha hb hab

private theorem sourceSiegel_I_smul_one2 : sourceSiegel (I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  refine ⟨isSymm_one.smul I, ?_⟩
  have h : (I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im = 1 := by
    ext i j
    by_cases h : i = j <;> simp [one_apply, h]
  rw [h]
  exact PosDef.one

private theorem siegel_line_open_and_theta_differentiable (hS : thetaConstantLocalSmoothness) (M : ℕ)
    {τ₀ D : Matrix (Fin g) (Fin g) ℂ} (hD : D.IsSymm) {z₀ : ℂ} (hz₀ : sourceSiegel (τ₀ + z₀ • D)) :
    (∀ᶠ z in 𝓝 z₀, sourceSiegel (τ₀ + z • D)) ∧
      ∀ c : ThetaCharacteristic g M,
        DifferentiableAt ℂ (fun z => thetaConstant M (τ₀ + z • D) c) z₀ := by
  obtain ⟨v, hV⟩ := exists_coords_of_symmetric D hD
  obtain ⟨ε, hε, hball, hC⟩ := hS g M _ hz₀
  have hLineEq : ∀ z : ℂ, τ₀ + z • D = perturbedPeriod (τ₀ + z₀ • D) ((z - z₀) • v) := by
    intro z
    have hsum : ∑ p, ((z - z₀) • v) p • symmetricDirection p = (z - z₀) • D := by
      rw [← hV, Finset.smul_sum]
      simp [smul_smul]
    unfold perturbedPeriod
    rw [hsum, sub_smul]
    abel
  have hdl : Differentiable ℂ fun z : ℂ => (z - z₀) • v := by fun_prop
  have hmem : ∀ᶠ z in 𝓝 z₀, (z - z₀) • v ∈ Metric.ball (0 : SymmetricIndex g → ℂ) ε := by
    refine hdl.continuous.continuousAt.eventually_mem ?_
    simpa using Metric.ball_mem_nhds (0 : SymmetricIndex g → ℂ) hε
  refine ⟨hmem.mono fun z hz => ?_, fun c => ?_⟩
  · rw [hLineEq z]
    exact hball _ (mem_ball_zero_iff.mp hz)
  · have hd : DifferentiableAt ℂ (fun t => thetaConstant M (perturbedPeriod (τ₀ + z₀ • D) t) c)
        ((z₀ - z₀) • v) := by
      rw [sub_self, zero_smul]
      exact ((hC c).contDiffAt (Metric.ball_mem_nhds 0 hε)).differentiableAt one_ne_zero
    have heq : (fun z => thetaConstant M (τ₀ + z • D) c) =
        (fun t => thetaConstant M (perturbedPeriod (τ₀ + z₀ • D) t) c) ∘ fun z => (z - z₀) • v := by
      funext z
      simp only [Function.comp_apply, ← hLineEq z]
    rw [heq]
    exact hd.comp z₀ (hdl z₀)

private theorem differentiableAt_aeval_comp {ι : Type*} (F : ℂ → ι → ℂ) {z₀ : ℂ}
    (hF : ∀ i, DifferentiableAt ℂ (fun z => F z i) z₀) (P : MvPolynomial ι ℂ) :
    DifferentiableAt ℂ (fun z => aeval (F z) P) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add]
    fun_prop
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    fun_prop

theorem theta_ideal_property_of_regularity : primeIdealReduction := by
  intro hS g M
  refine ⟨?_, ?_⟩
  · intro htop
    have h1 : (1 : MvPolynomial (ThetaCharacteristic g M) ℂ) ∈ thetaConstantVanishingIdeal g M := by
      rw [htop]
      exact Submodule.mem_top
    have hmem : thetaConstantVector M (I • (1 : Matrix (Fin g) (Fin g) ℂ)) ∈ thetaConstantCone g M :=
      ⟨_, sourceSiegel_I_smul_one2, 1, by simp⟩
    have := (mem_vanishingIdeal_iff.mp h1) _ hmem
    simp at this
  · intro P Q hPQ
    rw [or_iff_not_imp_left]
    intro hP
    unfold thetaConstantVanishingIdeal at hP hPQ ⊢
    rw [mem_vanishingIdeal_iff] at hP hPQ ⊢
    push Not at hP
    obtain ⟨x₀, ⟨τ₀, hTauMem, s₀, rfl⟩, hx₀⟩ := hP
    rintro x ⟨τ₁, hτ₁, s₁, rfl⟩
    set D := τ₁ - τ₀ with hEndpoint4
    have hD : D.IsSymm := hτ₁.1.sub hTauMem.1
    set Ω : Set ℂ := {z : ℂ | sourceSiegel (τ₀ + z • D)} with hPos22
    let F : ℂ → ThetaCharacteristic g M → ℂ := fun z c =>
      (s₀ + z * (s₁ - s₀)) * thetaConstant M (τ₀ + z • D) c
    have hMapsTo4 : ∀ z ∈ Ω, F z ∈ thetaConstantCone g M := fun z hz =>
      ⟨τ₀ + z • D, hz, s₀ + z * (s₁ - s₀), by funext c; simp [F, thetaConstantVector]⟩
    have hDiffAt : ∀ z ∈ Ω, ∀ c, DifferentiableAt ℂ (fun w => F w c) z := by
      intro z hz c
      exact ((differentiableAt_const s₀).add (differentiableAt_id.mul_const _)).mul
        ((siegel_line_open_and_theta_differentiable hS M hD hz).2 c)
    have hopen : IsOpen Ω := isOpen_iff_mem_nhds.mpr fun z hz => (siegel_line_open_and_theta_differentiable hS M hD hz).1
    have h0 : (0 : ℂ) ∈ Ω := by simpa [hPos22] using hTauMem
    have h1 : (1 : ℂ) ∈ Ω := by simpa [hPos22, hEndpoint4] using hτ₁
    have hF0 : F 0 = s₀ • thetaConstantVector M τ₀ := by funext c; simp [F, thetaConstantVector]
    have hF1Eq : F 1 = s₁ • thetaConstantVector M τ₁ := by funext c; simp [F, thetaConstantVector, hEndpoint4]
    have hProdZero : ∀ z ∈ Ω, aeval (F z) P * aeval (F z) Q = 0 := by
      intro z hz
      have h := hPQ (F z) (hMapsTo4 z hz)
      rwa [map_mul] at h
    have hfne : ∀ᶠ z in 𝓝 (0 : ℂ), aeval (F z) P ≠ 0 :=
      (differentiableAt_aeval_comp F (hDiffAt 0 h0) P).continuousAt.eventually_ne (by rwa [hF0])
    have hQEventually : (fun z => aeval (F z) Q) =ᶠ[𝓝 0] 0 := by
      filter_upwards [hopen.mem_nhds h0, hfne] with z hz hfz
      exact (mul_eq_zero.mp (hProdZero z hz)).resolve_left hfz
    have hdiff : DifferentiableOn ℂ (fun z => aeval (F z) Q) Ω := fun z hz =>
      (differentiableAt_aeval_comp F (hDiffAt z hz) Q).differentiableWithinAt
    have hEqOnZero := (hdiff.analyticOnNhd hopen).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (siegel_line_slice_convex τ₀ D).isPreconnected h0 hQEventually
    simpa [hF1Eq] using hEqOnZero h1

end ArithmeticCore.AbelianHeights2
