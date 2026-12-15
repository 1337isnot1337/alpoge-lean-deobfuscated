/- Reading edition
Collects finite-place facts, such as almost all places giving absolute value one, together
with base-change preservation of regularity, to assemble the height statement for regular
theta models.
-/

module
public import P.AbelianHeights.F.FiniteLogNormInputStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain

private lemma finitePlace_eq_one_cofinite {L : Type} [Field L] [NumberField L] {x : L}
    (hx : x ≠ 0) : ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite, FinitePlace.mk w x = 1 := by
  rw [Filter.eventually_cofinite]
  exact (FinitePlace.hasFiniteMulSupport hx).preimage
    (fun _ _ _ _ h => FinitePlace.mk_eq_iff.mp h)

private lemma finitePlace_family_eq_one_cofinite {L ι : Type} [Field L] [NumberField L]
    [Finite ι] (y : ι → L) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 L) in Filter.cofinite,
      ∀ c, y c ≠ 0 → FinitePlace.mk w (y c) = 1 := by
  refine Filter.eventually_all.2 fun c => ?_
  by_cases h : y c = 0
  · exact Filter.Eventually.of_forall fun _ h' => absurd h h'
  · exact (finitePlace_eq_one_cofinite h).mono fun _ hw _ => hw

private lemma log_iSup_zero_or_one {ι : Type} [Finite ι] (f : ι → ℝ)
    (hf : ∀ i, f i = 0 ∨ f i = 1) : Real.log (⨆ i, f i) = 0 := by
  by_cases h : ∃ i, f i = 1
  · obtain ⟨i, hi⟩ := h
    have : Nonempty ι := ⟨i⟩
    have hsup : ⨆ j, f j = 1 := le_antisymm
      (ciSup_le fun j => by rcases hf j with h | h <;> simp [h])
      (hi ▸ le_ciSup (Set.finite_range f).bddAbove i)
    simp [hsup]
  · push Not at h
    have hfZero : f = fun _ => 0 := funext fun i => (hf i).resolve_right (h i)
    simp [hfZero]

private lemma regular_of_baseChange_archNorm_eq {g : ℕ} {K L E E' : Type} [Field K] [Field L]
    [Algebra K L] [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : ImportedTopFormModel K E g)
    (m' : ImportedTopFormModel L E' g) (hm : m.Regular2)
    (hNormCompat : ∀ s : L →+* ℂ, m'.archSqNorm2 s = m.archSqNorm2 (s.comp (algebraMap K L))) :
    m'.Regular2 := fun s => by
  rw [hNormCompat]
  exact hm _

private lemma exists_prime_over {K L : Type} [Field K] [Field L] [Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ w' : HeightOneSpectrum (𝓞 L), w'.asIdeal.under (𝓞 K) = w.asIdeal := by
  obtain ⟨Q, -, hQ, hLies⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 L)) (by simp [← RingHom.ker_eq_comap_bot])
  refine ⟨⟨Q, hQ, fun hbot => w.ne_bot ?_⟩, hLies⟩
  rw [← hLies, hbot]
  simp [← RingHom.ker_eq_comap_bot]

private lemma cast_ramification_idx_mul_inertia_deg_pos {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w' : HeightOneSpectrum (𝓞 L)) :
    (0 : ℝ) < ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) := by
  have := w'.isPrime
  exact_mod_cast Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

private lemma coe_mul_neg_of_pos {r : ℝ} (hr : 0 < r) {x : EReal} (hx : x < 0) :
    (r : EReal) * x < 0 :=
  EReal.mul_neg_iff.2 (Or.inl ⟨EReal.coe_pos.2 hr, hx⟩)

theorem regular_model_height_assembly : logNormNonnegFromInputs := by
  intro hSetAux hIdem hBC hApprox hAlg g
  obtain ⟨M₁, hM₁, h₁⟩ := hSetAux g
  obtain ⟨M₂, hM₂, h₂⟩ := hAlg g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy hζ hZetaAux F _ _ ρ hρ m hm => ?_⟩
  obtain ⟨N, N₁, hN, hN1, hloc⟩ := h₁ M hM ((dvd_mul_right _ _).trans hdvd)
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, hLOneSpec⟩ := hN1 τ hτ L i y hy hζ hZetaAux
  have hclosed : ∀ k : thetaFunctionField hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (thetaFunctionField hM ρ)) :=
    h₂ M hM ((dvd_mul_left _ _).trans hdvd) τ hτ L i y hy hZetaAux hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, hPhiSpec, hRhoCompat, hcomp⟩ :=
    hIdem g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ hZetaAux hclosed
  obtain ⟨m', hmComp, hcoeff, hNormCompat⟩ := hBC g L L₁ _ _ φ hcomp m
  have hm' : m'.Regular2 := regular_of_baseChange_archNorm_eq m m' hm hNormCompat
  have hy₁ : isScaledEmbedding i₁ (thetaConstant M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨a, ha, hbound⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ hRhoCompat F₁ ρ₁ hPhiSpec (hLOneSpec F₁ ρ₁ hPhiSpec) m' hm'
  have hNCastNe : (N : L₁) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hEventuallyNonneg : ∀ᶠ w' in Filter.cofinite, 0 ≤ m'.finLogNorm2 w' := by
    filter_upwards [finitePlace_eq_one_cofinite ha, finitePlace_eq_one_cofinite hNCastNe,
      finitePlace_family_eq_one_cofinite (algebraMap L L₁ ∘ y)] with w' hwa hPlaceVal hwy
    have hsup : Real.log (⨆ c, FinitePlace.mk w' ((algebraMap L L₁ ∘ y) c)) = 0 := by
      refine log_iSup_zero_or_one _ fun c => ?_
      by_cases hc : (algebraMap L L₁ ∘ y) c = 0
      · left
        rw [hc, map_zero]
      · exact Or.inr (hwy c hc)
    have := hbound w'
    rw [hwa, hPlaceVal, hsup] at this
    simpa using this
  have hfac := hApprox g L L₁ _ _ φ hcomp (fun x hx => hclosed x hx.isAlgebraic) m m' hm hm'
    hmComp hcoeff
  choose p hp using fun w : HeightOneSpectrum (𝓞 L) => exists_prime_over (L := L₁) w
  have hinj : Function.Injective p := fun w v h =>
    HeightOneSpectrum.ext (by rw [← hp w, ← hp v, h])
  rw [Filter.eventually_cofinite] at hEventuallyNonneg ⊢
  refine (hEventuallyNonneg.preimage hinj.injOn).subset fun w hw => ?_
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, not_le] at hw ⊢
  rw [hfac w (p w) (hp w)]
  exact coe_mul_neg_of_pos (cast_ramification_idx_mul_inertia_deg_pos (p w)) hw

end ArithmeticCore.AbelianHeights2
