/- Reading edition
Combines several imported estimates with a level condition to derive a final height bound,
with lemmas transferring regularity along base change and finding primes lying above a
given prime.
-/

module
public import P.AbelianHeights.F.FiniteLogNormInputStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain

variable {g : ℕ}

private lemma regular_of_base_change_norms {K L E E' : Type} [Field K] [Field L] [Algebra K L]
    [Field E] [Algebra K E] [Field E'] [Algebra L E'] (m : ImportedTopFormModel K E g)
    (m' : ImportedTopFormModel L E' g) (hm : m.Regular2)
    (hArchNormEq : ∀ s : L →+* ℂ, m'.archSqNorm2 s = m.archSqNorm2 (s.comp (algebraMap K L))) :
    m'.Regular2 := fun s => by
  rw [hArchNormEq]
  exact hm _

private lemma exists_height_one_prime_under_eq {K L : Type} [Field K] [Field L] [Algebra K L]
    (w : HeightOneSpectrum (𝓞 K)) :
    ∃ w' : HeightOneSpectrum (𝓞 L), w'.asIdeal.under (𝓞 K) = w.asIdeal := by
  obtain ⟨Q, -, hQ, hLies⟩ := Ideal.exists_ideal_over_prime_of_isIntegral w.asIdeal
    (⊥ : Ideal (𝓞 L)) (by simp [← RingHom.ker_eq_comap_bot])
  refine ⟨⟨Q, hQ, fun h => w.ne_bot ?_⟩, hLies⟩
  rw [← hLies, h]
  simp [← RingHom.ker_eq_comap_bot]

private lemma ramification_idx_mul_inertia_deg_pos {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (w' : HeightOneSpectrum (𝓞 L)) :
    0 < w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) :=
  Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)

theorem height_bound_from_inputs : heightBoundFromInputs := by
  intro hSetExists hIdem hAuxInput hApprox hAlg g
  obtain ⟨M₁, hM₁, h₁⟩ := hSetExists g
  obtain ⟨M₂, hM₂, h₂⟩ := hAlg g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy hζ hCompat F _ _ ρ hρ m hm w => ?_⟩
  have d₁ : M₁ ∣ M := (dvd_mul_right _ _).trans hdvd
  have d₂ : M₂ ∣ M := (dvd_mul_left _ _).trans hdvd
  obtain ⟨N, N₁, -, hLift, hloc⟩ := h₁ M hM d₁
  obtain ⟨L₁, _, _, _, i₁, hi₁, -, hLOneSpec⟩ := hLift τ hτ L i y hy hζ hCompat
  have hclosed := h₂ M hM d₂ τ hτ L i y hy hCompat hζ F ρ hρ
  obtain ⟨F₁, _, _, ρ₁, φ, hPhiSpec, hRhoCompat, hcomp⟩ :=
    hIdem g M hM τ L i L₁ i₁ F ρ hτ hi₁ hρ hCompat hclosed
  obtain ⟨m', hMemPrime, hcoeff, hArchNormEq⟩ := hAuxInput g L L₁ _ _ φ hcomp m
  have hm' := regular_of_base_change_norms m m' hm hArchNormEq
  have hy₁ : isScaledEmbedding i₁ (thetaConstant M τ) (algebraMap L L₁ ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    refine ⟨κ, ?_⟩
    rw [hκ, ← hi₁]
    rfl
  have hζ₁ : ∃ ζ : L₁, IsPrimitiveRoot ζ (M ^ 2) := by
    obtain ⟨ζ, hζ⟩ := hζ
    exact ⟨algebraMap L L₁ ζ, hζ.map_of_injective (algebraMap L L₁).injective⟩
  obtain ⟨a, -, hbound⟩ :=
    hloc τ hτ L₁ i₁ _ hy₁ hζ₁ hRhoCompat F₁ ρ₁ hPhiSpec (hLOneSpec F₁ ρ₁ hPhiSpec) m' hm'
  obtain ⟨w', hw'⟩ := exists_height_one_prime_under_eq (L := L₁) w
  have heq := hApprox g L L₁ _ _ φ hcomp (fun x hx => hclosed x hx.isAlgebraic) m m' hm hm'
    hMemPrime hcoeff w w' hw'
  have hpos : (0 : ℝ) <
      ((w'.asIdeal.ramificationIdx (𝓞 L) * w'.asIdeal.inertiaDeg (𝓞 L) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (ramification_idx_mul_inertia_deg_pos w')
  intro hbot
  rw [hbot, EReal.coe_mul_bot_of_pos hpos] at heq
  have hle := hbound w'
  rw [heq, le_bot_iff] at hle
  exact EReal.coe_ne_bot _ hle

end ArithmeticCore.AbelianHeights2
