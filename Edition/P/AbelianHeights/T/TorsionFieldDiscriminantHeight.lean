/- Reading edition
Defines discriminant bounds for torsion fields with a 2 log D! error, a construction of
theta coordinates over torsion fields, and combines them into height bounds for theta
constants of abelian varieties.
-/

module
public import P.AbelianHeights.F.FaltingsHeightUpperBounds
public import P.AbelianHeights.D.DiscriminantToHeightBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.FaltingsHeightBounds

open NumberField IsDedekindDomain Module AlgebraicGeometry Height

def discriminantFactorialTerm (D : ℕ) : ℝ :=
  2 * Real.log D.factorial

def TorsionDiscriminantBound (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ D d : ℕ, ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    [NumberField L], K ≤ L → finrank ℚ K ≤ d → finrank ℚ L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → IsFixedByInertiaAt w L) →
      Real.log |(discr L : ℝ)| / finrank ℚ L ≤ normalizedLogNormDiscriminant K S + C D d

def TorsionFieldThetaConstruction (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ d : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety2 K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.points2 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.HasGoodReductionAt2 w) →
        AbelianVariety2.IsNormalizedUniformization t u →
      ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : ThetaCharacteristic (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        K ≤ L ∧ sourceSiegel τ ∧ isScaledEmbedding i (thetaConstant M τ) y ∧ finrank ℚ L ≤ D g M d ∧
          isUniformizationLattice u τ N R ∧
          ∀ w ∉ S, (((D g M d).factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → IsFixedByInertiaAt w L

def TorsionFieldHeightBound (M₀ : ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ g n : ℕ, 0 < M₀ g n ∧ 8 ∣ M₀ g n ∧ ∀ M : ℕ, 0 < M → M₀ g n ∣ M → ∀ d : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : AbelianVariety2 K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.points2 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.HasGoodReductionAt2 w) →
        AbelianVariety2.IsNormalizedUniformization t u →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : ThetaCharacteristic (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        sourceSiegel τ ∧ isScaledEmbedding i (thetaConstant M τ) y ∧ finrank ℚ L ≤ D g M d ∧
          isUniformizationLattice u τ N R ∧
          2 * logHeight y / finrank ℚ L ≤ (8 * g + 1 / (n + 1 : ℝ)) * normalizedLogNormDiscriminant K S + C g n M d

def torsionHeightConstant (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (heightBound21 : ℕ → ℕ → ℝ)
    (g n M d : ℕ) : ℝ :=
  (8 * g + 1 / (n + 1 : ℝ)) * heightBound21 (D g M d) d +
    ∑ k ∈ Finset.range (D g M d + 1), (C₁ (8 * g) n M k : ℝ)

def TorsionDiscriminantFactorialHolds : Prop :=
  TorsionDiscriminantBound fun D _ => discriminantFactorialTerm D

def TorsionHeightFromDiscriminant : Prop :=
  ∀ (M₁ : ℕ → ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (heightBound21 : ℕ → ℕ → ℝ),
    thetaHeightBoundWith M₁ C₁ → TorsionFieldThetaConstruction D → TorsionDiscriminantBound heightBound21 →
      TorsionFieldHeightBound (fun g n => 8 * M₁ (8 * g) n) D (torsionHeightConstant C₁ D heightBound21)

theorem torsion_field_height_bound_exists {M₀ : ℕ → ℕ → ℕ} {D : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ → ℕ → ℝ}
    (h : TorsionFieldHeightBound M₀ D C) : thetaModelHeightBound2 := by
  intro g ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨hpos, hEightFactor, h'⟩ := h g n
  refine ⟨M₀ g n, hpos, hEightFactor, fun M hM hdvd d => ⟨D g M d, C g n M d, ?_⟩⟩
  intro K _ X S σ U t u hK hX hDegBound37 hExpProd
  obtain ⟨L, _, _, i, τ, y, N, R, hτ, hy, hRSpec, hfac, hb⟩ :=
    h' M hM hdvd d K X S σ U t u hK hX hDegBound37 hExpProd
  refine ⟨L, inferInstance, inferInstance, i, τ, y, N, R, hτ, hy, hRSpec, hfac, hb.trans ?_⟩
  have hw : 0 ≤ normalizedLogNormDiscriminant K S := by
    unfold normalizedLogNormDiscriminant
    refine div_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _) ?_)
      (Nat.cast_nonneg _)
    exact log_abs_discr_nonneg48 K
  have : (8 * g + 1 / (n + 1 : ℝ)) ≤ 8 * g + ε := by linarith
  nlinarith

theorem exists_torsion_discriminant_bound {C : ℕ → ℕ → ℝ} (h : TorsionDiscriminantBound C) :
    rootDiscriminantBound2 :=
  fun D d => ⟨C D d, fun K L _ _ hKL hK hL S hS => h D d K L hKL hK hL S hS⟩

theorem exists_torsion_field_construction {D : ℕ → ℕ → ℕ → ℕ} (h : TorsionFieldThetaConstruction D) :
    thetaModelFieldControl :=
  fun g M hM hEightFactor d => ⟨D g M d, fun K _ X S σ U t u hK hX hDegBound37 hExpProd =>
    h g M hM hEightFactor d K X S σ U t u hK hX hDegBound37 hExpProd⟩

theorem torsion_field_height_bound_factorial (hS : TorsionHeightFromDiscriminant)
    (hR : TorsionDiscriminantFactorialHolds) {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    {D : ℕ → ℕ → ℕ → ℕ} (hθ : thetaHeightBoundWith M₁ C₁) (hA : TorsionFieldThetaConstruction D) :
    TorsionFieldHeightBound (fun g n => 8 * M₁ (8 * g) n) D
      (torsionHeightConstant C₁ D fun D _ => discriminantFactorialTerm D) :=
  hS M₁ C₁ D _ hθ hA hR

end ArithmeticCore.AbelianHeights2.FaltingsHeightBounds
