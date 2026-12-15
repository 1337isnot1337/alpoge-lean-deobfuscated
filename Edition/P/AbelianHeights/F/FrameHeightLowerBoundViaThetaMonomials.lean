/- Reading edition
Introduces homogeneous monomials multiplying frame variables by a power of one theta
coordinate, computes their degree and evaluation, and converts norm bounds on theta
products into an eventual lower bound for frame heights.
-/

module
public import P.AbelianHeights.T.ThetaHeightDiscriminantAssembly
public import P.AbelianHeights.T.ThetaProductFrameDeterminantBound
public import P.AbelianHeights.N.NonvanishingThetaCharacteristics
public import P.Arithmetic.H.HeightBoundForScaledHomogeneousRoots

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

def thetaProductMonomial {M : ℕ} (σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) (r : ℕ) (a : ThetaCharacteristic g M) :
    MvPolynomial (ThetaCharacteristic g M) ℚ :=
  (∏ s, MvPolynomial.X (σ s)) * MvPolynomial.X a ^ r

theorem thetaProductMonomial_isHomogeneous {M : ℕ} (σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) (r : ℕ)
    (a : ThetaCharacteristic g M) : (thetaProductMonomial σ r a).IsHomogeneous (4 ^ g + r) := by
  have hProdHom : (∏ s, (MvPolynomial.X (σ s) : MvPolynomial (ThetaCharacteristic g M) ℚ)).IsHomogeneous
      (∑ _s : ThetaCharacteristic g 2, 1) :=
    MvPolynomial.IsHomogeneous.prod _ _ _ fun s _ => MvPolynomial.isHomogeneous_X ℚ (σ s)
  have hPowHom := (MvPolynomial.isHomogeneous_X ℚ a).pow r
  rw [Finset.sum_const, Finset.card_univ, card_contact_derivation_frame_two, smul_eq_mul, mul_one] at hProdHom
  rw [one_mul] at hPowHom
  exact hProdHom.mul hPowHom

theorem aeval_thetaProductMonomial {M : ℕ} (σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M) (r : ℕ)
    (a : ThetaCharacteristic g M) (f : ThetaCharacteristic g M → ℂ) :
    MvPolynomial.aeval f (thetaProductMonomial σ r a) = (∏ s, f (σ s)) * f a ^ r := by
  simp [thetaProductMonomial, map_prod]

theorem exists_frameHeight_bound_of_norm_bound {M T r : ℕ} (hi : frameIntegralDependence g M) (hM : 0 < M) (h4 : 4 ∣ M) (hT : 0 < T)
    (hr : 4 ^ g + r = thetaFrameExponent g * T) {C : ℝ}
    (hC : ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
      ∀ σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M, IsThetaResidueSelector σ →
        ‖selectedThetaConstantProduct M τ σ‖ * ‖thetaConstant M τ‖ ^ r ≤ C * ‖thetaFrameDeterminant M τ‖ ^ T) :
    ∃ C' : ℕ → ℝ, HeightLowerBound2 g M ((r : ℝ) / T) C' := by
  classical
  have key : ∀ σ : ThetaCharacteristic g 2 → ThetaCharacteristic g M, ∃ weight20 : ℝ, 0 ≤ weight20 ∧ (IsThetaResidueSelector σ →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ → ∀ (L : Type) [Field L] [NumberField L] (φ : L →+* ℂ)
        (x : ThetaCharacteristic g M → L) (w : Frame g M → L) (s t : ℂ), s ≠ 0 → t ≠ 0 → w ≠ 0 →
        (∀ a, s * φ (x a) = MvPolynomial.aeval (thetaConstant M τ) (thetaProductMonomial σ r a)) →
        (fun k => t * φ (w k)) = thetaFrameDeterminant M τ →
        Height.logHeight x ≤ T * Height.logHeight w + weight20 * Module.finrank ℚ L) := by
    intro σ
    by_cases hσ : IsThetaResidueSelector σ
    · have hb : ∀ a : ThetaCharacteristic g M, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Frame g M) ℚ),
          (∀ j, (Q j).IsHomogeneous (j * T)) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, sourceSiegel τ →
            MvPolynomial.aeval (thetaConstant M τ) (thetaProductMonomial σ r a) ^ m + ∑ j ∈ Finset.range m,
              MvPolynomial.aeval (thetaFrameDeterminant M τ) (Q (m - j)) *
                MvPolynomial.aeval (thetaConstant M τ) (thetaProductMonomial σ r a) ^ j = 0 := by
        intro a
        refine hi T (thetaProductMonomial σ r a) (hr ▸ thetaProductMonomial_isHomogeneous σ r a) ⟨C, fun τ hτ => ?_⟩
        rw [aeval_thetaProductMonomial, norm_mul, norm_pow]
        refine le_trans ?_ (hC τ hτ σ hσ)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ a) r)
          (norm_nonneg _)
      choose m Q hQ heq using hb
      obtain ⟨C₀, hC₀, hLeftEstimate2⟩ := ArithmeticCore.HeightUnderFieldExtension.logHeight_le_of_scaled_root_equations T m Q hQ
      refine ⟨C₀, hC₀, fun _ τ hτ L _ _ φ x w s t hs ht hw hx hW => hLeftEstimate2 L φ x w s t hs ht hw fun a => ?_⟩
      rw [hx a, hW]
      exact heq a τ hτ
    · exact ⟨0, le_rfl, fun h => absurd h hσ⟩
  choose weight20 hTermNonneg18 hLeftPart using key
  refine ⟨fun d => (∑ σ, weight20 σ) * d / T, ?_⟩
  intro τ hτ L L' _ _ _ _ _ i y w hy hw
  obtain ⟨σ, hσ, hχ⟩ := exists_char_theta_const_ne_zero hM h4 hτ
  obtain ⟨κ, hκ⟩ := hy
  obtain ⟨κ', hκ'⟩ := hw
  have hθ : ∀ c, thetaConstant M τ c = κ * i (algebraMap L L' (y c)) := fun c => by
    rw [hκ]; rfl
  have hχ' : ∀ s, thetaConstant M τ (σ s) ≠ 0 := fun s =>
    Finset.prod_ne_zero_iff.mp hχ s (Finset.mem_univ s)
  have hKappaNe : κ ≠ 0 := by
    have h := hχ' default
    rw [hθ] at h
    exact left_ne_zero_of_mul h
  have hYNe : ∀ s, algebraMap L L' (y (σ s)) ≠ 0 := fun s h => hχ' s (by rw [hθ, h, map_zero, mul_zero])
  have hθ₀ : thetaConstant M τ ≠ 0 := fun h => hχ' default (by rw [h]; rfl)
  have hpos : 0 < ‖selectedThetaConstantProduct M τ σ‖ * ‖thetaConstant M τ‖ ^ r :=
    mul_pos (norm_pos_iff.mpr hχ) (pow_pos (norm_pos_iff.mpr hθ₀) r)
  have hTauNe : thetaFrameDeterminant M τ ≠ 0 := by
    intro h
    have hb := hC τ hτ σ hσ
    rw [h, norm_zero, zero_pow hT.ne', mul_zero] at hb
    linarith
  have hKappaNeZero : κ' ≠ 0 := by
    rintro rfl
    exact hTauNe (by rw [hκ', zero_smul])
  have hw₀ : w ≠ 0 := by
    rintro rfl
    apply hTauNe
    rw [hκ']
    ext k
    simp
  set χ : L' := ∏ s, algebraMap L L' (y (σ s)) with hChiDef
  have hχ₀ : χ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hYNe s
  have hLeftEstimate2 := hLeftPart σ hσ τ hτ L' i (χ • (algebraMap L L' ∘ y) ^ r) w (κ ^ (4 ^ g + r)) κ'
    (pow_ne_zero _ hKappaNe) hKappaNeZero hw₀ (fun a => ?_) (by rw [hκ']; rfl)
  · rw [Height.logHeight_smul_eq_logHeight _ hχ₀, Height.logHeight_pow, ArithmeticCore.HeightUnderFieldExtension.log_height_algebra_map] at hLeftEstimate2
    have hfr : Module.finrank ℚ L * Module.finrank L L' = Module.finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
    have hn : 0 < Module.finrank L L' := by
      refine Nat.pos_of_ne_zero fun h => ?_
      rw [h, mul_zero] at hfr
      exact (Module.finrank_pos (R := ℚ) (M := L')).ne' hfr.symm
    have hFinrank : (Module.finrank ℚ L' : ℝ) = Module.finrank ℚ L * Module.finrank L L' := by
      rw [← hfr]; push_cast; ring
    rw [hFinrank] at hLeftEstimate2
    have hle : weight20 σ ≤ ∑ σ, weight20 σ := Finset.single_le_sum (fun σ _ => hTermNonneg18 σ) (Finset.mem_univ σ)
    have hnR : (0 : ℝ) < Module.finrank L L' := by exact_mod_cast hn
    have hTR : (0 : ℝ) < T := by exact_mod_cast hT
    have hd : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
    have hle' : weight20 σ * (Module.finrank ℚ L * Module.finrank L L') ≤
        (∑ σ, weight20 σ) * (Module.finrank ℚ L * Module.finrank L L') :=
      mul_le_mul_of_nonneg_right hle (by positivity)
    have hHeightBound : (r : ℝ) * (Module.finrank L L' * Height.logHeight y) ≤
        T * Height.logHeight w + (∑ σ, weight20 σ) * (Module.finrank ℚ L * Module.finrank L L') := by linarith
    unfold relativeLogHeight3
    rw [div_mul_eq_mul_div, div_add_div _ _ hnR.ne' hTR.ne', div_le_div_iff₀ hTR (by positivity)]
    nlinarith
  · rw [aeval_thetaProductMonomial]
    simp only [hθ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_contact_derivation_frame_two,
      Pi.smul_apply, Pi.pow_apply, Function.comp_apply, smul_eq_mul, map_mul, map_pow, map_prod, hChiDef]
    ring

theorem eventual_frame_height_lower_bound (hr : thetaReductionScaling) (hi : frameIntegralDependenceEventually) : eventualFrameHeightLowerBound := by
  intro g _ ε hε
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈ε⁻¹⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨T, hTDef⟩ : ∃ T : ℕ, T = 4 ^ g * N := ⟨_, rfl⟩
  have hk : 1 ≤ thetaFrameExponent g := by unfold thetaFrameExponent; omega
  have hNPos : 0 < N := by omega
  have hT : 0 < T := by rw [hTDef]; positivity
  have hPowLe : 4 ^ g ≤ thetaFrameExponent g * T := by
    rw [hTDef]
    calc 4 ^ g ≤ 4 ^ g * N := Nat.le_mul_of_pos_right _ hNPos
      _ ≤ thetaFrameExponent g * (4 ^ g * N) := Nat.le_mul_of_pos_left _ hk
  obtain ⟨r, hr'⟩ : ∃ r : ℕ, 4 ^ g + r = thetaFrameExponent g * T := ⟨_, Nat.add_sub_of_le hPowLe⟩
  obtain ⟨M₀, hMZero⟩ := theta_product_bound_of_reduction hr g T r hr'
  obtain ⟨M₁, hM₁⟩ := hi g
  refine ⟨4 * (M₀ + M₁ + 1), by positivity, fun M hM hdvd => ?_⟩
  have h4 : 4 ∣ M := dvd_trans (dvd_mul_right 4 _) hdvd
  have hle : M₀ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  have hle₁ : M₁ ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    omega
  obtain ⟨C, hC⟩ := hMZero M hM hle h4
  obtain ⟨C', hC'⟩ := exists_frameHeight_bound_of_norm_bound (hM₁ M hM hle₁ h4) hM h4 hT hr' hC
  refine ⟨C', fun τ hτ L L' _ _ _ _ _ i y w hy hw => le_trans ?_ (hC' τ hτ L L' i y w hy hw)⟩
  refine mul_le_mul_of_nonneg_right ?_ (Height.logHeight_nonneg y)
  have hrR : (r : ℝ) = thetaFrameExponent g * T - 4 ^ g := by
    have : ((4 ^ g + r : ℕ) : ℝ) = ((thetaFrameExponent g * T : ℕ) : ℝ) := by rw [hr']
    push_cast at this
    linarith
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hceil : ε⁻¹ ≤ ⌈ε⁻¹⌉₊ := Nat.le_ceil _
  have hNCast : (N : ℝ) = ⌈ε⁻¹⌉₊ + 1 := by rw [hN]; push_cast; ring
  have hEpsN : 1 ≤ ε * N := by
    rw [hNCast]
    have : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    nlinarith
  have hTCast2 : (T : ℝ) = 4 ^ g * N := by rw [hTDef]; push_cast; ring
  rw [hrR, le_div_iff₀ hTR, hTCast2]
  have hFourPow : (0 : ℝ) < 4 ^ g := by positivity
  nlinarith

end ArithmeticCore.AbelianHeights2
