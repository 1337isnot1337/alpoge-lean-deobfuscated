/- Reading edition
Proves parameter-scaling, square-root, triangle-inequality, and equivariance lemmas and
combines them to show that for most good primes the Witt reduction of stacked graded
families matches the mixed residual sum within 60o + 61/T.
-/

module
public import P.Zeta.C.CellIndicatorProfiles
public import P.Zeta.M.ModularDigitReductionErrors
public import P.Zeta.A.ApproximationAdditivityAndConeReduction
public import P.ZeroEstimates.P.PartitionPathApproximationBounds
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.C.ConeShiftInvarianceAndReductionError
public import P.ZeroEstimates.M.MixedRowsBoxSumSplitting
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.PartitionPath
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

private theorem log_le_lam (sc : InfiniteDepthScaling) (hT : PrimePowerApproximation.isAdmissible2 sc) : sc.G ^ 20 * sc.T ^ 400 ≤ sc.ω.Λ := by
  have hTPos4 : 0 < sc.T := by linarith [sc.hundred_le_T]
  have hGPos11 : 0 < sc.G := lt_of_lt_of_le hTPos4 sc.threshold_le_half
  have he : sc.e ≤ (sc.T ^ 20)⁻¹ := by
    have := hT.2.2
    rwa [Real.rpow_neg hTPos4.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have h1 : sc.G * sc.T ^ 20 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ sc.tPowInvPos]
    have : sc.e * sc.T ^ 20 ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]; exact he
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 20
  calc sc.G ^ 20 * sc.T ^ 400 = (sc.G * sc.T ^ 20) ^ 20 := by ring
    _ ≤ (sc.G / sc.e) ^ 20 := h2
    _ ≤ sc.ω.Λ := sc.lambdaLe


private theorem scaled_error_ratio_le_inv_sq {S B B' T Λ : ℝ} (hS : 1 ≤ S) (hT : 100 ≤ T) (hSumLe37 : B + B' ≤ 10 ^ 6 * S ^ 2) (hΛ : 10 ^ 8 * S ^ 3 * T ^ 8 ≤ Λ) :
    (B + B' + 2000 * S * (2 * S / (1 / T ^ 2))) / (1 / (8 * S * T ^ 4) * Λ) ≤ 1 / T ^ 2 := by
  have hTPos4 : 0 < T := by linarith
  have hS0 : 0 < S := by linarith
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e1 : 2000 * S * (2 * S / (1 / T ^ 2)) = 4000 * S ^ 2 * T ^ 2 := by field_simp; ring
  have e2 : 1 / (8 * S * T ^ 4) * Λ = Λ / (8 * S * T ^ 4) := by ring
  rw [e1, e2, div_div_eq_mul_div, div_le_div_iff₀ hLambdaPos (by positivity)]
  have hTSqLower2 : (10 : ℝ) ^ 4 ≤ T ^ 2 := by nlinarith
  have hT6Pos : 0 < T ^ 6 := by positivity
  have k1_2 : (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 4) * T ^ 2 ≤
      (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) := by
    have : (B + B' + 4000 * S ^ 2 * T ^ 2) ≤ 10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2 := by linarith
    have hRhsNonneg : 0 ≤ 8 * S * T ^ 6 := by positivity
    calc (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 4) * T ^ 2
        = (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hRhsNonneg
  have k2 : (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) ≤ 10 ^ 8 * S ^ 3 * T ^ 8 := by
    have hS3T6Nonneg : 0 ≤ S ^ 3 * T ^ 6 := by positivity
    have : (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) =
        S ^ 3 * T ^ 6 * (8 * 10 ^ 6 + 32000 * T ^ 2) := by ring
    rw [this, show (10 : ℝ) ^ 8 * S ^ 3 * T ^ 8 = S ^ 3 * T ^ 6 * (10 ^ 8 * T ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hS3T6Nonneg
  nlinarith

private theorem rpow_one_thousandth_le {T : ℝ} (hT : 1 ≤ T) : T ^ (1 / 1000 : ℝ) ≤ T := by
  calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    _ = T := Real.rpow_one T


private theorem scale_powers_le_G_T_bound {G T S : ℝ} (hT : 100 ≤ T) (hTLeG : T ≤ G) (h0 : 0 ≤ S) (hS : S ≤ 10 * G * T ^ 8) :
    S ^ 10 ≤ G ^ 20 * T ^ 400 ∧ 10 ^ 8 * S ^ 3 * T ^ 8 ≤ G ^ 20 * T ^ 400 := by
  have hHundredLeT2 : (1 : ℝ) ≤ T := by linarith
  have hOneLeG9 : (1 : ℝ) ≤ G := by linarith
  have hc : (0 : ℝ) ≤ 10 * G * T ^ 8 := by positivity
  have hG : ∀ k : ℕ, k ≤ 20 → G ^ k ≤ G ^ 20 := fun k hk => pow_le_pow_right₀ hOneLeG9 hk
  have hPowMono : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b h => pow_le_pow_right₀ hHundredLeT2 h
  have hHundredLe : ∀ k : ℕ, (100 : ℝ) ^ k ≤ T ^ k := fun k => pow_le_pow_left₀ (by norm_num) hT k
  constructor
  · calc S ^ 10 ≤ (10 * G * T ^ 8) ^ 10 := pow_le_pow_left₀ h0 hS 10
      _ = G ^ 10 * (10 ^ 10 * T ^ 80) := by ring
      _ ≤ G ^ 20 * (T ^ 320 * T ^ 80) := by
          refine mul_le_mul (hG 10 (by norm_num)) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (10 : ℝ) ^ 10 ≤ 100 ^ 320 :=
                (show (10 : ℝ) ^ 10 = 100 ^ 5 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by norm_num)
            _ ≤ T ^ 320 := hHundredLe 320
      _ = G ^ 20 * T ^ 400 := by ring
  · calc 10 ^ 8 * S ^ 3 * T ^ 8 ≤ 10 ^ 8 * (10 * G * T ^ 8) ^ 3 * T ^ 8 := by
          gcongr
      _ = G ^ 3 * (10 ^ 11 * T ^ 32) := by ring
      _ ≤ G ^ 20 * (T ^ 368 * T ^ 32) := by
          refine mul_le_mul (hG 3 (by norm_num)) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (10 : ℝ) ^ 11 ≤ 100 ^ 368 :=
                le_trans (by norm_num : (10 : ℝ) ^ 11 ≤ 100 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))
            _ ≤ T ^ 368 := hHundredLe 368
      _ = G ^ 20 * T ^ 400 := by ring

private theorem sqrt_eight_mul_inv_eq_inv_sq {S T : ℝ} (hS : 0 < S) (hT : 0 < T) : √(8 * S * (1 / (8 * S * T ^ 4))) = 1 / T ^ 2 := by
  have : 8 * S * (1 / (8 * S * T ^ 4)) = (1 / T ^ 2) ^ 2 := by field_simp
  rw [this, Real.sqrt_sq (by positivity)]

private theorem smul_box_add {K : Type} [Field K] (W : EquivariantModel K) (g : RenamingGroup) (a b : W.M.F) :
    g • a ⊞₂ g • b = g • (a ⊞₂ b) := by
  simp only [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_add]

private theorem sum_three_tail_fractions_le {T G Λ : ℝ} (hHundredLeT2 : 100 ≤ T) (hTLeG : T ≤ G) (hΛ : G ^ 20 * T ^ 400 ≤ Λ) :
    (T ^ 8 + G + 2000 * (T ^ 8 + G + 1) * (2 * (T ^ 8 + G + 1) / (1 / T ^ 2))) /
        (1 / (8 * (T ^ 8 + G + 1) * T ^ 4) * Λ) +
      (G + 10 ^ 5 * (T ^ 8 + G) ^ 2 + 2000 * (G + 2 * (T ^ 8 + G) + 1) *
          (2 * (G + 2 * (T ^ 8 + G) + 1) / (1 / T ^ 2))) /
        (1 / (8 * (G + 2 * (T ^ 8 + G) + 1) * T ^ 4) * Λ) +
      (G + 10 ^ 5 * (T ^ 8 + G) ^ 2 + 2000 * (G + 2 * (T ^ 8 + G) + 1) *
          (2 * (G + 2 * (T ^ 8 + G) + 1) / (1 / T ^ 2))) /
        (1 / (8 * (G + 2 * (T ^ 8 + G) + 1) * T ^ 4) * Λ) ≤ 2 / T := by
  have hTPos4 : 0 < T := by linarith
  have hGPos11 : 0 < G := by linarith
  have hOneLeG9 : (1 : ℝ) ≤ G := by linarith
  have hOneLeT8 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
  have hTEightLeGTEight : T ^ 8 ≤ G * T ^ 8 := le_mul_of_one_le_left (by positivity) hOneLeG9
  have hGLeGTEight : G ≤ G * T ^ 8 := le_mul_of_one_le_right hGPos11.le hOneLeT8
  set S₁ := T ^ 8 + G + 1 with hS₁
  set S₂ := T ^ 8 + G with hS₂
  set S₃ := G + 2 * S₂ + 1 with hApplied7
  have hOneLeSOne3 : 1 ≤ S₁ := by rw [hS₁]; linarith
  have hOneLeSTwo : 1 ≤ S₂ := by rw [hS₂]; linarith
  have hSTwoLeSThree : S₂ ≤ S₃ := by rw [hApplied7]; linarith
  have hApplied := scale_powers_le_G_T_bound hHundredLeT2 hTLeG (by linarith) (show S₁ ≤ 10 * G * T ^ 8 by rw [hS₁]; linarith)
  have hSThreeEstimate := scale_powers_le_G_T_bound hHundredLeT2 hTLeG (by linarith) (show S₃ ≤ 10 * G * T ^ 8 by rw [hApplied7, hS₂]; linarith)
  have hB₁ : T ^ 8 + G ≤ 10 ^ 6 * S₁ ^ 2 := by
    have hT8LeS1 : T ^ 8 + G ≤ S₁ := by rw [hS₁]; linarith
    have k1_2 : S₁ ≤ S₁ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hOneLeSOne3
    have k2 : 0 ≤ S₁ ^ 2 := sq_nonneg _
    linarith
  have hS3Bound : G + 10 ^ 5 * S₂ ^ 2 ≤ 10 ^ 6 * S₃ ^ 2 := by
    have k1_2 : S₂ ^ 2 ≤ S₃ ^ 2 := pow_le_pow_left₀ (by linarith) hSTwoLeSThree 2
    have k2 : G ≤ S₂ := by rw [hS₂]; linarith
    have hS2LeSq : S₂ ≤ S₂ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) hOneLeSTwo
    linarith
  have s1 := scaled_error_ratio_le_inv_sq (S := S₁) (B := T ^ 8) (B' := G) (Λ := Λ) hOneLeSOne3 hHundredLeT2 hB₁ (hApplied.2.trans hΛ)
  have s2 := scaled_error_ratio_le_inv_sq (S := S₃) (B := G) (B' := 10 ^ 5 * S₂ ^ 2) (Λ := Λ) (by linarith) hHundredLeT2 hS3Bound (hSThreeEstimate.2.trans hΛ)
  have hThreeLe : 3 / T ^ 2 ≤ 2 / T := by
    rw [div_le_div_iff₀ (by positivity) hTPos4]
    have := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ 2 * T by linarith) hTPos4.le
    nlinarith
  have hSumThree : 1 / T ^ 2 + 1 / T ^ 2 + 1 / T ^ 2 = 3 / T ^ 2 := by ring
  linarith

private theorem dist_box_add_assoc_trans {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {L a u v z : X} {c₁ c₂ : ℝ}
    (h₁ : dist L (a ⊞₂ u) ≤ c₁) (h₂ : dist u (v ⊞₂ z) ≤ c₂) : dist L (a ⊞₂ (v ⊞₂ z)) ≤ c₁ + c₂ := by
  have k := MetricCone.dist_box_eq_of_compatible a u a (v ⊞₂ z)
  rw [dist_self, zero_add] at k
  linarith [dist_triangle L (a ⊞₂ u) (a ⊞₂ (v ⊞₂ z))]

private theorem combined_witt_error_le {o T : ℝ} (ho : 0 ≤ o) (hHundredLeT2 : 100 ≤ T) :
    2 * (o + (o + 2 / T ^ 2) + 4 * (1 / T ^ 2)) + 1 / T ^ 2 + (2 * (1 / T ^ 2 + o + 4 * (1 / T ^ 2)) + 1 / T ^ 2) ≤
      60 * o + 61 / T := by
  have hTPos4 : 0 < T := by linarith
  have e : 2 * (o + (o + 2 / T ^ 2) + 4 * (1 / T ^ 2)) + 1 / T ^ 2 +
      (2 * (1 / T ^ 2 + o + 4 * (1 / T ^ 2)) + 1 / T ^ 2) = 6 * o + 24 / T ^ 2 := by ring
  have hTwentyFourLe : 24 / T ^ 2 ≤ 61 / T := by
    rw [div_le_div_iff₀ (by positivity) hTPos4]
    have := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ 61 * T by linarith) hTPos4.le
    nlinarith
  linarith

theorem reduce_filtration_mix_rows_error_bound {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc)
    (hCardSigmaBound : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {ξ : StructuralData w (∀ α, ZMod (Q α))} {y : StructuralData w (∀ α, ZMod (q α))}
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hAdmissible23 : TransferCertificate.HasUniformPathApproximation ξ sc.G sc.G o) (hyR : TransferCertificate.HasUniformPathApproximation y sc.G sc.G o) :
    sc.ω.ForMostGoodPrimes (2 / sc.T) fun P => ∀ (A : SampleDomain → ∀ α, ZMod (Q α)) (X : SampleDomain → ∀ α, ZMod (q α)),
      Uniform2 (fun o => (A o, X o)) →
      dist (w.A.restrictValue P (ξ.Y A ⊞₂ (StructuralData.addFamily (StructuralData.stack fun _ : σ => StructuralData.scaledPartitionFamily θ) y).Y X))
        (w.A.restrictValue P (ξ.Y A) ⊞₂ (mixRows (w.A.res P) (fun α o => X o α) (fun _ => θ) ⊞₂ w.A.restrictValue P (y.Y X))) ≤
          60 * o + 61 / sc.T ∧
      dist (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o)) ⊞₂ (StructuralData.addFamily (StructuralData.stack fun _ : σ => StructuralData.scaledPartitionFamily θ) y).Y X))
        (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o))) ⊞₂
          (mixRows (w.A.res P) (fun α o => X o α) (fun _ => θ) ⊞₂ w.A.restrictValue P (y.Y X))) ≤ 60 * o + 61 / sc.T := by
  classical
  have hHundredLeT2 : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hGPos11 : 0 < sc.G := by linarith
  have hΛ := log_le_lam sc hT
  have hoLeInvSqrtT : o ≤ sc.T ^ (-(1 / 2 : ℝ)) := ho
  have hRpowLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := rpow_one_thousandth_le (by linarith)
  obtain ⟨Z, hZSpec, -⟩ := exists_nondegenerate_indep ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) (Z := fun _ : SampleDomain => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A₀ : SampleDomain → ∀ α, ZMod (Q α) := fun o => (Z o).1 with hAZeroDef
  set X₀ : SampleDomain → ∀ α, ZMod (q α) := fun o => (Z o).2 with hXZeroDef
  have hNondegPair : Uniform2 fun o => (A₀ o, X₀ o) := hZSpec
  have hA : Uniform2 A₀ := nondegenerate_fst_of_pair hNondegPair
  have hX : Uniform2 X₀ := nondegenerate_snd_of_pair hNondegPair
  have hA' : Uniform2 fun o => liftAdd (A₀ o) (X₀ o) := (DigitReduction2.carry_digit_decomposition 1 hNondegPair).1
  have hONonneg : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := hAdmissible23 A₀ hA
    exact dist_nonneg.trans hz
  set m₀ := mixRows w.A.toEquivariantModel (fun α o => X₀ o α) (fun _ => θ) with hm₀
  have hExistsRat : ∃ a : ℚ, a ≠ 0 ∧ a ≠ 1 := ⟨2, by norm_num, by norm_num⟩
  have hI : mutuallyIndep fun α (o : SampleDomain) => X₀ o α := ((nondegenerate_family_iff (E := fun α o => X₀ o α)).1 hX).2
  have hEachNondeg : ∀ α, Uniform2 fun o => X₀ o α := ((nondegenerate_family_iff (E := fun α o => X₀ o α)).1 hX).1
  have hL : ∀ α, Loc fun o => X₀ o α := fun α => (hEachNondeg α).1
  have hNormLeT2 : norm2 m₀ ≤ sc.T ^ 2 := by
    have h1 : norm2 m₀ ^ 2 = ∑ α, (θ : ℝ) * θ * H (fun o => X₀ o α) := by
      rw [← inner_self]; exact gram_weighted_combinations_eq w.A.toEquivariantModel hExistsRat hI hL _ _
    have h2 : ∀ α, (θ : ℝ) * θ * H (fun o => X₀ o α) ≤ sc.T * sc.T * sc.T := by
      intro α
      rw [Uniform2.H (hEachNondeg α), ZMod.card]
      have hLogNonneg53 : 0 ≤ Real.log (q α) := Real.log_natCast_nonneg _
      have hThetaLeT : (θ : ℝ) ≤ sc.T := hθ.trans hRpowLeT
      have := mul_le_mul (mul_le_mul hThetaLeT hThetaLeT θ.coe_nonneg hTPos4.le) ((hlq α).trans hRpowLeT) hLogNonneg53 (by positivity)
      exact this
    have h3 : norm2 m₀ ^ 2 ≤ (sc.T ^ 2) ^ 2 := by
      rw [h1]
      calc ∑ α, (θ : ℝ) * θ * H (fun o => X₀ o α) ≤ ∑ _α : σ, sc.T * sc.T * sc.T := Finset.sum_le_sum fun α _ => h2 α
        _ = (Fintype.card σ : ℝ) * (sc.T * sc.T * sc.T) := by simp
        _ ≤ sc.T * (sc.T * sc.T * sc.T) := mul_le_mul_of_nonneg_right (hCardSigmaBound.trans hRpowLeT) (by positivity)
        _ = (sc.T ^ 2) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (normOf_nonneg _) (by positivity) two_ne_zero).1 h3
  obtain ⟨point, hxP, hxF⟩ := mixRows_adaptedImage (A := w.A) (fun _ : σ => θ) hX
  have hTSqLower2 : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hm : w.PathApproximation m₀ (sc.T ^ 8) (sc.T ^ 8) (1 / sc.T ^ 2) := by
    have h := partition_path_approximation_bound w hxP (N := sc.T ^ 2) (e := 1 / sc.T ^ 3) hTSqLower2 (by positivity)
      (by rw [div_le_one (by positivity)]; nlinarith) (by rw [hxF]; exact hNormLeT2)
    rw [hxF] at h
    refine Setup2.PathApproximation.mono w h ?_ ?_ ?_
    · rw [div_div_eq_mul_div, div_one]
      have : (10 : ℝ) ≤ sc.T := by linarith
      calc 10 * (sc.T ^ 2) ^ 2 * sc.T ^ 3 = 10 * sc.T ^ 7 := by ring
        _ ≤ sc.T * sc.T ^ 7 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = sc.T ^ 8 := by ring
    · have hT6Ge : (4000 : ℝ) ≤ sc.T ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num) hHundredLeT2 6]
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  set S₁ : ℝ := sc.T ^ 8 + sc.G + 1 with hS₁
  set S₂ : ℝ := sc.T ^ 8 + sc.G with hS₂
  set S₃ : ℝ := sc.G + 2 * S₂ + 1 with hApplied7
  have hT2LeT8 : sc.T ^ 2 ≤ sc.T ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hδ1 : 1 / sc.T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hTSqLower2
  have hStep1 := Setup2.forMost_reduce_boxAdd_error_le w hm (hyR X₀ hX) (δ := 1 / sc.T ^ 2) (S := S₁)
    (K := 1 / (8 * S₁ * sc.T ^ 4)) (by positivity) (by rw [hS₁]; linarith) (by rw [hS₁]; nlinarith)
    (by positivity) sc.ω
  have hBound2 : w.PathApproximation (m₀ ⊞₂ y.Y X₀) (2 * S₂) (10 ^ 5 * S₂ ^ 2) (o + 2 / sc.T ^ 2) := by
    have hHundredLe : (100 : ℝ) ≤ S₂ := by rw [hS₂]; nlinarith
    have hS2Pow : S₂ ^ 10 ≤ sc.ω.Λ := by
      refine le_trans ?_ hΛ
      exact (scale_powers_le_G_T_bound hHundredLeT2 hTLeG (by rw [hS₂]; positivity) (by rw [hS₂]; nlinarith)).1
    have h := ZetaTheory.WeightedStepFiberCompatibility.Approximation15.pathApprox_add (w := w) sc.ω hHundredLe (by rw [hS₂]; linarith)
      (by rw [hS₂]; nlinarith) (by rw [hS₂]; linarith) (by rw [hS₂]; nlinarith) hS2Pow hm (hyR X₀ hX)
    refine Setup2.PathApproximation.mono w h ?_ ?_ ?_
    · have : 1 / S₂ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      rw [hS₂] at this ⊢; linarith
    · have hl : Real.log S₂ ≤ S₂ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hLogNonneg53 : 0 ≤ Real.log S₂ := Real.log_nonneg (by linarith)
      have k : 10 ^ 4 * (sc.T ^ 8 + sc.G + 1) * Real.log S₂ ≤ 10 ^ 4 * (2 * S₂) * S₂ := by
        have : sc.T ^ 8 + sc.G + 1 ≤ 2 * S₂ := by rw [hS₂]; linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left this (by norm_num)) hl hLogNonneg53 (by positivity)
      rw [hS₂] at k ⊢; nlinarith
    · have : 1 / S₂ ≤ 1 / sc.T ^ 2 := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; rw [hS₂]; linarith
      have e2 : 2 / sc.T ^ 2 = 1 / sc.T ^ 2 + 1 / sc.T ^ 2 := by ring
      linarith
  have M2 := Setup2.forMost_reduce_boxAdd_error_le w (hAdmissible23 A₀ hA) hBound2 (δ := 1 / sc.T ^ 2) (S := S₃)
    (K := 1 / (8 * S₃ * sc.T ^ 4)) (by positivity) (by rw [hApplied7]; nlinarith) (by rw [hApplied7]; linarith)
    (by positivity) sc.ω
  have hStep3 := Setup2.forMost_reduce_boxAdd_error_le w (hAdmissible23 _ hA') hBound2 (δ := 1 / sc.T ^ 2) (S := S₃)
    (K := 1 / (8 * S₃ * sc.T ^ 4)) (by positivity) (by rw [hApplied7]; nlinarith) (by rw [hApplied7]; linarith)
    (by positivity) sc.ω
  have hS1Pos : 0 < S₁ := by rw [hS₁]; positivity
  have hSThreePos : 0 < S₃ := by rw [hApplied7, hS₂]; positivity
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hStep1 M2) hStep3)
    (sum_three_tail_fractions_le hHundredLeT2 hTLeG hΛ) ?_
  rintro P - ⟨⟨h1, h2⟩, h3⟩ A X hU
  rw [sqrt_eight_mul_inv_eq_inv_sq hS1Pos hTPos4] at h1
  rw [sqrt_eight_mul_inv_eq_inv_sq hSThreePos hTPos4] at h2 h3
  have hb : ∀ a : w.A.M.F,
      dist (w.A.restrictValue P (a ⊞₂ (m₀ ⊞₂ y.Y X₀))) (w.A.restrictValue P a ⊞₂ w.A.restrictValue P (m₀ ⊞₂ y.Y X₀)) ≤
        2 * (o + (o + 2 / sc.T ^ 2) + 4 * (1 / sc.T ^ 2)) + 1 / sc.T ^ 2 →
      dist (w.A.restrictValue P (a ⊞₂ (m₀ ⊞₂ y.Y X₀))) (w.A.restrictValue P a ⊞₂ (w.A.restrictValue P m₀ ⊞₂ w.A.restrictValue P (y.Y X₀))) ≤
        60 * o + 61 / sc.T :=
    fun a ha => (dist_box_add_assoc_trans ha h1).trans (combined_witt_error_le hONonneg hHundredLeT2)
  obtain ⟨g, hgA, hgSpec⟩ := Uniform2.conj_pair (E₀ := A₀) (initialPartner := X₀) hNondegPair hU
  subst hgA hgSpec
  have hNondegRename : Uniform2 (rename2 g X₀) := nondegenerate_snd_of_pair hU
  have hRenameIndep : mutuallyIndep fun α (o : SampleDomain) => rename2 g X₀ o α := ((nondegenerate_family_iff (E := fun α o => rename2 g X₀ o α)).1 hNondegRename).2
  have hRenameLoc : ∀ α, Loc fun o => rename2 g X₀ o α :=
    fun α => (((nondegenerate_family_iff (E := fun α o => rename2 g X₀ o α)).1 hNondegRename).1 α).1
  have hStackEq : (StructuralData.addFamily (StructuralData.stack fun _ : σ => StructuralData.scaledPartitionFamily θ) y).Y (rename2 g X₀) = g • (m₀ ⊞₂ y.Y X₀) :=
    ((StructuralData.addFamily (StructuralData.stack fun _ : σ => StructuralData.scaledPartitionFamily θ) y).eqv g X₀ hX).symm
  have em : mixRows (w.A.res P) (fun α o => rename2 g X₀ o α) (fun _ => θ) = g • w.A.restrictValue P m₀ := by
    rw [← reduce_smul_action, ← reduceFiltration_mixRows_prime w P hRenameIndep hRenameLoc]
    congr 1
    exact ((StructuralData.stack (w := w) (Γ := fun α => ZMod (q α)) fun _ => StructuralData.scaledPartitionFamily θ).eqv g X₀ hX).symm
  have hYEquiv : y.Y (rename2 g X₀) = g • y.Y X₀ := (y.eqv g X₀ hX).symm
  have eA : ξ.Y (rename2 g A₀) = g • ξ.Y A₀ := (ξ.eqv g A₀ hA).symm
  have hXiEquiv : ξ.Y (fun o => liftAdd (rename2 g A₀ o) (rename2 g X₀ o)) = g • ξ.Y (fun o => liftAdd (A₀ o) (X₀ o)) :=
    (ξ.eqv g _ hA').symm
  rw [hStackEq, em, hYEquiv, eA, hXiEquiv]
  simp only [reduce_smul_action, smul_box_add, _root_.dist_smul]
  exact ⟨hb _ h2, hb _ h3⟩

end ZetaTheory.PartitionPath
