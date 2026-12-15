/- Reading edition
Shows homogeneous theta coordinate spaces have admissible Fourier expansions and injective
Laurent lifts, bounds frequencies by their trace, and concludes their dimension grows at
most polynomially in the degree.
-/

module
public import P.AbelianHeights.F.FourierCoefficientVanishingCriterion
public import P.AbelianHeights.T.ThetaTransformationDiscreteData
public import P.AbelianHeights.F.FiniteLiftClosureOfThetaSubalgebra
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

private theorem admissibleExpansion_of_mem {M d : ℕ} (hM : 0 < M) {G : SiegelChartAlgebra g} (hG : G ∈ boundedDegreeSpan2 g M d) :
    hasAdmissibleFourierExpansion ⊤ M G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact (adjoin_has_fourier_expansion hM (minimal_algebra_le_generated g M hF.1)).mono le_top
  | zero => simpa using constant_has_fourier_expansion (g := g) (L := ⊤) M (Subfield.zero_mem _)
  | add F G _ _ hF hG => exact hF.add hG
  | smul a F _ hF => exact hF.smul (Subfield.mem_top a)

private theorem laurentLift_eq_of_eq {M d : ℕ} (hM : 0 < M) {Γ Γ' : ThetaChartTransformation g M}
    (h : Γ.discreteData2 = Γ'.discreteData2) {G : SiegelChartAlgebra g} (hG : G ∈ boundedDegreeSpan2 g M d) : Γ.comap7 G = Γ'.comap7 G := by
  induction hG using Submodule.span_induction with
  | mem F hF => exact ThetaChartTransformation.lift_eq_on_jacobianAlgebra_of_data hM h hF.1
  | zero => rw [map_zero, map_zero]
  | add F G _ _ hF hG => rw [map_add, map_add, hF, hG]
  | smul a F _ hF => rw [map_smul, map_smul, hF]

private theorem exists_inverse_of_laurentLift {M d : ℕ} (Γ : ThetaChartTransformation g M) :
    ∃ L : boundedDegreeSpan2 g M d →ₗ[ℂ] boundedDegreeSpan2 g M d,
      ∀ G F : boundedDegreeSpan2 g M d, Γ.comap7 (G : SiegelChartAlgebra g) = F → L F = G := by
  set P : boundedDegreeSpan2 g M d →ₗ[ℂ] SiegelChartAlgebra g := Γ.comap7.toLinearMap ∘ₗ (boundedDegreeSpan2 g M d).subtype
  have hP : Function.Injective P := Γ.liftLaurent_injective.comp Subtype.val_injective
  let p : Submodule ℂ (boundedDegreeSpan2 g M d) := (LinearMap.range P).comap (boundedDegreeSpan2 g M d).subtype
  let f : p →ₗ[ℂ] boundedDegreeSpan2 g M d := (LinearEquiv.ofInjective P hP).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range P) ((boundedDegreeSpan2 g M d).subtype ∘ₗ p.subtype)
      fun x => Submodule.mem_comap.1 x.2
  obtain ⟨L, hL⟩ := LinearMap.exists_extend f
  refine ⟨L, fun G F hLiftEq25 => ?_⟩
  have hF : F ∈ p := ⟨G, hLiftEq25⟩
  have h := LinearMap.congr_fun hL ⟨F, hF⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at h
  rw [h, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_eq]
  refine Subtype.ext ?_
  rw [LinearMap.codRestrict_apply, LinearEquiv.ofInjective_apply]
  simp [P, hLiftEq25]

private theorem abs_le_frequencyTrace {m : SymmetricIndex g → ℤ} (hm : isAdmissibleFrequency m)
    (p : SymmetricIndex g) : |m p| ≤ frequencyTrace m := by
  have hdiag : ∀ j, 0 ≤ m (diagonalSymmetricIndex j) := fun j => by
    have h := hm (diagonalSymmetricIndex j)
    change 2 * |m (diagonalSymmetricIndex j)| ≤ m (diagonalSymmetricIndex j) + m (diagonalSymmetricIndex j) at h
    linarith [abs_nonneg (m (diagonalSymmetricIndex j)), le_abs_self (m (diagonalSymmetricIndex j))]
  have hle : ∀ j, m (diagonalSymmetricIndex j) ≤ frequencyTrace m := fun j =>
    Finset.single_le_sum (f := fun k => m (diagonalSymmetricIndex k)) (fun k _ => hdiag k) (Finset.mem_univ j)
  linarith [hm p, hle p.1.1, hle p.1.2]

theorem finrank_homogeneous_le_poly {g M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) :
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (boundedDegreeSpan2 g M d) ∧
      Module.finrank ℂ (boundedDegreeSpan2 g M d) ≤ C * (d + 1) ^ Fintype.card (SymmetricIndex g) := by
  classical
  have hMPos10 : 0 < M := hL.scaled_adjoint_product_nonneg
  obtain ⟨C, hC⟩ := exists_vanishing_frequency_bound hL
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  let K := Equiv.Perm (ThetaCharacteristic g M) × (ThetaCharacteristic g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) ×
    ZMod (8 * M ^ 2)
  set N : ℕ := ⌈C⌉₊
  set n := Fintype.card (SymmetricIndex g) with hn
  refine ⟨Fintype.card K * (2 * N + 1) ^ n, fun d => ?_⟩
  set T : ℕ := N * (d + 1) with hT
  have hLinearMap : ∀ k : K, ∃ L : boundedDegreeSpan2 g M d →ₗ[ℂ] boundedDegreeSpan2 g M d, ∀ Γ : ThetaChartTransformation g M, Γ.discreteData2 = k →
      ∀ G F : boundedDegreeSpan2 g M d, Γ.comap7 (G : SiegelChartAlgebra g) = F → L F = G := by
    intro k
    by_cases hk : ∃ Γ : ThetaChartTransformation g M, Γ.discreteData2 = k
    · obtain ⟨hDeg9, hkSpec⟩ := hk
      obtain ⟨L, hL⟩ := exists_inverse_of_laurentLift (d := d) hDeg9
      refine ⟨L, fun Γ hΓ G F hLiftEq25 => hL G F ?_⟩
      rw [laurentLift_eq_of_eq hMPos10 (hkSpec.trans hΓ.symm) G.2, hLiftEq25]
    · exact ⟨0, fun Γ hΓ => absurd ⟨Γ, hΓ⟩ hk⟩
  choose L hLinearMap using hLinearMap
  let ι := K × (SymmetricIndex g → Set.Icc (-(T : ℤ)) T)
  let Φ : boundedDegreeSpan2 g M d →ₗ[ℂ] ι → ℂ := LinearMap.pi fun i =>
    fourierCoeffFunctional M d (fun p => (i.2 p : ℤ)) ∘ₗ (boundedDegreeSpan2 g M d).subtype ∘ₗ L i.1
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun F hF => Subtype.ext ?_
    refine hC d F.1 F.2 fun Γ G hG hLiftEq25 m hm => ?_
    by_cases hadm : isAdmissibleFrequency m
    · have hLeT : frequencyTrace m ≤ (T : ℤ) := by
        have h1 : (frequencyTrace m : ℝ) ≤ (T : ℝ) := by
          refine hm.trans ?_
          rw [hT, Nat.cast_mul]
          push_cast
          exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)
        exact_mod_cast h1
      have hMemIcc : ∀ p, m p ∈ Set.Icc (-(T : ℤ)) T := fun p =>
        abs_le.1 ((abs_le_frequencyTrace hadm p).trans hLeT)
      have hLApply : L Γ.discreteData2 F = ⟨G, hG⟩ := hLinearMap _ Γ rfl ⟨G, hG⟩ F hLiftEq25
      have h0 := congr_fun hF (Γ.discreteData2, fun p => ⟨m p, hMemIcc p⟩)
      simpa [Φ, hLApply] using h0
    · exact (admissibleExpansion_of_mem hMPos10 hG).fourier_coeff_eq_zero_of_inadmissible hMPos10 d hadm
  have : FiniteDimensional ℂ (boundedDegreeSpan2 g M d) := Module.Finite.of_injective Φ hΦ
  refine ⟨this, ?_⟩
  have hCardIcc : Fintype.card (Set.Icc (-(T : ℤ)) T) = 2 * T + 1 := by
    have h1 := Int.card_fintype_Icc_of_le (a := -(T : ℤ)) (b := T) (by omega)
    omega
  have hcard : Fintype.card ι = Fintype.card K * (2 * T + 1) ^ n := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, hCardIcc, hn]
  have hbound : 2 * T + 1 ≤ (2 * N + 1) * (d + 1) := by
    rw [hT]
    nlinarith
  calc Module.finrank ℂ (boundedDegreeSpan2 g M d) ≤ Module.finrank ℂ (ι → ℂ) := LinearMap.finrank_le_finrank_of_injective hΦ
    _ = Fintype.card K * (2 * T + 1) ^ n := by rw [Module.finrank_fintype_fun_eq_card, hcard]
    _ ≤ Fintype.card K * ((2 * N + 1) * (d + 1)) ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbound n)
    _ = Fintype.card K * (2 * N + 1) ^ n * (d + 1) ^ n := by rw [mul_pow, mul_assoc]

theorem eventual_finrank_poly_bound (h : UniformThetaChartReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∃ C : ℕ, ∀ d : ℕ, FiniteDimensional ℂ (boundedDegreeSpan2 g M d) ∧
      Module.finrank ℂ (boundedDegreeSpan2 g M d) ≤ C * (d + 1) ^ Fintype.card (SymmetricIndex g) := by
  obtain ⟨c, M₀, hBound⟩ := exists_eventually_admissible_level h g
  exact ⟨M₀, fun M hM hMPos10 h4 => finrank_homogeneous_le_poly (hBound M hM hMPos10 h4)⟩

end ArithmeticCore.AbelianHeights2
