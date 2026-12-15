/- Reading edition
Combines a torsion realization with explicit coordinates and a cubic product identity to
obtain the theta product and recover the underlying Galois realization.
-/

module
public import P.Consequences.T.ThetaTorsionGaloisRealizationInputs

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

private lemma scaled_periods_linear_independent (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) :
    LinearIndependent ℝ ![2 * π / μ * (τ : ℂ), 2 * π / μ] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hLamBound : (2 * π / μ : ℂ) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hμ
  have h1 : (2 * π / μ : ℂ) * ((s : ℂ) * τ + t) = 0 := by
    rw [← hst]; simp only [Complex.real_smul]; ring
  have h2 : (s : ℂ) * τ + t = 0 := (mul_eq_zero.mp h1).resolve_left hLamBound
  have hMapAux4 := congrArg Complex.im h2
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.zero_im] at hMapAux4
  have hs : s = 0 := by
    rcases mul_eq_zero.mp hMapAux4 with h | h
    · exact h
    · exact absurd h τ.im_pos.ne'
  refine ⟨hs, ?_⟩
  have hTailBound := congrArg Complex.re h2
  simpa [hs] using hTailBound

private noncomputable def scaledPeriodPair5 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) : PeriodPair :=
  ⟨2 * π / μ * τ, 2 * π / μ, scaled_periods_linear_independent τ μ hμ⟩

private lemma map_two_cubic2 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (W : WeierstrassCurve R) (x : R) : φ (importedTwoCubic W x) = importedTwoCubic (W.map φ) (φ x) := by
  simp [importedTwoCubic, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    map_ofNat]

private lemma nsmul_ne_zero_of_mem_Ico_prime2 {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) (ha : a ≠ 0) (k : ℕ)
    (hk : k ∈ Finset.Ico 1 p) : k • a ≠ 0 := by
  intro h
  apply ha
  have hkReal : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rintro ⟨c, rfl⟩
    simp only [Finset.mem_Ico] at hk
    rcases c with _ | c
    · omega
    · nlinarith
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_left hkReal

theorem theta_product_of_realization_and_cubic : thetaProductOfRealizationAndCubic := by
  intro hA hR F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hS hW hM
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, hx⟩ := hA F W p n s k κ ρ ι τ μ hΔ hp hT hS hW hM
  refine ⟨e, f, ζ, he, hf, hζ, hσ, fun a ha => ?_⟩
  set L := scaledPeriodPair5 τ μ hM.1 with hL
  set ComplexDegreeBound := (W.baseChange (AlgebraicClosure F)).map ι with hCharAux3
  have hMainBound2 : IsScaledEisensteinPair ComplexDegreeBound.c₄ ComplexDegreeBound.c₆ τ μ := by
    simpa [hCharAux3, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆] using hM
  have hp3 : 3 ≤ p := by omega
  have key := hR ComplexDegreeBound p τ μ L a (fun k => ι ((k • e a).xRep 0)) hp3 hMainBound2 rfl rfl ha (by
    intro k hk
    have hka := nsmul_ne_zero_of_mem_Ico_prime2 a ha k hk
    have h := hx L rfl rfl (k • a) hka
    rw [map_nsmul] at h
    simpa [hCharAux3, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂] using h)
  rw [← key]
  simp only [normalizedTorsionProduct, map_div₀, map_pow, map_prod, map_two_cubic2, hCharAux3, WeierstrassCurve.map_Δ]

theorem forget_theta_torsion_coordinates : forgetThetaTorsionCoordinates := by
  intro hA F _ _ W p n s k _ κ ρ ι τ μ hΔ hp hT hS hW hM
  obtain ⟨e, f, ζ, he, hf, hζ, hσ, -⟩ := hA F W p n s k κ ρ ι τ μ hΔ hp hT hS hW hM
  exact ⟨e, f, ζ, he, hf, hζ, hσ⟩

theorem theta_product_of_combined_inputs : thetaProductOfCombinedInputs := by
  intro hA hPointwise3 hML hRA hC hT hTLower hKeyLe hTB hD
  exact hRA (hA hC hT hTLower hKeyLe hTB) (hPointwise3 hD hML)

end ArithmeticResults
