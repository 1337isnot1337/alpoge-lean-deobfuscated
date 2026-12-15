/- Reading edition
Combines Fourier, Fricke and modular j hypotheses to realize inverse evaluation
coefficients of a functional annihilating principal parts and index relations as a dual
weight two matrix form for p ≥ 1000.
-/

module
public import P.Consequences.H.HolomorphicExtensionMatrixFamilyPart2
public import P.Consequences.H.HighStripSeriesAndCuspExtensionPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

open scoped Manifold Topology in
private theorem mdiff_eq_of_eq_where_ne_zero {D f g : ℍ → ℂ} (hD : MDiff D) (hD0 : ∃ τ, D τ ≠ 0)
    (hf : MDiff f) (hg : MDiff g) (hfg : ∀ τ, D τ ≠ 0 → f τ = g τ) : f = g := by
  obtain ⟨τ₀, hDNeZero⟩ := hD0
  have hDiffEventuallyZero : ∀ᶠ z in 𝓝 τ₀, (f - g) z = 0 :=
    (hD.continuous.continuousAt.eventually_ne hDNeZero).mono fun z hz =>
      sub_eq_zero.2 (hfg z hz)
  have h0 := UpperHalfPlane.eq_zero_of_frequently (hf.sub hg)
    (hDiffEventuallyZero.filter_mono nhdsWithin_le_nhds).frequently
  exact sub_eq_zero.1 h0

open scoped Manifold in
private theorem mdiff_comp_modular_smul {f : ℍ → ℂ} (hf : MDiff f) (γ : SL(2, ℤ)) :
    MDiff fun τ => f (γ • τ) := by
  have h := hf.slash 0 (γ : GL (Fin 2) ℝ)
  rw [← ModularForm.SL_slash, ModularForm.SL_slash_def] at h
  simpa using h
theorem exists_dual_matrix_form_of_annihilator (hL : MatrixFourierIdentities) (hW : frickeInvariance) (hE : frickeIntegralExpansion) (hG : frickeGaloisAction) (hS : wpDifferenceUnits) (hIndexJ : latticeJEqJ) (hR : frickeRelations) (hSurjective6 : jSurjectiveOrbits) (hO : jRamificationOrder) (hp : 1000 ≤ p) {a : ℕ → ℤ} (ha : HasShiftedQExpansion 1 1 modularJ (fun k => (a k : ℂ))) (ha0 : a 0 = 1) (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (hVanishOnSpan : ∀ P ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p, lam P = 0) :
    ∃ G, IsDualWeightTwoMatrixForm G (dualCoeff lam) := by
  obtain ⟨D, G, hD, hD0, hGEstimate, hDLe, hDT, hGAux, hG2, hNondeg, y₀, hy₀⟩ :=
    exists_dual_pairing_and_cusp_expansion hL hW hE hG hS hIndexJ hSurjective6 ha ha0 lam hVanishOnSpan
  obtain ⟨G', hG', hGG'⟩ :=
    exists_holomorphic_extension hL hW hE hG hS hIndexJ hR hSurjective6 hO hp hD hD0 hGEstimate hDLe hDT hGAux hG2 hNondeg
  have hT : ∀ X τ, G' X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G' X τ := by
    intro X
    refine congrFun (mdiff_eq_of_eq_where_ne_zero (f := fun τ => G' X (ModularGroup.T • τ))
      (g := fun τ => ZMod.stdAddChar X.det * G' X τ) hD hD0
      (mdiff_comp_modular_smul (hG' X) _) (mdifferentiable_const.mul (hG' X)) fun τ hτ => ?_)
    rw [hGG' X _ ((hDT τ).1 hτ), hGG' X τ hτ, hG2 X τ hτ]
  have hper : ∀ X (τ : ℍ), G' X ((p : ℝ) +ᵥ τ) = G' X τ := by
    intro X τ
    have hn : ∀ n : ℕ, G' X ((n : ℝ) +ᵥ τ) = ZMod.stdAddChar X.det ^ n * G' X τ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ, add_comm, add_vadd, ← UpperHalfPlane.modular_T_smul, hT, ih, pow_succ]
        ring
    rw [hn p, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one, one_mul]
  refine ⟨G', fun X => ?_, fun m X hm => ?_, fun X => ?_⟩
  · refine has_q_expansion_of_eventually_has_sum (hG' X) (hper X) (y₀ := y₀) fun τ hτ => ?_
    obtain ⟨hTauCond, hsum⟩ := hy₀ τ hτ
    rw [hGG' X τ hTauCond]
    exact hsum X
  · have hmem : Finsupp.single (m, X) (1 : ℚ) ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p :=
      Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, hm, rfl⟩))
    simp [dualCoeff, hVanishOnSpan _ hmem]
  · open scoped Manifold in
    have hrhs : MDiff fun τ : ℍ => (τ : ℂ) ^ 2 *
        (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-traceAdjugatePairing X Y) * G' Y τ) := by
      refine (UpperHalfPlane.mdifferentiable_coe.pow 2).mul (mdifferentiable_const.mul ?_)
      have := MDifferentiable.sum (t := Finset.univ)
        (fun Y _ => mdifferentiable_const.mul (hG' Y) :
          ∀ Y ∈ Finset.univ, MDiff fun τ : ℍ => ZMod.stdAddChar (-traceAdjugatePairing X Y) * G' Y τ)
      convert this using 1
      funext τ
      simp
    refine congrFun (mdiff_eq_of_eq_where_ne_zero hD hD0 (mdiff_comp_modular_smul (hG' X) _) hrhs
      fun τ hτ => ?_)
    rw [hGG' X _ ((hDLe τ).1 hτ), hGAux X τ hτ]
    congr 2
    exact Finset.sum_congr rfl fun Y _ => by rw [hGG' Y τ hτ]

end ArithmeticResults
