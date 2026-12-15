/- Reading edition
Combines torsion congruence, a large Galois image and integral lattice endomorphisms with
analytic hypotheses to descend a nonzero complex lattice multiplier to the number field.
-/

module
public import P.Consequences.I.IsogenyMultipliersAndTorsionMatricesPart3
public import P.Consequences.C.CyclicLatticeMultiplierGroupPart3
public import P.Consequences.C.CentralizerOfConjugateSquaresPart3
public import P.Consequences.C.CompatibleComplexTorsionBasesPart3
public import P.Consequences.C.ComplexRealizationOfSpecialLinearActionPart3
public import P.Consequences.F.FixedAlgebraicElementsOfNumberFieldsPart3
public import P.Consequences.A.AlgebraicityOfPeriodMultipliersPart3
public import P.Consequences.L.LatticeScalarWeierstrassHomomorphismPart3

@[expose] public section

namespace ArithmeticResults

open scoped MatrixGroups

section Helpers

variable {W W' : WeierstrassCurve ℂ} {p : ℕ} [Fact p.Prime]
  {e : (Fin 2 → ZMod p) →+ W.toAffine.Point} {e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point}

private lemma torsion_matrix_eq_of_action (hFullBasis : IsFullTorsionBasis W' p e')
    (f : W.toAffine.Point →+ W'.toAffine.Point) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ v, f (e v) = e' (M.mulVec v)) : torsionHomMatrix e e' f = M := by
  ext i j
  have := congrFun (hFullBasis.1 ((torsion_matrix_apply2 (e₁ := e) hFullBasis f (Pi.single j 1)).trans (h _))) i
  simpa [Matrix.mulVec_single] using this

private lemma torsion_matrix_neg (hFullBasis : IsFullTorsionBasis W' p e')
    (f : W.toAffine.Point →+ W'.toAffine.Point) :
    torsionHomMatrix e e' (-f) = -torsionHomMatrix e e' f := by
  refine torsion_matrix_eq_of_action hFullBasis _ _ fun v ↦ ?_
  rw [Matrix.neg_mulVec, map_neg, torsion_matrix_apply2 hFullBasis, AddMonoidHom.neg_apply]

end Helpers

theorem descend_multiplier_of_torsion_congr (hU : CompatiblePeriodPairExists) (hF : WeierstrassPFiberDescription) {F : Type}
    [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (hΔ₁ : W₁.Δ ≠ 0) (hDeltaTwoNeZero : W₂.Δ ≠ 0)
    {p : ℕ} (hp : p.Prime) (hFiveLe2 : 5 ≤ p) (hcong : HasCompatibleTorsionBases W₁ W₂ p) (σ : F →+* ℂ)
    {L₁ L₂ : PeriodPair} (hL₁ : IsCompatiblePeriodPair (W₁.map σ) L₁) (hL₂ : IsCompatiblePeriodPair (W₂.map σ) L₂)
    {α : ℂ} (hα : α ∈ multiplierSubgroup L₁ L₂) (hα0 : α ≠ 0) (hIsogenyProperty : HasOnlyIntegerLatticeEndomorphisms W₁ σ)
    (hGoodReduction7 : GaloisImageContainsSL W₁ p) : HasBaseFieldLatticeMap W₁ W₂ := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨β₀, hβ₀, hBetaSpec, hgen⟩ := exists_multiplier_generator_of_no_cm (hIsogenyProperty L₁ hL₁) hα hα0
  have hfix : ∀ (W : WeierstrassCurve F) (τ : ℂ ≃+* ℂ), (τ : ℂ →+* ℂ).comp σ = σ →
      (W.map σ).map (τ : ℂ →+* ℂ) = W.map σ := fun W τ hτ ↦ by
    rw [WeierstrassCurve.map_map, hτ]
  have hFixCases : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ β₀ = β₀ ∨ τ β₀ = -β₀ := by
    intro τ hτ
    have hτ' : ((τ.symm : ℂ ≃+* ℂ) : ℂ →+* ℂ).comp σ = σ := by
      ext x
      have := RingHom.congr_fun hτ x
      simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this ⊢
      rw [RingEquiv.symm_apply_eq]
      exact this.symm
    obtain ⟨m, hm⟩ := hgen (τ β₀)
      (map_lattice_multiplier_of_curves_fixed τ hF (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ hβ₀)
    obtain ⟨m', hm'⟩ := hgen (τ.symm β₀)
      (map_lattice_multiplier_of_curves_fixed τ.symm hF (hfix W₁ τ.symm hτ') (hfix W₂ τ.symm hτ') hL₁ hL₂ hβ₀)
    have e := congrArg τ.symm hm
    rw [RingEquiv.symm_apply_apply, map_mul, map_intCast, hm'] at e
    have h1 : ((m * m' : ℤ) : ℂ) = 1 :=
      mul_right_cancel₀ hBetaSpec (by push_cast; linear_combination (-1 : ℂ) * e)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : m * m' = 1) with rfl | rfl
    · left
      simpa using hm
    · right
      simpa using hm
  obtain ⟨e₁, e₂, he₁, he₂, hcon⟩ := exists_compatible_complex_torsion_bases hU hF W₁ W₂ hΔ₁ hDeltaTwoNeZero σ hp hcong
  obtain ⟨Ψ, hΨ⟩ := exists_weierstrass_point_hom_of_mul hF hL₁ hL₂ hβ₀
  have hu0 : torsionHomMatrix e₁ e₂ Ψ ≠ 0 := by
    intro h0
    obtain ⟨n, hn⟩ := hgen _ ((kernel_contains_torsion_iff_div_mem_multipliers hF hL₁ hL₂ he₁ hΨ).1
      ((torsion_matrix_eq_zero_iff he₂ Ψ).1 h0))
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
    have e : β₀ = (n * p) * β₀ := by
      rw [show (n : ℂ) * p * β₀ = n * β₀ * p by ring, ← hn, div_mul_cancel₀ _ hp0]
    have h1 : (((p : ℤ) * n : ℤ) : ℂ) = 1 :=
      mul_right_cancel₀ hBetaSpec (by push_cast; linear_combination (-1 : ℂ) * e)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : (p : ℤ) * n = 1) with h | h
      <;> omega
  have hrel : ∀ (τ : ℂ ≃+* ℂ) (hτ : (τ : ℂ →+* ℂ).comp σ = σ),
      (τ β₀ = β₀ → torsionHomMatrix e₁ e₂ Ψ * torsionHomMatrix e₁ e₁ (mapAffinePointTo (τ : ℂ →+* ℂ)
        (hfix W₁ τ hτ)) = torsionHomMatrix e₁ e₁ (mapAffinePointTo (τ : ℂ →+* ℂ) (hfix W₁ τ hτ)) *
          torsionHomMatrix e₁ e₂ Ψ) ∧
      (τ β₀ = -β₀ → -torsionHomMatrix e₁ e₂ Ψ * torsionHomMatrix e₁ e₁ (mapAffinePointTo (τ : ℂ →+* ℂ)
        (hfix W₁ τ hτ)) = torsionHomMatrix e₁ e₁ (mapAffinePointTo (τ : ℂ →+* ℂ) (hfix W₁ τ hτ)) *
          torsionHomMatrix e₁ e₂ Ψ) := by
    intro τ hτ
    have hCon := hcon τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hτ
    constructor
    · intro h
      have hPsiPoint : ∀ z, Ψ (weierstrassPoint (W₁.map σ) L₁ z) = weierstrassPoint (W₂.map σ) L₂ (τ β₀ * z) :=
        fun z ↦ by rw [h]; exact hΨ z
      exact torsion_matrix_conj_commutes hF τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ he₁ he₂ hCon hβ₀ hΨ hPsiPoint
    · intro h
      have hPsiPoint : ∀ z, (-Ψ) (weierstrassPoint (W₁.map σ) L₁ z) =
          weierstrassPoint (W₂.map σ) L₂ (τ β₀ * z) := fun z ↦ by
        rw [h, AddMonoidHom.neg_apply, hΨ, neg_mul]
        exact (map_neg (weierstrassUniformizationHom hF hL₂) (β₀ * z)).symm
      have := torsion_matrix_conj_commutes hF τ (hfix W₁ τ hτ) (hfix W₂ τ hτ) hL₁ hL₂ he₁ he₂ hCon hβ₀ hΨ hPsiPoint
      rwa [torsion_matrix_neg he₂] at this
  obtain ⟨e, he, heSpec4⟩ := exists_complex_torsion_basis_with_sl hU hF W₁ hΔ₁ σ hp hGoodReduction7
  have hQP :
      torsionHomMatrix e₁ e (AddMonoidHom.id _) * torsionHomMatrix e e₁ (AddMonoidHom.id _) = 1 := by
    rw [← torsion_matrix_comp he₁ he]
    exact torsion_matrix_eq_of_action he _ 1 fun v ↦ by simp
  have hcomm : ∀ g : SL(2, ZMod p), Commute (torsionHomMatrix e₁ e₂ Ψ)
      ((torsionHomMatrix e e₁ (AddMonoidHom.id _) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
        torsionHomMatrix e₁ e (AddMonoidHom.id _)) ^ 2) := by
    intro g
    obtain ⟨τ, hTauSpec, hTauComp, hact⟩ := heSpec4 g
    have hR : torsionHomMatrix e₁ e₁ (mapAffinePointTo (τ : ℂ →+* ℂ) (hfix W₁ τ hTauComp)) =
        torsionHomMatrix e e₁ (AddMonoidHom.id _) * (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *
          torsionHomMatrix e₁ e (AddMonoidHom.id _) := by
      have h1 : mapAffinePointTo (τ : ℂ →+* ℂ) (hfix W₁ τ hTauComp) = (AddMonoidHom.id _).comp
          ((mapAffinePointTo (τ : ℂ →+* ℂ) hTauSpec).comp (AddMonoidHom.id _)) := rfl
      rw [h1, torsion_matrix_comp he he₁, torsion_matrix_comp he he,
        torsion_matrix_eq_of_action he _ _ hact, Matrix.mul_assoc]
    rw [← hR]
    set R := torsionHomMatrix e₁ e₁ (mapAffinePointTo (τ : ℂ →+* ℂ) (hfix W₁ τ hTauComp))
    set u := torsionHomMatrix e₁ e₂ Ψ
    change u * R ^ 2 = R ^ 2 * u
    rcases hFixCases τ hTauComp with h | h
    · have h' := (hrel τ hTauComp).1 h
      rw [sq, ← mul_assoc, h', mul_assoc, h', mul_assoc]
    · have h' : u * R = -(R * u) := by rw [← (hrel τ hTauComp).2 h, neg_mul, neg_neg]
      calc u * R ^ 2 = u * R * R := by rw [sq, mul_assoc]
        _ = -(R * u) * R := by rw [h']
        _ = -(R * (u * R)) := by rw [neg_mul, mul_assoc]
        _ = -(R * -(R * u)) := by rw [h']
        _ = R ^ 2 * u := by rw [mul_neg, neg_neg, sq, mul_assoc]
  obtain ⟨c, hc⟩ := scalar_of_commute_conj_squares hp2 hQP hcomm
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hu0 (by rw [hc, zero_smul])
  have hTwoNeZero : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    have := Nat.le_of_dvd two_pos hd
    omega
  have hFixBeta : ∀ τ : ℂ ≃+* ℂ, (τ : ℂ →+* ℂ).comp σ = σ → τ β₀ = β₀ := by
    intro τ hτ
    rcases hFixCases τ hτ with h | h
    · exact h
    exfalso
    have h2 := (hrel τ hτ).2 h
    set R := torsionHomMatrix e₁ e₁ (mapAffinePointTo (τ : ℂ →+* ℂ) (hfix W₁ τ hτ))
    rw [hc, neg_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one] at h2
    have hTwoCR : (2 * c) • R = 0 := by
      rw [mul_smul, two_smul]
      nth_rw 1 [← h2]
      exact neg_add_cancel _
    have hRZero : R = 0 := (smul_eq_zero.1 hTwoCR).resolve_left (mul_ne_zero hTwoNeZero hc0)
    have hSingleImage := (torsion_matrix_eq_zero_iff he₁ _).1 hRZero (Pi.single 0 1)
    have hSingleEqZero : e₁ (Pi.single 0 1) = e₁ 0 := by
      rw [map_zero]
      exact map_affine_point_to_injective (τ : ℂ →+* ℂ) (hfix W₁ τ hτ) (by rw [hSingleImage, map_zero])
    have := congrFun (he₁.1 hSingleEqZero) 0
    simp at this
  have halg := period_multiplier_is_algebraic hU hF F W₁ W₂ σ β₀ hΔ₁ hDeltaTwoNeZero ⟨L₁, L₂, hL₁, hL₂, hβ₀⟩
  obtain ⟨a, ha⟩ := RingHom.mem_range.1 (mem_range_of_fixed_by_aut σ halg hFixBeta)
  refine ⟨σ, L₁, L₂, a, hL₁, hL₂, ?_, ?_⟩
  · rintro rfl
    exact hBetaSpec (by rw [← ha, map_zero])
  · rw [ha]
    exact hβ₀

end ArithmeticResults
