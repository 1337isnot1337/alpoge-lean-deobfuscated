/- Reading edition
For primes p ≥ 37, uses Fricke function hypotheses and matrix rigidity to express a
torsion inertia matrix as the reduction of a conjugate of an elliptic point stabilizer
element.
-/

module
public import P.Consequences.E.EllipticReferencePointsAndFrickeCongruencesPart2
public import P.Consequences.Q.QExpansionPolynomialInJStatementsPart2
public import P.Consequences.A.AlgebraicFrickeValuesFromTorsionPart2
public import P.Consequences.R.RamificationSumOverPrimesAbovePart2
public import P.Consequences.E.EllipticReferencePointStabilizersPart2
public import P.Consequences.E.EllipticFrickeOrbitSeparationPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

private lemma map_intCast_mul {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

private lemma map_zmod_SL2_mul_inv {p : ℕ} (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
  rw [← map_intCast_mul, mul_inv_cancel]
  simp

private lemma map_zmod_SL2_inv_mul {p : ℕ} (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
  rw [← map_intCast_mul, inv_mul_cancel]
  simp

private lemma valuation_le_one_of_isIntegral2 {K : Subfield ℂ} (v' : Valuation K ℝ≥0) {A : Subring ℂ}
    (hA : ∀ z ∈ A, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1) {y : ℂ} (hy : y ∈ K) (hint : IsIntegral A y) :
    v' ⟨y, hy⟩ ≤ 1 := by
  let f : A →+* v'.integer :=
    { toFun := fun z => ⟨⟨z, (hA z z.2).1⟩, (hA z z.2).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  obtain ⟨Q, hQ2, hQ⟩ := hint
  have hint' : IsIntegral v'.integer (⟨y, hy⟩ : K) := by
    refine ⟨Q.map f, hQ2.map f, Subtype.val_injective ?_⟩
    change K.subtype (Polynomial.eval₂ (algebraMap v'.integer K) ⟨y, hy⟩ (Q.map f)) = K.subtype 0
    rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, map_zero]
    exact hQ
  exact (Valuation.integer.integers v').mem_of_integral hint'

end Helpers

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma map_base_change_point2 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L) (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

lemma map_fricke_value_of_torsion_action {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : RepresentsTorsionAction e σ M) (k : Fin 3)
    (a : Fin 2 → ZMod p) : σ (algebraicFrickeValue2 e k a) = algebraicFrickeValue2 e k (M *ᵥ a) := by
  have hx : σ ((e a).xRep 0) = (e (M *ᵥ a)).xRep 0 := by
    rw [← hM a, map_base_change_point2]
  fin_cases k <;>
    simp [algebraicFrickeValue2, map_div₀, map_mul, map_add, map_pow, AlgEquiv.commutes, hx, map_ofNat]

end Torsion

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem inertia_action_eq_conjugate_stabilizer
    (hW8 : frickeInvariance) (hWBound : frickeIntegralExpansion) (hGAuxiliary2 : frickeGaloisAction) (hWAux4 : frickeRelations)
    (hScale : wpDifferenceUnits) (hHoms : matrixAgreementRigidity) (hIndexJ : latticeJEqJ) (hQLower : QExpansionPolynomialInJ)
    (hQProp : SymmetricFunctionsPolynomialInJ)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : CompatibleTorsionBasis F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : LiesAbovePrime2 w v) (hvSix : projectiveVanishingOrder v (6 * p : F) = 0)
    (hj : v.valuation F (jInv2 W) ≤ 1) {c : ℕ} (hc : c = 0 ∨ c = 1728) {g : SL(2, ℤ)}
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) (hLimit4 : ValuationExtendsPrimeOrder ι w K hK v')
    (hSpecialJSpec : ContainsEllipticModularValues K p c)
    (hg : FrickeValuesCongruentAtTranslate ι w p (ellipticFrickeIndex c) P.τ (ellipticReferencePoint c) g K v') {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : IsInertiaAt2 w σ) (hM : RepresentsTorsionAction P.e σ M) :
    ∃ U : SL(2, ℤ), U • ellipticReferencePoint c = ellipticReferencePoint c ∧
      M = (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set k := ellipticFrickeIndex c with hk
  set τ₀ := ellipticReferencePoint c with hTauHalf
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := g.1.map ((↑) : ℤ → ZMod p) with hG
  set ParameterInputIndex : Matrix (Fin 2) (Fin 2) (ZMod p) := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with hIntegrable
  have hMulInv6 : G * ParameterInputIndex = 1 := map_zmod_SL2_mul_inv g
  have hInvMul5 : ParameterInputIndex * G = 1 := map_zmod_SL2_inv_mul g
  have hInvMulVecNeZero : ∀ b, b ≠ 0 → ParameterInputIndex *ᵥ b ≠ 0 := by
    intro b hb h
    apply hb
    have := congrArg (G *ᵥ ·) h
    simp only [mulVec_mulVec, hMulInv6, one_mulVec, mulVec_zero] at this
    exact this
  have hDistEq : ∀ b, frickeFunction k p b (g • τ₀) = frickeFunction k p (ParameterInputIndex *ᵥ b) τ₀ := by
    intro b
    have h := hW8 k p g (ParameterInputIndex *ᵥ b) τ₀
    rwa [mulVec_mulVec, hMulInv6, one_mulVec] at h
  have hSigma13 := map_fricke_value_of_torsion_action hM k
  have hMEstimate : ∀ a, a ≠ 0 → M *ᵥ a ≠ 0 := by
    intro a ha h0
    apply ha
    apply P.embed_injective2
    apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[F] L))
    rw [hM a, h0, map_zero, map_zero]
  have hι : ∀ a, a ≠ 0 → ι (algebraicFrickeValue2 P.e k a) = frickeFunction k p a P.τ :=
    fun a ha => map_algebraic_fricke_value hΔ P k ha
  have hint : ∀ b, b ≠ 0 → w.valuation L (algebraicFrickeValue2 P.e k b) ≤ 1 := by
    intro b hb
    obtain ⟨h₁, h₂, hle, hlt⟩ := hg b hb
    set x := algebraicFrickeValue2 P.e k b with hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have e : (⟨ι x, hK x⟩ : K) = (⟨_, h₁⟩ - ⟨_, h₂⟩) + ⟨_, h₂⟩ := by
      rw [sub_add_cancel]
      exact Subtype.ext (hι b hb)
    have h1 : v' ⟨ι x, hK x⟩ ≤ 1 := by
      rw [e]
      exact (v'.map_add _ _).trans (max_le hlt.le hle)
    rw [hLimit4 x hx0, zpow_le_one_iff_right₀ one_lt_two, neg_nonpos] at h1
    unfold projectiveVanishingOrder at h1
    rw [neg_nonneg, ← WithZero.exp_le_exp, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx0),
      WithZero.exp_zero] at h1
    exact h1
  have hApprox2 : ∀ a, a ≠ 0 → ∀ (h₁ : frickeFunction k p (M *ᵥ a) P.τ ∈ K) (h₂ : frickeFunction k p a P.τ ∈ K),
      v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1 := by
    intro a ha h₁ h₂
    set x := algebraicFrickeValue2 P.e k (M *ᵥ a) - algebraicFrickeValue2 P.e k a with hx
    have e : (⟨_, h₁⟩ - ⟨_, h₂⟩ : K) = ⟨ι x, hK x⟩ :=
      Subtype.ext (by
        change _ - _ = ι x
        rw [hx, map_sub, hι a ha, hι _ (hMEstimate a ha)])
    rw [e]
    by_cases hx0 : x = 0
    · have : (⟨ι x, hK x⟩ : K) = 0 := Subtype.ext (by simp [hx0])
      rw [this, map_zero]
      exact zero_lt_one
    have hlt : w.valuation L x < 1 := by
      have := hσ _ (hint a ha)
      rwa [hSigma13] at this
    rw [hLimit4 x hx0, zpow_lt_one_iff_right₀ one_lt_two, neg_neg_iff_pos]
    have hNz2 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
    have hl : WithZero.log (w.valuation L x) < 0 := by
      rwa [WithZero.log_lt_iff_lt_exp hNz2, WithZero.exp_zero]
    unfold projectiveVanishingOrder
    omega
  have hcyc : ∀ z ∈ cyclotomicIntegers p, ∃ h : z ∈ K, v' ⟨z, h⟩ ≤ 1 := by
    have hle : cyclotomicIntegers p ≤ (v'.integer).map K.subtype := by
      rw [cyclotomicIntegers, Subring.closure_le, Set.singleton_subset_iff]
      have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective ι.injective
      have hPowBound8 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
        rw [← AddChar.map_nsmul_eq_pow]
        simp
      obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one hPowBound8
      refine ⟨⟨ι (ζ ^ i), hK _⟩, ?_, by simp [hi]⟩
      have h1 : (⟨ι (ζ ^ i), hK _⟩ : K) ^ p = 1 := by
        apply Subtype.ext
        simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one]
        rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, map_one]
      have h2 : v' ⟨ι (ζ ^ i), hK _⟩ ^ p = 1 := by rw [← map_pow, h1, map_one]
      have h3 : v' ⟨ι (ζ ^ i), hK _⟩ ≤ 1 := by
        by_contra h
        push Not at h
        exact (one_lt_pow₀ h hp0).ne' h2
      exact (Valuation.mem_integer_iff _ _).2 h3
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Subring.mem_map.1 (hle hz)
    exact ⟨y.2, hy⟩
  have hSixP : v' ((6 * p : ℕ) : K) = 1 := by
    have hx0 : ((6 * p : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have e : ((6 * p : ℕ) : K) = ⟨ι ((6 * p : ℕ) : L), hK _⟩ :=
      Subtype.ext (by
        show _ = ι _
        rw [map_natCast]
        norm_cast)
    have ho : projectiveVanishingOrder w ((6 * p : ℕ) : L) = 0 := by
      have : ((6 * p : ℕ) : L) = algebraMap F L (6 * p : F) := by
        rw [map_mul, map_natCast, map_ofNat]
        push_cast
        ring
      rw [this, vanishing_order_algebraMap_eq_mul_ramification hwv, hvSix, mul_zero]
    rw [e, hLimit4 _ hx0, ho, neg_zero, zpow_zero]
  have hsep : ∀ a, a ≠ 0 → ∃ U ∈ ellipticStabilizer c,
      ParameterInputIndex *ᵥ (M *ᵥ a) = (U.1.map ((↑) : ℤ → ZMod p)) *ᵥ (ParameterInputIndex *ᵥ a) := by
    intro a ha
    by_contra hNonzero
    push Not at hNonzero
    obtain ⟨hne', m, hy⟩ := elliptic_fricke_orbit_separation hQLower (hInvMulVecNeZero a ha)
      (hInvMulVecNeZero _ (hMEstimate a ha)) hNonzero
    obtain ⟨h₁, h₂, -, hValA2⟩ := hg a ha
    obtain ⟨h₁', h₂', -, hValBound6⟩ := hg (M *ᵥ a) (hMEstimate a ha)
    rw [← hDistEq, ← hDistEq] at hne' hy
    set D : K := ⟨_, h₂'⟩ - ⟨_, h₂⟩ with hD
    have hD0 : D ≠ 0 := fun h => hne' (by simpa [hD, sub_eq_zero] using congrArg Subtype.val h)
    have hDLt : v' D < 1 := by
      have e : D = (⟨_, h₂'⟩ - ⟨_, h₁'⟩) + ((⟨_, h₁'⟩ - ⟨_, h₁⟩) + (⟨_, h₁⟩ - ⟨_, h₂⟩)) := by
        rw [hD]
        ring
      rw [e]
      refine v'.map_add_lt ?_ (v'.map_add_lt (hApprox2 a ha h₁' h₁) hValA2)
      rw [Valuation.map_sub_swap]
      exact hValBound6
    set Y : K := ((6 * p : ℕ) : K) ^ m / D with hY
    have hYProperty : (Y : ℂ) = (6 * p : ℂ) ^ m /
        (frickeFunction k p (M *ᵥ a) (g • τ₀) - frickeFunction k p a (g • τ₀)) := by
      rw [hY, hD]
      push_cast
      rfl
    have hYBound11 : v' Y ≤ 1 := by
      have := valuation_le_one_of_isIntegral2 v' hcyc Y.2 (by rw [hYProperty]; exact hy)
      exact this
    have hDegreeAux2 : Y * D = ((6 * p : ℕ) : K) ^ m := div_mul_cancel₀ _ hD0
    have hVal2 := congrArg v' hDegreeAux2
    rw [map_mul, map_pow, hSixP, one_pow] at hVal2
    have hlt : v' Y * v' D < 1 :=
      calc v' Y * v' D ≤ 1 * v' D := mul_le_mul_left hYBound11 _
        _ < 1 := by rwa [one_mul]
    exact hlt.ne hVal2
  have hconj : ∀ U : SL(2, ℤ),
      (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p) = G * U.1.map (↑) * ParameterInputIndex := by
    intro U
    rw [map_intCast_mul, map_intCast_mul]
  set μ := (ellipticStabilizer c).image
    (fun U : SL(2, ℤ) => (g * U * g⁻¹).1.map ((↑) : ℤ → ZMod p)) with hμ
  have hcard : μ.card ≤ 6 := Finset.card_image_le.trans (elliptic_stabilizer_card_le_six c)
  obtain ⟨U', hUPrime2, hMU⟩ := hHoms p μ M 1 (by omega) hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨_, Finset.mem_image_of_mem _ (one_mem_elliptic_stabilizer c), by simp [ha]⟩
    · obtain ⟨U, hU, hGramZero⟩ := hsep a ha
      refine ⟨_, Finset.mem_image_of_mem _ hU, ?_⟩
      rw [one_mulVec, hconj, ← mulVec_mulVec, ← mulVec_mulVec, ← hGramZero, mulVec_mulVec, hMulInv6,
        one_mulVec])
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.1 hUPrime2
  exact ⟨U, (fixes_reference_iff_mem_stabilizer c U).2 hU, by rw [hMU, Matrix.mul_one]⟩

end ArithmeticResults
