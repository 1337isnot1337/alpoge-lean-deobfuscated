/- Reading edition
Studies Frobenius action on p-torsion via Fricke coordinates and affine compatibility of
integer matrices, handling curves with j equal to 0 or 1728 using stabilizers of the
elliptic reference points.
-/

module
public import P.Consequences.F.FrobeniusConditionAndFrickeInputsPart3
public import P.Consequences.F.FrickeValuesFromScaledPeriodLatticesPart2
public import P.Consequences.F.FrobeniusCongruencesForFrickeValuesPart2
public import P.Consequences.S.ScaledFrickeValueIntegralityPart2
public import P.Consequences.F.FrickeValueDifferenceUnitPart2
public import P.Consequences.P.PrimeDeterminantCompatibleMatrixPart2
public import P.Consequences.J.JFunctionMatchesCurveInvariantPart3
public import P.Consequences.E.EllipticReferencePointStabilizersPart3
public import P.Consequences.M.ModularJAtEllipticFixedPointsPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

open Classical in
private lemma map_base_change_point {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (W : WeierstrassCurve K) (f : L →ₐ[K] L') (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P
  exacts [(map_one f).symm, rfl]

open Classical in
private lemma map_frickeCoordinate {K L : Type} [Field K] [Field L] [Algebra K L] (k : Fin 3) (p : ℕ)
    (W : WeierstrassCurve K) (σ : L ≃ₐ[K] L) (P : (W.baseChange L).toAffine.Point) :
    σ (algebraicFrickeValue k p W P) =
      algebraicFrickeValue k p W (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) P) := by
  fin_cases k <;>
  simp only [algebraicFrickeValue, map_base_change_point, map_mul, map_div₀, map_add, map_pow, map_natCast, map_ofNat,
    AlgEquiv.commutes, AlgEquiv.coe_toAlgHom]

private lemma val_sub_lt_one_trans {M : Type} [Field M]
    (v : Valuation M (WithZero (Multiplicative ℤ))) {a b c : M}
    (hab : v (a - b) < 1) (hbc : v (b - c) < 1) : v (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact v.map_add_lt hab hbc

private lemma mulVec_ne_zero_of_det_ne_zero {p : ℕ} [Fact p.Prime]
    {B : Matrix (Fin 2) (Fin 2) (ZMod p)} (hB : B.det ≠ 0) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) :
    B.mulVec v ≠ 0 := by
  intro h
  have := congrArg (Matrix.mulVec B.adjugate) h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact hWitness ((smul_eq_zero.1 this).resolve_left hB)

private lemma affineCompatible_of_smul (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : IsMobiusTransform g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have hMapAux4 := congrArg Complex.im h0
    have hTailBound := congrArg Complex.re h0
    simp at hMapAux4 hTailBound
    have hc : g 1 0 = 0 := by
      rcases hMapAux4 with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using hTailBound
    have hDetAux4 := g.2
    rw [Matrix.det_fin_two] at hDetAux4
    simp [hc, hd] at hDetAux4
  have e := congrArg UpperHalfPlane.coe h
  rw [coe_specialLinearGroup_apply] at e
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at e
  rw [div_eq_iff hD] at e
  rw [e]
  ring

private lemma is_mobius_transform_mul {X Y : Matrix (Fin 2) (Fin 2) ℤ} {τ σ ρ : ℍ} (hX : IsMobiusTransform X τ σ)
    (hY : IsMobiusTransform Y σ ρ) : IsMobiusTransform (Y * X) τ ρ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos hY.1 hX.1, ?_⟩
  obtain ⟨-, hX⟩ := hX
  obtain ⟨-, hY⟩ := hY
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ + X 1 1) * hY + ((Y 0 0 : ℂ) - Y 1 0 * ρ) * hX

private lemma is_mobius_transform_conj_of_fixed (g : SL(2, ℤ)) {A : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ}
    (h : IsMobiusTransform A τ τ) : IsMobiusTransform (g.1 * (A * (g⁻¹).1)) (g • τ) (g • τ) :=
  is_mobius_transform_mul (is_mobius_transform_mul (affineCompatible_of_smul g⁻¹ (inv_smul_smul g τ)) h) (affineCompatible_of_smul g rfl)

private lemma affineCompatible_adjugate {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : IsMobiusTransform X τ τ) :
    IsMobiusTransform X.adjugate τ τ := by
  refine ⟨by simpa [Matrix.det_adjugate] using h.1, ?_⟩
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.cast_neg]
  linear_combination -h.2

private lemma modularJ_referencePoint {c : ℕ} (hc : c = 0 ∨ c = 1728) : modularJ (ellipticReferencePoint c) = c := by
  rcases hc with rfl | rfl
  · have h : ellipticReferencePoint 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [ellipticReferencePoint, UpperHalfPlane.ρ]
    rw [h, modular_j_rho_eq_zero]
    simp
  · have h : ellipticReferencePoint 1728 = UpperHalfPlane.I := by simp [ellipticReferencePoint]
    rw [h, modular_j_I_eq_1728]
    norm_num

private lemma j_inv_map {F F' : Type} [Field F] [Field F'] (f : F →+* F') (W : WeierstrassCurve F) :
    jInv2 (W.map f) = f (jInv2 W) := by
  simp [jInv2, map_div₀, map_pow]

private lemma stabilizer_eq_conj_reference (c : ℕ) (g U : SL(2, ℤ))
    (hU : U • (g • ellipticReferencePoint c) = g • ellipticReferencePoint c) :
    ∃ U₀ ∈ ellipticStabilizer c, U = g * U₀ * g⁻¹ := by
  refine ⟨g⁻¹ * U * g, (fixes_reference_iff_mem_stabilizer c _).1 ?_, by group⟩
  rw [mul_smul, mul_smul, hU, inv_smul_smul]

open Classical in
theorem frobenius_matrix_special_j (hT : KroneckerFrickeInputs) {K L : Type} [Field K]
    [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, IsCompatiblePeriodPair (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0)
    (l : ℕ) (hl : l.Prime) (hLogBound10 : 5 ≤ l) (hLogHeight2 : l ≠ p) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (hj : (jInv2 W = 0 ∧ l % 3 = 1) ∨ (jInv2 W = 1728 ∧ l % 4 = 1))
    (σ : L ≃ₐ[K] L) (hσ : IsFrobeniusAt2 l w σ) (conjMatrix2 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hLogSumNonneg7 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (conjMatrix2.mulVec v)) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ IsMobiusTransform A' τ τ ∧
      A'.map ((↑) : ℤ → ZMod p) = conjMatrix2 := by
  classical
  have hSeventh : 7 ≤ p := by omega
  obtain ⟨Λ, hΛ, hLambdaSpec7, -⟩ := id hτ
  have hDeltaMap : (W.map (ι.comp (algebraMap K L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have hTauIdent : modularJ τ = (ι.comp (algebraMap K L)) (jInv2 W) := by
    rw [jFunction_eq_jInvariant_of_ratio hT.latticeJ _ hDeltaMap Λ hΛ τ hLambdaSpec7, j_inv_map]
  obtain ⟨c, hc, hjc, hClosed4⟩ : ∃ c : ℕ, (c = 0 ∨ c = 1728) ∧ jInv2 W = c ∧
      ((c = 0 ∧ l % 3 = 1) ∨ (c ≠ 0 ∧ l % 4 = 1)) := by
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, Or.inl rfl, by simpa using h1, Or.inl ⟨rfl, h2⟩⟩
    · exact ⟨1728, Or.inr rfl, by rw [h1]; norm_num, Or.inr ⟨by norm_num, h2⟩⟩
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℤ), g • ellipticReferencePoint c = τ :=
    (hT.hReduction7.2 _ _).1 (by rw [modularJ_referencePoint hc, hTauIdent, hjc, map_natCast])
  obtain ⟨A₀, hA₀, hAZeroSpec3⟩ := exists_compatible_matrix_prime_det c l hl hClosed4
  set A : Matrix (Fin 2) (Fin 2) ℤ := g.1 * (A₀ * (g⁻¹).1) with hADef
  have hA : A.det = l := by
    rw [hADef, Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, hA₀, one_mul, mul_one]
  have hATau : IsMobiusTransform A τ τ := by
    rw [← hg]
    exact is_mobius_transform_conj_of_fixed g hAZeroSpec3
  set k := ellipticFrickeIndex c with hk
  set Ξ : (Fin 2 → ZMod p) → L := fun v => algebraicFrickeValue k p W (e v) with map_apply2
  have hXiSpec : ∀ v, v ≠ 0 → ι (Ξ v) = frickeScale k p * frickeFunction k p v τ := fun v hWitness =>
    map_algebraicFrickeValue ι p W e he τ hτ hΔ k v hWitness
  have hLogAux : ((l : 𝓞 L)) ∈ w.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have hcop : Nat.gcd l (6 * p) = 1 := by
    refine Nat.Coprime.mul_right ?_ ((Nat.coprime_primes hl Fact.out).2 hLogHeight2)
    refine (Nat.Prime.coprime_iff_not_dvd hl).2 fun h => ?_
    have h6 := Nat.le_of_dvd (by norm_num) h
    interval_cases l
    all_goals omega
  have hSixP : ((6 * p : ℕ) : 𝓞 L) ∉ w.asIdeal := by
    intro h6
    have h := Nat.gcd_eq_gcd_ab l (6 * p)
    rw [hcop] at h
    have h' := congrArg (Int.cast : ℤ → 𝓞 L) h
    push_cast at h' h6
    have h1 : (1 : 𝓞 L) ∈ w.asIdeal := by
      rw [h']
      exact add_mem (Ideal.mul_mem_right _ _ hLogAux) (Ideal.mul_mem_right _ _ h6)
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  have hint : ∀ v, v ≠ 0 → w.valuation L (Ξ v) ≤ 1 := fun v hWitness =>
    scaled_fricke_valuation_le_one hT ι p w hl τ A hA hATau k v hWitness _ (hXiSpec v hWitness)
  have hGalois2 : ∀ v, σ (Ξ v) = Ξ (conjMatrix2.mulVec v) := fun v => by
    simp only [map_apply2, map_frickeCoordinate, hLogSumNonneg7]
  have hNonzero : ∀ v, v ≠ 0 → conjMatrix2.mulVec v ≠ 0 := by
    intro v hWitness h
    have h1 := hLogSumNonneg7 v
    rw [h, map_zero] at h1
    have h2 : e v = 0 := WeierstrassCurve.Affine.Point.map_injective (W' := W)
      (f := (σ : L →ₐ[K] L)) (by rw [h1, map_zero])
    exact hWitness (he.1 (by rw [h2, map_zero]))
  have hFrob2 : ∀ v, v ≠ 0 → w.valuation L (Ξ (conjMatrix2.mulVec v) - Ξ v ^ l) < 1 := fun v hWitness => by
    rw [← hGalois2 v]
    exact hσ _ (hint v hWitness)
  have hsep : ∀ a b, a ≠ 0 → b ≠ 0 → w.valuation L (Ξ a - Ξ b) < 1 →
      ∃ U : SL(2, ℤ), U • τ = τ ∧ b = (U.1.map ((↑) : ℤ → ZMod p)).mulVec a := by
    intro a b ha hb hab
    by_contra hcon
    push Not at hcon
    refine hab.ne (valuation_fricke_difference_eq_one hT ι p hSeventh w hSixP c g Ξ
      (fun v hWitness => by rw [hg]; exact hXiSpec v hWitness) a b ha hb fun U hU => hcon U ?_)
    rwa [hg] at hU
  set μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) := (ellipticStabilizer c).image
    fun U₀ => ((g * U₀ * g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod p)
    with hμ
  have hMuCard : μ.card ≤ 6 := Finset.card_image_le.trans (elliptic_stabilizer_card_le_six c)
  have hMuMem9 : ∀ U : SL(2, ℤ), U • τ = τ → U.1.map ((↑) : ℤ → ZMod p) ∈ μ := by
    intro U hU
    rw [← hg] at hU
    obtain ⟨U₀, hU₀, rfl⟩ := stabilizer_eq_conj_reference c g U hU
    exact Finset.mem_image_of_mem _ hU₀
  obtain ⟨V₁, hV₁⟩ : ∃ V, V ∈ μ := ⟨_, Finset.mem_image_of_mem _ (one_mem_elliptic_stabilizer c)⟩
  have hMuLift : ∀ V ∈ μ, ∃ U : SL(2, ℤ), IsMobiusTransform U.1 τ τ ∧
      U.1.map ((↑) : ℤ → ZMod p) = V := by
    intro V hV
    obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.1 hV
    refine ⟨g * U₀ * g⁻¹, affineCompatible_of_smul _ ?_, rfl⟩
    rw [← hg, mul_smul, mul_smul, inv_smul_smul, (fixes_reference_iff_mem_stabilizer c U₀).2 hU₀]
  set B : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hB
  have hLogNonneg10 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact hLogHeight2 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have hMapEq12 : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
      Z.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix Z := fun _ => rfl
  have hDetB2 : B.det = l := by
    rw [hB, hMapEq12, ← RingHom.map_det, hA]
    simp
  have hBNe2 : ∀ v, v ≠ 0 → B.mulVec v ≠ 0 := fun v hWitness =>
    mulVec_ne_zero_of_det_ne_zero (hDetB2 ▸ hLogNonneg10) hWitness
  have hMapMul3 : ∀ X Y : Matrix (Fin 2) (Fin 2) ℤ,
      (X * Y).map ((↑) : ℤ → ZMod p) = X.map ((↑) : ℤ → ZMod p) * Y.map ((↑) : ℤ → ZMod p) :=
    fun X Y => by rw [hMapEq12, hMapEq12, hMapEq12, map_mul]
  rcases fricke_values_frobenius_congruence hT ι p l hl hLogBound10 hLogHeight2 w hLogAux τ A hA hATau k Ξ hXiSpec with h1 | h2
  ·
    have hPoint4 : ∀ a, ∃ U ∈ μ, conjMatrix2.mulVec a = U.mulVec (B.mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨V₁, hV₁, by simp [ha]⟩
      have hc : w.valuation L (Ξ (B.mulVec a) - Ξ (conjMatrix2.mulVec a)) < 1 :=
        val_sub_lt_one_trans _ (h1 a ha) (by rw [Valuation.map_sub_swap]; exact hFrob2 a ha)
      obtain ⟨U, hU, heq⟩ := hsep _ _ (hBNe2 a ha) (hNonzero a ha) hc
      exact ⟨_, hMuMem9 U hU, heq⟩
    obtain ⟨V, hV, hConj3⟩ := hT.linear p μ conjMatrix2 B hSeventh hMuCard hPoint4
    obtain ⟨U, hUSmul, rfl⟩ := hMuLift V hV
    refine ⟨U.1 * A, by rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, hA, one_mul],
      is_mobius_transform_mul hATau hUSmul, ?_⟩
    rw [hMapMul3, hConj3]
  ·
    have hPoint4 : ∀ a, ∃ U ∈ μ, (conjMatrix2 * B).mulVec a =
        U.mulVec (((l : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨V₁, hV₁, by simp [ha]⟩
      have hla : (l : ZMod p) • a ≠ 0 := smul_ne_zero hLogNonneg10 ha
      have hc : w.valuation L (Ξ ((l : ZMod p) • a) - Ξ (conjMatrix2.mulVec (B.mulVec a))) < 1 := by
        rw [Valuation.map_sub_swap]
        exact val_sub_lt_one_trans _ (hFrob2 _ (hBNe2 a ha)) (h2 a ha)
      obtain ⟨U, hU, heq⟩ := hsep _ _ hla (hNonzero _ (hBNe2 a ha)) hc
      refine ⟨_, hMuMem9 U hU, ?_⟩
      rw [← Matrix.mulVec_mulVec, heq, Matrix.smul_mulVec, Matrix.one_mulVec]
    obtain ⟨V, hV, hConj3⟩ := hT.linear p μ (conjMatrix2 * B) _ hSeventh hMuCard hPoint4
    have hBoxEq : conjMatrix2 = V * B.adjugate := by
      have h3 : (l : ZMod p) • conjMatrix2 = (l : ZMod p) • (V * B.adjugate) := by
        have h4 := congrArg (· * B.adjugate) hConj3
        simp only [Matrix.mul_assoc, Matrix.mul_adjugate, hDetB2, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul] at h4
        exact h4
      exact smul_right_injective _ hLogNonneg10 h3
    have hadj : A.adjugate.map ((↑) : ℤ → ZMod p) = B.adjugate := by
      rw [hB, hMapEq12, hMapEq12, RingHom.map_adjugate]
    have hDetAdjugate : A.adjugate.det = l := by
      rw [Matrix.det_adjugate, hA]
      simp
    obtain ⟨U, hUSmul, rfl⟩ := hMuLift V hV
    refine ⟨U.1 * A.adjugate, by rw [Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe, hDetAdjugate, one_mul],
      is_mobius_transform_mul (affineCompatible_adjugate hATau) hUSmul, ?_⟩
    rw [hMapMul3, hadj, hBoxEq]

end ArithmeticResults
