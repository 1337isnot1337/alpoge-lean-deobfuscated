/- Reading edition
Repeats the argument that Frobenius matrices of prime determinant reduce to non-scalar
matrices mod p, using vanishing orders at primes above l and affine compatibility of
integer matrices.
-/

module
public import P.Consequences.N.NumberFieldContainingModularValuesPart2
public import P.Consequences.I.IntegralJNearCMFixedPointsAboveLPart2
public import P.Consequences.S.SimultaneousFrickeValueCongruencesPart2
public import P.Consequences.F.FrobeniusTorsionAndFrickeCongruencesPart2
public import P.Consequences.C.CompatibleMatrixWithControlledMultiplesPart2
public import P.Consequences.C.CompatibleMultiplesVanishingBoundPart2
public import P.Consequences.F.FrobeniusMatrixPairSpecialJVariant

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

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

variable {F : Type} [Field F] [NumberField F]

private lemma val_lt_one_of_vanishing_order_one {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : projectiveVanishingOrder v x = 1) : v.valuation F x < 1 := by
  unfold projectiveVanishingOrder at h
  have h0 : v.valuation F x ≠ 0 := by
    intro h0
    rw [h0, WithZero.log_zero] at h
    simp at h
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = -1 by omega,
    ← WithZero.exp_zero, WithZero.exp_lt_exp]
  norm_num

private lemma valuation_eq_one_of_vanishing_order_eq_zero3 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : projectiveVanishingOrder v x = 0) : v.valuation F x = 1 := by
  unfold projectiveVanishingOrder at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma vanishing_order_zero_of_comap {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) {x : K} (h : projectiveVanishingOrder q x = 0) :
    projectiveVanishingOrder w (algebraMap K L x) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [projectiveVanishingOrder]
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  unfold projectiveVanishingOrder
  rw [← HeightOneSpectrum.valuation_liesOver L q w x, valuation_eq_one_of_vanishing_order_eq_zero3 hx h, one_pow,
    WithZero.log_one, neg_zero]

private lemma exists_prime_above {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ w' : HeightOneSpectrum (𝓞 M), w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal := by
  obtain ⟨⟨Q, hQp, hQl⟩⟩ := (inferInstance : Nonempty (w.asIdeal.primesOver (𝓞 M)))
  exact ⟨⟨Q, hQp, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩, hQl.over.symm⟩

private lemma exists_uniformizer_valuation_lt_one_above {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] (q : HeightOneSpectrum (𝓞 K))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ ϖ : K, projectiveVanishingOrder q ϖ = 1 ∧ w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
  obtain ⟨u, hu⟩ := q.intValuation_exists_uniformizer
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have hWitness : q.valuation K (algebraMap (𝓞 K) K u) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hu]
  refine ⟨algebraMap (𝓞 K) K u, by simp [projectiveVanishingOrder, hWitness], ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w, hWitness]
  have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

end Helpers

open Classical in
private lemma frobenius_matrix_generic_aux (hT : KroneckerFrickeInputs) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, IsCompatiblePeriodPair (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (l : ℕ) (hl : l.Prime) (hLogBound10 : 5 ≤ l) (hLogHeight2 : l ≠ p) {M : Type} [Field M] [NumberField M]
    [Algebra L M] (ιM : M →+* ℂ) (hCardLt : ιM.comp (algebraMap L M) = ι)
    (hζ : ∃ z : M, ιM z = rootOfUnity p)
    (hExpFactor : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → IsMobiusTransform A τ₀ τ₀ →
      (∃ x : M, ιM x = modularJ τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = frickeScale k p * frickeFunction k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (ϖ : K) (hϖ : projectiveVanishingOrder q ϖ = 1) (hTwoFifthsBetaLeVarpi : w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1)
    (hj : jInv2 W ≠ 0 ∧ jInv2 W ≠ 1728 ∧ projectiveVanishingOrder q (jInv2 W) = 0 ∧ projectiveVanishingOrder q (jInv2 W - 1728) = 0)
    (σ : L ≃ₐ[K] L) (hσ : IsFrobeniusAt2 l w σ) (conjMatrix2 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hLogSumNonneg7 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (conjMatrix2.mulVec v)) :
    ∃ (τ₀ : ℍ) (A' : Matrix (Fin 2) (Fin 2) ℤ) (j₀ : M), A'.det = l ∧ IsMobiusTransform A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = conjMatrix2 ∧ ιM j₀ = modularJ τ₀ ∧
      w'.valuation M ((algebraMap L M (algebraMap K L (jInv2 W)) - j₀) ^ 2) ≤
        w'.valuation M (algebraMap L M (algebraMap K L ϖ)) ∧
      ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
        ιM x = frickeScale k p * frickeFunction k p v τ₀ ∧
        w'.valuation M (algebraMap L M (algebraicFrickeValue k p W (e v)) - x) < 1 := by
  obtain ⟨τ₀, A, j₀, hA, hATau, hjZero, hClosed4⟩ := integral_j_close_to_cm_value hT ι l hl hLogBound10 ιM hCardLt
    (fun τ₀ A h₁ h₂ => (hExpFactor τ₀ A h₁ h₂).1) q hq w hw w' hw' ϖ hϖ (jInv2 W)
    (Or.inr (Or.inr ⟨hj.2.2.1, hj.2.2.2⟩))
  have hApprox2 : w'.valuation M (algebraMap L M (algebraMap K L (jInv2 W)) - j₀) < 1 := by
    by_contra h
    replace h := not_lt.1 h
    have h2 : 1 ≤ w'.valuation M ((algebraMap L M (algebraMap K L (jInv2 W)) - j₀) ^ 2) := by
      rw [map_pow]
      exact one_le_pow₀ h
    exact lt_irrefl _ ((h2.trans hClosed4).trans_lt hTwoFifthsBetaLeVarpi)
  have hjValLeOne : q.valuation K (jInv2 W) ≤ 1 := (valuation_eq_one_of_vanishing_order_eq_zero3 hj.1 hj.2.2.1).le
  obtain ⟨g, hg⟩ := exists_smul_scaled_fricke_congr hT ι p W e he τ hτ hΔ l hl hLogBound10 hLogHeight2 ιM hCardLt hζ
    (fun τ₀ A h₁ h₂ => (hExpFactor τ₀ A h₁ h₂).2) q hq w hw w' hw' hjValLeOne τ₀ A hA hATau j₀ hjZero hApprox2
  have hA₁ : (g.1 * (A * (g⁻¹).1)).det = l := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, hA, one_mul, mul_one]
  have hj₁ : ιM j₀ = modularJ (g • τ₀) := hjZero.trans ((hT.hReduction7.2 τ₀ (g • τ₀)).2 ⟨g, rfl⟩)
  obtain ⟨A', hAMem9, hAEq8, hASpec4⟩ := frobenius_torsion_of_period_pair hT ι p hp W e he τ hτ hΔ l hl
    hLogBound10 hLogHeight2 ιM hCardLt q hq w hw w' hw' hj σ hσ conjMatrix2 hLogSumNonneg7 (g • τ₀) _ hA₁ (is_mobius_transform_conj_of_fixed g hATau) j₀ hj₁ hApprox2 hg
  exact ⟨g • τ₀, A', j₀, hAMem9, hAEq8, hASpec4, hj₁, hClosed4, hg⟩

private lemma reduction_ne_scalar_of_prime_det {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (hLogHeight2 : 4 * l < p ^ 2)
    {A : Matrix (Fin 2) (Fin 2) ℤ} {τ₀ : ℍ} (hA : A.det = l) (hATau : IsMobiusTransform A τ₀ τ₀) (s : ZMod p) :
    A.map ((↑) : ℤ → ZMod p) ≠ s • 1 := by
  intro hs
  have hPair2 : ((A 0 1 : ℤ) : ZMod p) = 0 := by simpa using congrFun (congrFun hs 0) 1
  have hAux2 : ((A 1 0 : ℤ) : ZMod p) = 0 := by simpa using congrFun (congrFun hs 1) 0
  have hZeroAux : ((A 0 0 : ℤ) : ZMod p) = s := by simpa using congrFun (congrFun hs 0) 0
  have hEleven : ((A 1 1 : ℤ) : ZMod p) = s := by simpa using congrFun (congrFun hs 1) 1
  obtain ⟨b', hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hPair2
  obtain ⟨c', hc'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hAux2
  obtain ⟨u, hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 0 0 - A 1 1) p).1
    (by push_cast; rw [hZeroAux, hEleven, sub_self])
  rw [Matrix.det_fin_two] at hA
  obtain ⟨-, h⟩ := hATau
  set a := A 0 0
  set b := A 0 1
  set c := A 1 0
  set d := A 1 1
  have hy := τ₀.im_pos
  have hTailBound : (a : ℝ) * τ₀.re + b = (c * τ₀.re + d) * τ₀.re - c * τ₀.im ^ 2 := by
    have := congrArg Complex.re h
    simp at this
    linear_combination this
  have hMapAux4 : ((a : ℝ) - d - 2 * c * τ₀.re) * τ₀.im = 0 := by
    have := congrArg Complex.im h
    simp at this
    linear_combination this
  have hDep2 : (a : ℝ) - d = 2 * c * τ₀.re := by
    have := (mul_eq_zero.1 hMapAux4).resolve_right hy.ne'
    linarith
  have hD : (((a - d) ^ 2 + 4 * b * c : ℤ) : ℝ) = -4 * c ^ 2 * τ₀.im ^ 2 := by
    push_cast
    linear_combination (4 * (c : ℝ)) * hTailBound + ((a : ℝ) - d - 2 * c * τ₀.re) * hDep2
  have hDBound2 : (a - d) ^ 2 + 4 * b * c ≤ 0 := by
    have : (((a - d) ^ 2 + 4 * b * c : ℤ) : ℝ) ≤ 0 := by
      rw [hD]
      nlinarith [sq_nonneg (c : ℝ), sq_nonneg τ₀.im]
    exact_mod_cast this
  have hDiscLower : -4 * (l : ℤ) ≤ (a - d) ^ 2 + 4 * b * c := by nlinarith [sq_nonneg (a + d)]
  have hAuxiliary2 : (a - d) ^ 2 + 4 * b * c = (p : ℤ) ^ 2 * (u ^ 2 + 4 * b' * c') := by
    rw [hu, hb', hc']
    ring
  have hModLt3 : 4 * (l : ℤ) < (p : ℤ) ^ 2 := by exact_mod_cast hLogHeight2
  have hp0 : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := by positivity
  have hkReal : u ^ 2 + 4 * b' * c' = 0 := by
    rw [hAuxiliary2] at hDBound2 hDiscLower
    have h1 : u ^ 2 + 4 * b' * c' ≤ 0 := by
      by_contra hk
      nlinarith [not_le.1 hk]
    have h2 : -1 < u ^ 2 + 4 * b' * c' := by
      by_contra hk
      nlinarith [not_lt.1 hk]
    omega
  have hD0 : ((a - d) ^ 2 + 4 * b * c : ℤ) = 0 := by rw [hAuxiliary2, hkReal, mul_zero]
  have hc0 : c = 0 := by
    have h0 : (-4 * (c : ℝ) ^ 2 * τ₀.im ^ 2) = 0 := by rw [← hD, hD0, Int.cast_zero]
    have : (c : ℝ) = 0 := by
      have hy2 : τ₀.im ^ 2 ≠ 0 := pow_ne_zero 2 hy.ne'
      have : (c : ℝ) ^ 2 = 0 := by
        have := mul_eq_zero.1 h0
        rcases this with h | h
        · have := mul_eq_zero.1 h
          rcases this with h | h
          · norm_num at h
          · exact h
        · exact absurd h hy2
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    exact_mod_cast this
  have hAEqD : a = d := by
    have : (a : ℝ) = d := by rw [hc0] at hDep2; push_cast at hDep2; linarith
    exact_mod_cast this
  have hNonneg6 : b = 0 := by
    have : (b : ℝ) = 0 := by rw [hc0, hAEqD] at hTailBound; push_cast at hTailBound; linarith
    exact_mod_cast this
  rw [hc0, hNonneg6, hAEqD] at hA
  have h2 : (d.natAbs ^ 2 : ℕ) = l := by
    have := congrArg Int.natAbs hA
    simp only [mul_zero, sub_zero, Int.natAbs_mul, Int.natAbs_natCast] at this
    rw [sq]
    exact this
  exact Nat.Prime.not_prime_pow le_rfl (h2 ▸ hl)

open Classical in
theorem frobenius_matrix_generic_j (hT : KroneckerFrickeInputs) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (hΔ : W.Δ ≠ 0)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, IsCompatiblePeriodPair (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12)
    (l : ℕ) (hl : l.Prime) (hLogBound10 : 5 ≤ l) (hLogHeight2 : l ≠ p) (hLogBound9 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ))
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (hj : jInv2 W ≠ 0 ∧ jInv2 W ≠ 1728 ∧ projectiveVanishingOrder q (jInv2 W) = 0 ∧ projectiveVanishingOrder q (jInv2 W - 1728) = 0)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : IsFrobeniusAt2 l w σ) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (M.mulVec v)) :
    ∀ s : ZMod p, M ≠ s • 1 := by
  intro s hs
  obtain ⟨Mf, instF, hFieldInst, algX, ιM, hCardLt, hζ, hExpFactor⟩ := exists_number_field_containing_cm_values hT ι p l hl
  obtain ⟨w', hw'⟩ := exists_prime_above (M := Mf) w
  obtain ⟨ϖ, hϖ, hTwoFifthsBetaLeVarpi⟩ := exists_uniformizer_valuation_lt_one_above q w hw w' hw'
  obtain ⟨τ₀, A', j₀, hDetAux4, hUpdate2, hMapEq12, -⟩ := frobenius_matrix_generic_aux hT ι p hp W hΔ e he τ hτ l hl
    hLogBound10 hLogHeight2 ιM hCardLt hζ hExpFactor q hq w hw w' hw' ϖ hϖ hTwoFifthsBetaLeVarpi hj σ hσ M hM
  have hLabelBound : (p : ℝ) ^ (1 / 4 : ℝ) ≤ p := by
    calc (p : ℝ) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) (by norm_num)
      _ = p := Real.rpow_one _
  have hThreeBound2 : 3 * l < p := by exact_mod_cast hLogBound9.trans_le hLabelBound
  have hFourLLt : 4 * l < p ^ 2 := by nlinarith
  exact reduction_ne_scalar_of_prime_det hl hFourLLt hDetAux4 hUpdate2 s (hMapEq12.trans hs)

open Classical in
theorem frobenius_matrices_pair (hT : KroneckerFrickeInputs) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, IsCompatiblePeriodPair ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomicIntegers p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ModularExpansionData t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (hBoundAux : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (hLogBound10 : 5 ≤ l) (hLogHeight2 : l ≠ p)
    (hLogBound9 : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l)
    (hj : ∀ i, (jInv2 (W i) = 0 ∧ l % 3 = 1) ∨ (jInv2 (W i) = 1728 ∧ l % 4 = 1) ∨
      (jInv2 (W i) ≠ 0 ∧ jInv2 (W i) ≠ 1728 ∧ projectiveVanishingOrder q (jInv2 (W i)) = 0 ∧ projectiveVanishingOrder q (jInv2 (W i) - 1728) = 0))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : IsFrobeniusAt2 l w σ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
      e i ((M i).mulVec v))
    (hKey6 : ψ * M 0 = M 1 * ψ ∨ (W 0 = W 1 ∧ τ 0 = τ 1 ∧ (∀ v : Fin 2 → ZMod p, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧ J.trace = 0 ∧ J ≠ 0 ∧
        M 0 * J = c • (J * M 0))) :
    WeightedJOrderBound p A N ρ (algebraMap K L (jInv2 (W 0))) (algebraMap K L (jInv2 (W 1))) w
      (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) := by
  by_cases hs : ∃ i, jInv2 (W i) = 0 ∨ jInv2 (W i) = 1728
  · exact frobenius_matrices_pair_special_j hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ hBoundAux l hl
      hLogBound10 hLogHeight2 hLogBound9 q hq hj w hw hs σ hσ M hM hKey6
  have hgen : ∀ i, jInv2 (W i) ≠ 0 ∧ jInv2 (W i) ≠ 1728 ∧ projectiveVanishingOrder q (jInv2 (W i)) = 0 ∧
      projectiveVanishingOrder q (jInv2 (W i) - 1728) = 0 := by
    intro i
    have hi : jInv2 (W i) ≠ 0 ∧ jInv2 (W i) ≠ 1728 := by
      refine ⟨fun h => hs ⟨i, Or.inl h⟩, fun h => hs ⟨i, Or.inr h⟩⟩
    rcases hj i with h | h | h
    · exact absurd h.1 hi.1
    · exact absurd h.1 hi.2
    · exact h
  obtain ⟨Mf, instF, hFieldInst, algX, ιM, hCardLt, hζ, hExpFactor⟩ := exists_number_field_containing_cm_values hT ι p l hl
  obtain ⟨w', hw'⟩ := exists_prime_above (M := Mf) w
  obtain ⟨ϖ, hϖ, hTwoFifthsBetaLeVarpi⟩ := exists_uniformizer_valuation_lt_one_above q w hw w' hw'
  have hK₀ : ∀ k : ℕ, k ≤ ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ →
      (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) :=
    fun k hk => (Nat.le_floor_iff (by positivity)).1 hk
  have hAux5 : (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤
      projectiveVanishingOrder w ρ := by
    rcases hKey6 with h | ⟨hW, hTauLe, hx, a, c, J, hPsiIdeal, hJTraceZero, hJNonneg, hWitness2⟩
    · have hCurveData := fun i => frobenius_matrix_generic_aux hT ι p hp (W i) (hΔ i) (e i) (he i) (τ i) (hτ i)
        l hl hLogBound10 hLogHeight2 ιM hCardLt hζ hExpFactor q hq w hw w' hw' ϖ hϖ hTwoFifthsBetaLeVarpi (hgen i) σ hσ (M i) (hM i)
      choose τ₀ A' j₀ hDetAux4 hUpdate2 hMapEq12 hjZero hClosed4 hmt using hCurveData
      obtain ⟨X₀, hXZero2, hSetProp⟩ := exists_compatible_matrix_multiples hT p l hl hLogBound9 (τ₀ 0) (τ₀ 1) (A' 0) (A' 1)
        (hDetAux4 0) (hDetAux4 1) (hUpdate2 0) (hUpdate2 1) ψ (hψ ▸ ht) (Or.inl (by rw [hMapEq12 0, hMapEq12 1]; exact h))
      exact vanishing_bound_of_compatible_multiples hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ hBoundAux l hl hLogBound10 hLogHeight2 ιM hCardLt hζ hExpFactor
        q hq w hw w' hw' ϖ hϖ hgen τ₀ A' hDetAux4 hUpdate2 j₀ hjZero hClosed4 hmt X₀ hXZero2 _
        (fun k hkBound5 hk => hSetProp k hkBound5 (hK₀ k hk))
    · obtain ⟨τ₀, A', j₀, hDetAux4, hUpdate2, hMapEq12, hjZero, hClosed4, hmt⟩ := frobenius_matrix_generic_aux hT ι p hp (W 0)
        (hΔ 0) (e 0) (he 0) (τ 0) (hτ 0) l hl hLogBound10 hLogHeight2 ιM hCardLt hζ hExpFactor q hq w hw w' hw' ϖ hϖ hTwoFifthsBetaLeVarpi (hgen 0)
        σ hσ (M 0) (hM 0)
      obtain ⟨X₀, hXZero2, hSetProp⟩ := exists_compatible_matrix_multiples hT p l hl hLogBound9 τ₀ τ₀ A' A' hDetAux4 hDetAux4 hUpdate2 hUpdate2 ψ
        (hψ ▸ ht) (Or.inr ⟨rfl, rfl, a, c, J, hPsiIdeal, hJTraceZero, hJNonneg, by rw [hMapEq12]; exact hWitness2⟩)
      have hwv : ∀ (k : Fin 3) v, algebraicFrickeValue k p (W 1) (e 1 v) = algebraicFrickeValue k p (W 0) (e 0 v) := by
        intro k v
        simp only [algebraicFrickeValue, ← hx v, hW]
      refine vanishing_bound_of_compatible_multiples hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ hBoundAux l hl hLogBound10 hLogHeight2 ιM hCardLt hζ hExpFactor
        q hq w hw w' hw' ϖ hϖ hgen (fun _ => τ₀) (fun _ => A') (fun _ => hDetAux4) (fun _ => hUpdate2)
        (fun _ => j₀) (fun _ => hjZero) ?_ ?_ X₀ hXZero2 _ (fun k hkBound5 hk => hSetProp k hkBound5 (hK₀ k hk))
      · refine Fin.forall_fin_two.2 ⟨hClosed4, ?_⟩
        simpa only [hW] using hClosed4
      · refine Fin.forall_fin_two.2 ⟨hmt, fun k v hWitness => ?_⟩
        rw [hwv]
        exact hmt k v hWitness
  unfold WeightedJOrderBound weightedNegativeJOrders
  rw [vanishing_order_zero_of_comap q w hw (hgen 0).2.2.1, vanishing_order_zero_of_comap q w hw (hgen 1).2.2.1]
  simp only [Int.cast_zero, min_self, add_zero, mul_zero, zero_add]
  convert hAux5 using 1
  ring

end ArithmeticResults
