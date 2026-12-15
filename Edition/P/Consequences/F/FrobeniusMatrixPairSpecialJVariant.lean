/- Reading edition
Repeats the treatment of a pair of curves where one has j equal to 0 or 1728, controlling
Frobenius matrices through affine compatibility and valuations at primes over l.
-/

module
public import P.Consequences.N.NumberFieldContainingModularValuesPart2
public import P.Consequences.I.IntegralJNearCMFixedPointsAboveLPart2
public import P.Consequences.S.SimultaneousFrickeValueCongruencesPart2
public import P.Consequences.F.FrobeniusTorsionAndFrickeCongruencesPart2
public import P.Consequences.C.CompatibleMatrixWithControlledMultiplesPart2
public import P.Consequences.M.ModularJInvariantUnderSLTwoPart3
public import P.Consequences.F.FrobeniusMatrixSpecialJPart2
public import P.Consequences.V.VanishingBoundFromJApproximationPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Helpers

private lemma affineCompatible_of_smul (g : SL(2, ℤ)) {τ σ : ℍ} (h : g • τ = σ) : IsMobiusTransform g.1 τ σ := by
  refine ⟨by simp, ?_⟩
  have hD : ((g 1 0 : ℤ) : ℂ) * τ + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h0
    have hIm := congrArg Complex.im h0
    have hRe := congrArg Complex.re h0
    simp at hIm hRe
    have hc : g 1 0 = 0 := by
      rcases hIm with h | h
      · exact_mod_cast h
      · exact absurd h τ.im_pos.ne'
    have hd : g 1 1 = 0 := by simpa [hc] using hRe
    have hDet := g.2
    rw [Matrix.det_fin_two] at hDet
    simp [hc, hd] at hDet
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

private lemma affineCompatible_smul {X : Matrix (Fin 2) (Fin 2) ℤ} {τ σ : ℍ} (h : IsMobiusTransform X τ σ) {k : ℤ}
    (hk : 0 < k) : IsMobiusTransform (k • X) τ σ := by
  refine ⟨by rw [Matrix.det_smul, Fintype.card_fin]; exact mul_pos (pow_pos hk 2) h.1, ?_⟩
  simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  linear_combination (k : ℂ) * h.2

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_eq_one_of_vanishing_order_eq_zero3 {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : projectiveVanishingOrder v x = 0) : v.valuation F x = 1 := by
  unfold projectiveVanishingOrder at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma projectiveVanishingOrder_nonneg {v : HeightOneSpectrum (𝓞 F)} {x : F}
    (h : v.valuation F x ≤ 1) : 0 ≤ projectiveVanishingOrder v x := by
  unfold projectiveVanishingOrder
  rcases eq_or_ne (v.valuation F x) 0 with h0 | h0
  · rw [h0, WithZero.log_zero]; simp
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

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
  have hValUniformizer : q.valuation K (algebraMap (𝓞 K) K u) = WithZero.exp (-1) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hu]
  refine ⟨algebraMap (𝓞 K) K u, by simp [projectiveVanishingOrder, hValUniformizer], ?_⟩
  rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w, hValUniformizer]
  have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
    (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

end Helpers

open Classical in
theorem frobenius_matrices_pair_special_j (hT : KroneckerFrickeInputs) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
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
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (hPointCondition : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (hlGe : 5 ≤ l) (hlSmall : l ≠ p)
    (hlCond : (3 * l : ℝ) < (p : ℝ) ^ (1 / 4 : ℝ)) (q : HeightOneSpectrum (𝓞 K))
    (hq : Ideal.absNorm q.asIdeal = l)
    (hj : ∀ i, (jInv2 (W i) = 0 ∧ l % 3 = 1) ∨ (jInv2 (W i) = 1728 ∧ l % 4 = 1) ∨
      (jInv2 (W i) ≠ 0 ∧ jInv2 (W i) ≠ 1728 ∧ projectiveVanishingOrder q (jInv2 (W i)) = 0 ∧ projectiveVanishingOrder q (jInv2 (W i) - 1728) = 0))
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (hSpecialJ : ∃ i, jInv2 (W i) = 0 ∨ jInv2 (W i) = 1728) (σ : L ≃ₐ[K] L) (hσ : IsFrobeniusAt2 l w σ) (M : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : ∀ i (v : Fin 2 → ZMod p), WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
      e i ((M i).mulVec v))
    (hCommuteOrScalar : ψ * M 0 = M 1 * ψ ∨ (W 0 = W 1 ∧ τ 0 = τ 1 ∧ (∀ v : Fin 2 → ZMod p, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      ∃ (a c : ZMod p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), ψ = a • 1 + J ∧ J.trace = 0 ∧ J ≠ 0 ∧
        M 0 * J = c • (J * M 0))) :
    WeightedJOrderBound p A N ρ (algebraMap K L (jInv2 (W 0))) (algebraMap K L (jInv2 (W 1))) w
      (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) := by
  set K₀ := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ with hKZeroDef
  have hThreeLPos : (0 : ℝ) < 3 * l := by have := hl.pos; positivity
  have hK₀ : 1 ≤ K₀ := Nat.le_floor (by rw [Nat.cast_one, one_le_div hThreeLPos]; exact hlCond.le)
  have hPsiDetNe : ψ.det ≠ 0 := hψ ▸ ht
  have hSpecialJ2 : ∀ i, (jInv2 (W i) = 0 ∨ jInv2 (W i) = 1728) →
      (jInv2 (W i) = 0 ∧ l % 3 = 1) ∨ (jInv2 (W i) = 1728 ∧ l % 4 = 1) := fun i hi => by
    rcases hj i with h | h | h
    exacts [Or.inl h, Or.inr h, (hi.elim h.1 h.2.1).elim]
  have hGenericJ : ∀ i, ¬ (jInv2 (W i) = 0 ∨ jInv2 (W i) = 1728) →
      jInv2 (W i) ≠ 0 ∧ jInv2 (W i) ≠ 1728 ∧ projectiveVanishingOrder q (jInv2 (W i)) = 0 ∧
        projectiveVanishingOrder q (jInv2 (W i) - 1728) = 0 := fun i hi => by
    rcases hj i with h | h | h
    exacts [(hi (Or.inl h.1)).elim, (hi (Or.inr h.1)).elim, h]
  have hint : ∀ i, 0 ≤ projectiveVanishingOrder w (algebraMap K L (jInv2 (W i))) := fun i => by
    by_cases hi : jInv2 (W i) = 0 ∨ jInv2 (W i) = 1728
    · refine projectiveVanishingOrder_nonneg ?_
      rcases hi with h | h
      · rw [h, map_zero, map_zero]; exact zero_le_one
      · rw [h, map_ofNat, show (1728 : L) = algebraMap (𝓞 L) L 1728 from (map_ofNat _ 1728).symm]
        exact w.valuation_le_one _
    · exact (vanishing_order_zero_of_comap q w hw (hGenericJ i hi).2.2.1).ge
  have hFs : ∀ i, (jInv2 (W i) = 0 ∨ jInv2 (W i) = 1728) → ∃ A' : Matrix (Fin 2) (Fin 2) ℤ,
      A'.det = l ∧ IsMobiusTransform A' (τ i) (τ i) ∧ A'.map ((↑) : ℤ → ZMod p) = M i := fun i hi =>
    frobenius_matrix_special_j hT ι p hp (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) l hl
      hlGe hlSmall q hq w hw (hSpecialJ2 i hi) σ hσ (M i) (hM i)
  have key : (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ projectiveVanishingOrder w ρ := by
    have hKBound : ∀ k : ℕ, k ≤ K₀ → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) := fun k hk =>
      (Nat.cast_le.2 hk).trans (Nat.floor_le (by positivity))
    have hCompat : ∀ X₀ : Matrix (Fin 2) (Fin 2) ℤ, IsMobiusTransform X₀ (τ 0) (τ 1) →
        (∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → IsSmallModularWitness ψ ((k : ℤ) • X₀)) →
          False := by
      intro X₀ hCompat91 hSetProp
      set S := (Finset.Icc 1 K₀).image (fun k : ℕ => (k : ℤ) • X₀) with hS
      have hXNe : X₀ ≠ 0 := by
        rintro rfl
        have := hCompat91.1
        simp at this
      have hmem : ∀ X ∈ S, IsSmallModularWitness ψ X ∧ IsMobiusTransform X (τ 0) (τ 1) ∧ -X ∉ S := by
        intro X hX
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hX
        obtain ⟨hkLow, hKLe27⟩ := Finset.mem_Icc.1 hk
        refine ⟨hSetProp k hkLow (hKBound k hKLe27), affineCompatible_smul hCompat91 (by omega), fun hneg => ?_⟩
        obtain ⟨k', hk', hKEq⟩ := Finset.mem_image.1 hneg
        have h1 := (Finset.mem_Icc.1 hk').1
        have h2 : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, hKEq, neg_add_cancel]
        rcases smul_eq_zero.1 h2 with h | h
        · omega
        · exact hXNe h
      obtain ⟨C, δ, hδ, hbound⟩ := hR.order ψ (τ 0) (τ 1) S hψ hmem
      have hcard : 0 < S.card :=
        Finset.card_pos.2 ⟨X₀, Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hK₀⟩, by simp⟩⟩
      have h0 := hbound (τ 0) (τ 1) 0 hδ (by simp) (by simp)
      rw [zero_pow (Nat.mul_pos hR.pos.1 hcard).ne', mul_zero, norm_le_zero_iff, ← hρ] at h0
      exact hPointCondition (ι.injective (by rw [h0, map_zero]))
    have hfin : ∀ i s g : Fin 2, i ≠ s → s ≠ g → i = g := by decide
    have hSpecialPair : ∀ s g : Fin 2, s ≠ g → (jInv2 (W s) = 0 ∨ jInv2 (W s) = 1728) →
        ¬ (jInv2 (W g) = 0 ∨ jInv2 (W g) = 1728) →
          (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ projectiveVanishingOrder w ρ := by
      intro s g hsg hs hg
      have hgen := hGenericJ g hg
      obtain ⟨As, hAs, hAsProp, hAsAux⟩ := hFs s hs
      obtain ⟨Mf, _, _, _, ιM, hCardLt, hζ, hExpFactor⟩ := exists_number_field_containing_cm_values hT ι p l hl
      obtain ⟨w', hw'⟩ := exists_prime_above (M := Mf) w
      obtain ⟨ϖ, hϖ, hVarpiVal⟩ := exists_uniformizer_valuation_lt_one_above q w hw w' hw'
      obtain ⟨τ₁, A₁, j₀, hA₁, hAOneCompat, hjZero, hApprox⟩ := integral_j_close_to_cm_value hT ι l hl hlGe ιM hCardLt
        (fun τ₀ A hA h => (hExpFactor τ₀ A hA h).1) q hq w hw w' hw' ϖ hϖ (jInv2 (W g))
        (Or.inr (Or.inr ⟨hgen.2.2.1, hgen.2.2.2⟩))
      have hValClose : w'.valuation Mf (algebraMap L Mf (algebraMap K L (jInv2 (W g))) - j₀) < 1 := by
        have h2 := hApprox.trans_lt hVarpiVal
        rwa [map_pow, pow_lt_one_iff two_ne_zero] at h2
      have hJIntegral : q.valuation K (jInv2 (W g)) ≤ 1 :=
        (valuation_eq_one_of_vanishing_order_eq_zero3 hgen.1 hgen.2.2.1).le
      obtain ⟨g', hGPrime⟩ := exists_smul_scaled_fricke_congr hT ι p (W g) (e g) (he g) (τ g) (hτ g) (hΔ g) l hl hlGe hlSmall
        ιM hCardLt hζ (fun τ₀ A hA h => (hExpFactor τ₀ A hA h).2) q hq w hw w' hw' hJIntegral τ₁ A₁ hA₁ hAOneCompat j₀ hjZero
        hValClose
      have hA₂ : (g'.1 * (A₁ * (g'⁻¹).1)).det = l := by
        rw [Matrix.det_mul, Matrix.det_mul, hA₁, Matrix.SpecialLinearGroup.det_coe,
          Matrix.SpecialLinearGroup.det_coe, one_mul, mul_one]
      have hCompatConj := is_mobius_transform_conj_of_fixed g' hAOneCompat
      have hJMap : ιM j₀ = modularJ (g' • τ₁) := by rw [modular_j_smul_eq, hjZero]
      obtain ⟨hCharsAgree, hAg, hFrameAux, hAuxSpec⟩ := frobenius_torsion_of_period_pair hT ι p hp (W g) (e g) (he g)
        (τ g) (hτ g) (hΔ g) l hl hlGe hlSmall ιM hCardLt q hq w hw w' hw' hgen σ hσ (M g) (hM g) (g' • τ₁) _
        hA₂ hCompatConj j₀ hJMap hValClose hGPrime
      obtain ⟨τ₀, hTauZeroS, hTauZeroG⟩ : ∃ τ₀ : Fin 2 → ℍ, τ₀ s = τ s ∧ τ₀ g = g' • τ₁ :=
        ⟨fun i => if i = s then τ s else g' • τ₁, by simp, by simp [Ne.symm hsg]⟩
      obtain ⟨B, hB⟩ : ∃ B : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ, ∀ i, (B i).det = l ∧
          IsMobiusTransform (B i) (τ₀ i) (τ₀ i) ∧ (B i).map ((↑) : ℤ → ZMod p) = M i := by
        refine ⟨fun i => if i = s then As else hCharsAgree, fun i => ?_⟩
        by_cases hi : i = s
        · subst hi
          simp only [↓reduceIte, hTauZeroS]
          exact ⟨hAs, hAsProp, hAsAux⟩
        · have hig := hfin i s g hi hsg
          simp only [hi, ↓reduceIte]
          rw [hig, hTauZeroG]
          exact ⟨hAg, hFrameAux, hAuxSpec⟩
      have hint' : ψ * (B 0).map ((↑) : ℤ → ZMod p) = (B 1).map ((↑) : ℤ → ZMod p) * ψ := by
        rw [(hB 0).2.2, (hB 1).2.2]
        rcases hCommuteOrScalar with h | ⟨hW, -⟩
        · exact h
        · exfalso
          have hWEq : ∀ i, W i = W 0 := by
            intro i
            fin_cases i
            exacts [rfl, hW.symm]
          have hWsg : W s = W g := (hWEq s).trans (hWEq g).symm
          exact hg (hWsg ▸ hs)
      obtain ⟨X₀, hCompat91, hSetProp⟩ := exists_compatible_matrix_multiples hT p l hl hlCond (τ₀ 0) (τ₀ 1) (B 0) (B 1)
        (hB 0).1 (hB 1).1 (hB 0).2.1 (hB 1).2.1 ψ hPsiDetNe (Or.inl hint')
      have hCompatG : IsMobiusTransform (g'.1 * (A₁ * (g'⁻¹).1)) (τ₀ g) (τ₀ g) := by rw [hTauZeroG]; exact hCompatConj
      have hJMapG : ιM j₀ = modularJ (τ₀ g) := by rw [hTauZeroG]; exact hJMap
      have hFrickeExists : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : Mf,
          ιM x = frickeScale k p * frickeFunction k p v (τ₀ g) ∧
          w'.valuation Mf (algebraMap L Mf (algebraicFrickeValue k p (W g) (e g v)) - x) < 1 := by
        rw [hTauZeroG]; exact hGPrime
      exact vanishing_bound_of_j_approximation hT ι p hp W hΔ e he τ hτ hR ψ hψ ht ρ hρ hPointCondition l hl hlGe hlSmall ιM
        hCardLt hζ hExpFactor q hq w hw w' hw' ϖ hϖ s g hsg hs τ₀ hTauZeroS _ hA₂ hCompatG j₀ hJMapG hFrickeExists X₀ hCompat91 K₀
        (fun k hkLow hKLe27 => hSetProp k hkLow (hKBound k hKLe27)) hgen hApprox
    by_cases h0 : jInv2 (W 0) = 0 ∨ jInv2 (W 0) = 1728 <;>
      by_cases h1 : jInv2 (W 1) = 0 ∨ jInv2 (W 1) = 1728
    ·
      exfalso
      obtain ⟨aZero, hAZero, hAZeroCompat, hAZeroSpec⟩ := hFs 0 h0
      obtain ⟨A1, hA1, hAOneAffine, hAOneSpec⟩ := hFs 1 h1
      obtain ⟨X₀, hCompat91, hSetProp⟩ : ∃ X₀ : Matrix (Fin 2) (Fin 2) ℤ, IsMobiusTransform X₀ (τ 0) (τ 1) ∧
          ∀ k : ℕ, 1 ≤ k → (k : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) / (3 * l) → IsSmallModularWitness ψ ((k : ℤ) • X₀) := by
        rcases hCommuteOrScalar with h | ⟨-, hTauEq12, -, a, c, J, hJ14, hJt, hDet33, hJBound14⟩
        · exact exists_compatible_matrix_multiples hT p l hl hlCond (τ 0) (τ 1) aZero A1 hAZero hA1 hAZeroCompat hAOneAffine ψ hPsiDetNe
            (Or.inl (by rw [hAZeroSpec, hAOneSpec]; exact h))
        · exact exists_compatible_matrix_multiples hT p l hl hlCond (τ 0) (τ 1) aZero aZero hAZero hAZero hAZeroCompat (hTauEq12 ▸ hAZeroCompat) ψ hPsiDetNe
            (Or.inr ⟨hTauEq12, rfl, a, c, J, hJ14, hJt, hDet33, by rw [hAZeroSpec]; exact hJBound14⟩)
      exact hCompat X₀ hCompat91 hSetProp
    · exact hSpecialPair 0 1 (by decide) h0 h1
    · exact hSpecialPair 1 0 (by decide) h1 h0
    · exfalso
      obtain ⟨i, hi⟩ := hSpecialJ
      fin_cases i
      exacts [h0 hi, h1 hi]
  unfold WeightedJOrderBound weightedNegativeJOrders
  rw [min_eq_left (by exact_mod_cast hint 0), min_eq_left (by exact_mod_cast hint 1)]
  calc (A / p : ℝ) * (0 + 0) + N * (K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6)
      = N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6 := by ring
    _ ≤ projectiveVanishingOrder w ρ := key

end ArithmeticResults
