/- Reading edition
Bounds section gauges by scaled supremum norms and extracts a coefficient inequality from
a quadratic growth estimate valid for all n, combining these to prove the growth-bound
statement.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical

namespace copyBoundBySelfPairing

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem mul_gen_pow_mem_localRing (k : GaloisBasis) [IsCurveFunctionField Ω F] (hB : FunctionFieldBase L t) (hg : 2 ≤ genus2 Ω F) {X : Frame Ω F}
    {b : NormalizedPlace L t} {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} (hM : IsAdaptedModel X b.1 M) {m : ℕ} (hm : 1 ≤ m) {q : F}
    (hq : q ∈ X.R m 0) (h1 : ∀ i, M.differentialNorm X m i q ≤ 1) (β : S.ComponentPlace) : q * M.gen X β ^ m ∈ M.CoordPolynomial β := by
  obtain ⟨-, hFormSpec, hgen, -, -⟩ := k.form.forms2 L Ω F t hB hg X b S M hM
  have hGenBound : ∀ i, M.v i (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) = 1 → M.v i (q * M.gen X β ^ m) ≤ 1 := by
    intro i hi
    have hD : X.D (M.z i) ≠ 0 := by
      intro h0
      rw [h0] at hi
      simp at hi
    have e : q * M.gen X β ^ m = q / X.D (M.z i) ^ (m : ℤ) * (M.gen X β / X.D (M.z i) ^ (-1 : ℤ)) ^ m := by
      rw [zpow_neg_one, zpow_natCast]
      field_simp
      ring
    rw [e, map_mul, map_pow, hi, one_pow, mul_one]
    exact h1 i
  refine ⟨fun x hx => ?_, hGenBound _ (hgen β).1, hGenBound _ (hgen β).2.1⟩
  have hValLe : x.OrderAtLeast3 (-(m * X.K x)) q := by
    have := (k.saturated_of_lift_base.spaceMono Ω F _ q).1 hq x
    simpa [Frame.R] using this
  have hgx : x.OrderAtLeast3 (m * X.K x) (M.gen X β ^ m) := by
    by_cases h0 : M.gen X β = 0
    · exact Or.inl (by simp [h0, show m ≠ 0 by omega])
    · exact Or.inr (by rw [x.order_pow18 k.saturated_of_lift_base.existence3 h0, hFormSpec β x hx])
  simpa using x.bounded_mul67 k.saturated_of_lift_base.existence3 hValLe hgx

theorem sectionGauge_le_scaled_sup (k : GaloisBasis) (projectiveIndex : ProjectiveLineToolkit) (hca : DerivationDivisorBalance) [IsCurveFunctionField Ω F] (hB : FunctionFieldBase L t) (hg : 2 ≤ genus2 Ω F)
    {X : Frame Ω F} {l : Finset F} {degreeMul2 : ℕ} (hcan : IsDerivationDivisor L t X l degreeMul2) (hl : l.Nonempty) (b : NormalizedPlace L t)
    {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S} (hP : FreeSplitConfiguration X b.1 M ∅) {n : ℕ} (hn : 1 ≤ n) {v : F}
    (hWitness : v ∈ X.R ((3 * n : ℕ) : ℤ) 0) :
    sectionGauge (fun q : l => q.1) n b.1 v ≤ (max 1 (b.1 t))⁻¹ ^ (degreeMul2 * n) * gaussSupNorm X ((3 * n : ℕ) : ℤ) b.1 v := by
  have hM := hP.model
  obtain ⟨-, -, -, hFormProp, -⟩ := k.form.forms2 L Ω F t hB hg X b S M hM
  have hBound := hFormProp ((3 * n : ℕ) : ℤ) (by omega) v hWitness
  set t0 : Ω := if 1 < b.1 t then t else 1 with hPos12
  have hT0Eq : b.1 t0 = max 1 (b.1 t) := by
    by_cases h : 1 < b.1 t
    · simp [hPos12, h, h.le]
    · simp [hPos12, h, not_lt.1 h]
  have hT0Ne : t0 ≠ 0 := by
    intro h0
    have := hT0Eq
    rw [h0, map_zero] at this
    exact absurd this.symm (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
  have hValSub3 : ∀ V : ValuationSubring F, IsUnitBounded b.1 V →
      max 1 (V.valuation (algebraMap Ω F t)) = V.valuation (algebraMap Ω F t0) := by
    intro V hV
    by_cases h : 1 < b.1 t
    · have htne : t ≠ 0 := by
        rintro rfl
        simp at h
      have hinv : algebraMap Ω F t⁻¹ ∈ V := hV _ (by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ h).le)
      rw [← V.valuation_le_one_iff, map_inv₀, map_inv₀] at hinv
      have h1 : 1 ≤ V.valuation (algebraMap Ω F t) := by
        have hNonzero : V.valuation (algebraMap Ω F t) ≠ 0 := by simp [htne]
        exact (inv_le_one₀ (zero_lt_iff.2 hNonzero)).1 hinv
      simp [hPos12, h, h1]
    · have ht : algebraMap Ω F t ∈ V := hV _ (not_lt.1 h)
      rw [← V.valuation_le_one_iff] at ht
      simp [hPos12, h, ht]
  have key : ∀ c : Ω, c ≠ 0 → gaussSupNorm X ((3 * n : ℕ) : ℤ) b.1 v ≤ b.1 c * max 1 (b.1 t) ^ (degreeMul2 * n) →
      sectionGauge (fun q : l => q.1) n b.1 v ≤ b.1 c := by
    intro c hc hle
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨c, hc, rfl, fun V hV => ?_⟩
    obtain ⟨β, hβ⟩ := projectiveIndex.centre L Ω F t hB X b S M hM.pre V hV
    have hCa := hca L Ω F t hB hg X l degreeMul2 hcan b S M ∅ hP β V hβ
    obtain ⟨q, hQMem, hqs⟩ := l.exists_mem_eq_sup hl V.valuation
    rw [hValSub3 V hV, hqs] at hCa
    have hValNe5 : V.valuation (algebraMap Ω F t0) ≠ 0 := by simp [hT0Ne]
    have hQNeZero : q ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_mul] at hCa
      exact pow_ne_zero _ hValNe5 hCa.symm
    have hg0 : M.gen X β ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_pow (by norm_num), mul_zero] at hCa
      exact pow_ne_zero _ hValNe5 hCa.symm
    set c1 : Ω := c * t0 ^ (degreeMul2 * n) with hc1
    have hC1Ne : c1 ≠ 0 := mul_ne_zero hc (pow_ne_zero _ hT0Ne)
    have hw : (c1⁻¹ • v) * M.gen X β ^ (3 * n) ∈ M.CoordPolynomial β := by
      refine mul_gen_pow_mem_localRing k hB hg hM (by omega) ((X.R _ 0).smul_mem _ hWitness) (fun i => ?_) β
      simp only [GaussianRayAgreement.differentialNorm, smul_div_assoc]
      rw [hM.toIsReductionModel.val_smul3, map_inv₀]
      have h1 : M.differentialNorm X ((3 * n : ℕ) : ℤ) i v ≤ b.1 c1 := by
        rw [hc1, map_mul, map_pow, hT0Eq]
        exact (hBound ▸ Finset.le_sup (f := fun i => M.differentialNorm X ((3 * n : ℕ) : ℤ) i v) (Finset.mem_univ i)).trans hle
      have hb1 : b.1 c1 ≠ 0 := by simp [hC1Ne]
      calc (b.1 c1)⁻¹ * M.v i (v / X.D (M.z i) ^ ((3 * n : ℕ) : ℤ)) ≤ (b.1 c1)⁻¹ * b.1 c1 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 := inv_mul_cancel₀ hb1
    refine ⟨⟨q, hQMem⟩, v / (algebraMap Ω F c * q ^ n), ?_, ?_⟩
    · have ha : v / (algebraMap Ω F c * q ^ n) = ((c1⁻¹ • v) * M.gen X β ^ (3 * n)) *
          (algebraMap Ω F t0 ^ (degreeMul2 * n) / (q * M.gen X β ^ 3) ^ n) := by
        have : algebraMap Ω F t0 ≠ 0 := by simp [hT0Ne]
        have : algebraMap Ω F c ≠ 0 := by simp [hc]
        rw [hc1, Algebra.smul_def, map_inv₀, map_mul, map_pow]
        field_simp
        ring
      rw [ha]
      refine V.mul_mem _ _ (hβ _ hw) ?_
      rw [← V.valuation_le_one_iff, map_div₀, map_pow, map_pow, map_mul, map_pow, hCa, pow_mul]
      exact (div_self (pow_ne_zero _ (pow_ne_zero _ hValNe5))).le
    · have : algebraMap Ω F c ≠ 0 := by simp [hc]
      rw [Algebra.smul_def]
      field_simp
  by_cases h0 : gaussSupNorm X ((3 * n : ℕ) : ℤ) b.1 v = 0
  · rw [h0, mul_zero]
    obtain ⟨c, hc0, hc1⟩ := b.exists_ne_zero_valuation_lt_one
    by_contra hpos
    rw [not_le] at hpos
    obtain ⟨N, hN⟩ := b.exists_pow_lt2 hpos hc1
    have := key (c ^ N) (pow_ne_zero _ hc0) (by rw [h0]; positivity)
    exact lt_irrefl _ (this.trans_lt hN)
  · have hNonzero : (Finset.univ : Finset S.ι).Nonempty := by
      by_contra hNonzero
      rw [Finset.not_nonempty_iff_eq_empty] at hNonzero
      exact h0 (by rw [hBound, hNonzero, Finset.sup_empty]; rfl)
    obtain ⟨i, -, hi⟩ := Finset.univ.exists_mem_eq_sup hNonzero fun i => M.differentialNorm X ((3 * n : ℕ) : ℤ) i v
    obtain ⟨c0, hc0⟩ := hM.group i (v / X.D (M.z i) ^ ((3 * n : ℕ) : ℤ))
    have hHeightEq : gaussSupNorm X ((3 * n : ℕ) : ℤ) b.1 v = b.1 c0 := by rw [hBound, hi, GaussianRayAgreement.differentialNorm, hc0]
    have hc0NeZero : c0 ≠ 0 := by
      rintro rfl
      exact h0 (by rw [hHeightEq, map_zero])
    have hT : max 1 (b.1 t) ^ (degreeMul2 * n) ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _)))
    have := key (c0 / t0 ^ (degreeMul2 * n)) (div_ne_zero hc0NeZero (pow_ne_zero _ hT0Ne)) (by
      rw [map_div₀, map_pow, hT0Eq, div_mul_cancel₀ _ hT, hHeightEq])
    rw [map_div₀, map_pow, hT0Eq] at this
    rw [hHeightEq, inv_pow, mul_comm]
    exact this


theorem quadratic_coefficient_bound {twelveLambdaSubMeanDelta la Q c a g degreeMul2 : ℝ} (h : ∀ n : ℕ, 1 ≤ n →
    la + (3 * n) * (3 * n - 1) / 2 * twelveLambdaSubMeanDelta + (3 * n * a + 1 - g) * (degreeMul2 * n) ≤ n ^ 2 / 2 * Q + c * (n + 1)) :
    9 * twelveLambdaSubMeanDelta + 6 * degreeMul2 * a ≤ Q := by
  by_contra hlt
  rw [not_le] at hlt
  set δ := 9 * twelveLambdaSubMeanDelta + 6 * degreeMul2 * a - Q with hδ
  have hDeltaPos : 0 < δ := by linarith
  set R := 4 * |c| + 2 * |la| + 3 * |twelveLambdaSubMeanDelta| + 2 * |(1 - g) * degreeMul2| with hR
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  have h1 := h (N + 1) (by omega)
  push_cast at h1
  set x : ℝ := N + 1 with hx
  have hx1 : 1 ≤ x := by simp [hx]
  have hxR : R < x * δ := by
    rw [div_lt_iff₀ hDeltaPos] at hN
    nlinarith
  have key : x ^ 2 * δ ≤ 2 * c * (x + 1) - 2 * la + 3 * x * twelveLambdaSubMeanDelta - 2 * ((1 - g) * degreeMul2) * x := by
    rw [hδ]; nlinarith
  have hb : 2 * c * (x + 1) - 2 * la + 3 * x * twelveLambdaSubMeanDelta - 2 * ((1 - g) * degreeMul2) * x ≤ x * R := by
    have e1 : c * (x + 1) ≤ |c| * (2 * x) := by
      have := le_abs_self c
      have := abs_nonneg c
      nlinarith
    have e2 : -la ≤ |la| * x := by
      have := neg_abs_le la
      have := abs_nonneg la
      nlinarith
    have hMulAbsLe : x * twelveLambdaSubMeanDelta ≤ x * |twelveLambdaSubMeanDelta| := mul_le_mul_of_nonneg_left (le_abs_self twelveLambdaSubMeanDelta) (by linarith)
    have hNegLe : -(((1 - g) * degreeMul2) * x) ≤ |(1 - g) * degreeMul2| * x := by
      have := neg_abs_le ((1 - g) * degreeMul2)
      nlinarith
    rw [hR]; nlinarith
  nlinarith


theorem summable_inv_max_pow_mean (projectiveIndex : ProjectiveLineToolkit) (hB : FunctionFieldBase L t) (hMean3 : MeanValueAxioms L t) (j : ℕ) :
    IsAdmissiblePlaceFunction (fun b : NormalizedPlace L t => size2 ((max 1 (b.1 t))⁻¹ ^ j)) ∧
      mean2 (fun b : NormalizedPlace L t => size2 ((max 1 (b.1 t))⁻¹ ^ j)) = j := by
  obtain ⟨hS, hM, -⟩ := projectiveIndex.baseData15 L Ω t hB
  have e : (fun b : NormalizedPlace L t => size2 ((max 1 (b.1 t))⁻¹ ^ j)) = (-(j : ℝ)) • fun b : NormalizedPlace L t => size2 (max 1 (b.1 t)) := by
    funext b
    simp only [neg_log_pow, neg_log_inv, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e]
  refine ⟨?_, by rw [hMean3.linear2.smul _ _ hS, hM]; ring⟩
  exact hMean3.map₂ (fun x _ => -(j : ℝ) * x) _ _ (by simp) hS hS

theorem height_bot2 (hMean3 : MeanValueAxioms L t) {V : Type} [AddCommGroup V] [Module Ω V] (ν : NormalizedPlace L t → V → ℝ≥0) :
    avgLogCovolume ν (⊥ : Submodule Ω V) = 0 := by
  have h : ∀ (r : ℕ) (e : Fin r → V), r = 0 → ∀ w : V → ℝ≥0, determinantNorm Ω w e = 1 := by
    rintro r e rfl w
    simp [determinantNorm]
  have h0 : (fun b : NormalizedPlace L t => size2 (determinantNorm Ω (ν b) (base_proof (⊥ : Submodule Ω V)))) = 0 := by
    funext b
    rw [h _ _ (finrank_bot Ω V), neg_log_one]
    rfl
  rw [avgLogCovolume, h0, hMean3.linear2.map_zero10]

end copyBoundBySelfPairing

open copyBoundBySelfPairing in
theorem quadratic_growth_proof : copyBoundReduction := by
  intro k projectiveIndex hca hCase hNormBound28 hTensor L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE K _ _ _ _ hx B hI C hCX
  set s : E.l → F := fun q => q.1 with hs
  obtain ⟨⟨hs0, hS1⟩, -⟩ := hNormBound28 L Ω F t hB hg ρ r E η ξ hE
  have hCanon2 : poleDivisor Ω s = (3 : ℤ) • E.X.K := hS1
  have hSat := hI.saturated_of_lift_base F E.X.x rfl E.l s hs0
  obtain ⟨hff, hSpec⟩ := (hTensor L Ω F t hB hg ρ r E η ξ hE K hx B hI).2
  have hDegree := k.saturated_of_lift_base.degreeAdd Ω F E.X
  set D : ℝ := (finrank Ω⟮E.X.x⟯ F : ℝ)
  set liftedVec := localSelection (algebraMap F K ∘ s) with hXZero
  have hsym := hI.symm (eval2 K t) liftedVec
  have hBEq : D * B (c1_2 t K E) (c1_2 t K E) = (D * B liftedVec liftedVec - 2 * E.k * (D * B (eval2 K t) liftedVec)) / 9 := by
    simp only [c1_2, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, Rat.smul_def] at hSpec ⊢
    rw [← hXZero] at hSpec ⊢
    rw [hsym] at *
    push_cast at hSpec ⊢
    rw [hff] at hSpec ⊢
    ring
  have hfX : D * B (eval2 K t) liftedVec = 3 * (2 * genus2 Ω F - 2) := by
    simp only [c1_2, map_smul, map_sub, Rat.smul_def] at hSpec
    rw [← hXZero, hff] at hSpec
    push_cast at hSpec
    linarith
  have hK : (E.X.K.indexWeight : ℝ) = 2 * genus2 Ω F - 2 := by exact_mod_cast hDegree
  have hWeightPos : 0 < (poleDivisor Ω s).indexWeight := by
    rw [hCanon2, Divisor2.degree_zsmul, hDegree]
    have : (2 : ℤ) ≤ genus2 Ω F := by exact_mod_cast hg
    nlinarith
  obtain ⟨c, hc⟩ := hSat.volume hWeightPos
  rw [hBEq, hfX]
  suffices h : 9 * C.twelveLambdaSubMeanDelta + 6 * E.k * (2 * genus2 Ω F - 2) ≤ D * B liftedVec liftedVec by linarith
  refine quadratic_coefficient_bound (la := C.la) (c := c) (g := genus2 Ω F) fun n hn => ?_
  obtain ⟨hCN, hvol⟩ := hc n
  set m : ℤ := ((3 * n : ℕ) : ℤ) with hm
  have hTwoLeM : (2 : ℤ) ≤ m := by omega
  have hM2 := (k.extension10 L Ω F t hB hg C).2.2 m hTwoLeM
  have hKFst := (k.elimination4 L Ω F t hB hg C m hTwoLeM).1
  simp only [hCX] at hM2 hKFst
  have hW : riemannRochSpace2 Ω (n • poleDivisor Ω s) = E.X.R m 0 := by
    rw [hCanon2, Frame.R, add_zero, ← natCast_zsmul, smul_smul]
    congr 1
    rw [hm]
    push_cast
    ring_nf
  have hdim := k.saturated_of_lift_base.weightData Ω F (m • E.X.K) (by
    rw [Divisor2.degree_zsmul, hDegree]
    have : (2 : ℤ) ≤ genus2 Ω F := by exact_mod_cast hg
    nlinarith)
  rw [Divisor2.degree_zsmul, hDegree, ← add_zero (m • E.X.K), ← Frame.R] at hdim
  have hd : (finrank Ω (E.X.R m 0) : ℝ) = 3 * n * (2 * genus2 Ω F - 2) + 1 - genus2 Ω F := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hdim
    push_cast at this
    rw [this, hm]
    push_cast
    ring
  have hMean3 := k.hMoment3 hB
  obtain ⟨hGrowth, hGrowthSpec⟩ := summable_inv_max_pow_mean projectiveIndex hB hMean3 (E.k * n)
  have hl : E.l.Nonempty := Finset.nonempty_iff_ne_empty.2 fun h =>
    hs0 (funext fun q => absurd q.2 (by simp [h]))
  have hml := (k.degreeSub.degree L Ω t hB F F F).map_le (C.ν m) (fun b => sectionGauge s n b.1) LinearMap.id
    (E.X.R m 0) (fun b => (max 1 (b.1 t))⁻¹ ^ (E.k * n)) hKFst (by rw [Submodule.map_id, ← hW]; exact hCN)
    (fun b => pow_pos (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_left _ _))) _) hGrowth (fun b v hWitness => by
      obtain ⟨S, M, hP⟩ := (hCase L Ω F t hB hg ρ r E η ξ hE).1 b
      have := sectionGauge_le_scaled_sup k projectiveIndex hca hB hg hE.can hl b hP hn hWitness
      show sectionGauge s n b.1 v ≤ _ * gaussSupNorm C.X m b.1 v
      rw [hCX]
      exact this)
  rw [Submodule.map_id, LinearMap.ker_id, inf_bot_eq, height_bot2 hMean3, hGrowthSpec, hM2, hd] at hml
  rw [hW] at hvol
  have hMEq : (m : ℝ) = 3 * n := by rw [hm]; push_cast; ring
  rw [hMEq] at hml
  push_cast at hml hvol ⊢
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
