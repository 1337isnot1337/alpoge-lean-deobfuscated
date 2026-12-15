/- Reading edition
Uses box estimates and bounds on rational pairs and their fixed projections to obtain a
finite place with controlled residue count and admissibility error.
-/

module

public import P.Zeta.I.IndependenceFromAdmissibleBounds
public import P.Zeta.S.SimultaneousRationalPairApproximation
public import P.Zeta.W.WeightedLocalBusemannHeightBound
public import P.Zeta.F.ForwardClosureStateRepresentation
public import P.Zeta.B.BlockEmbeddingGramBound
public import P.Zeta.U.UniformUnweightedBusemannEstimate
public import P.Zeta.I.IterationCountWithExponentialCeiling
public import P.Zeta.G.GrowthParameterArithmetic
public import P.Zeta.E.ExplicitGrowthParameterEstimates
public import P.ZeroEstimates.L.LocalExpansionHeightLemmas

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_finite_place_with_bounds : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ ∀ (h : LocalExpansionData L) (supportedSet : ℝ) (m0 : ℕ), BoxEstimates h supportedSet m0 →
    ∀ (p : Place2 L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
      1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
      (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
      (∀ i, norm2 (fixedProj (ℓ i).1) ≤ o ∧ norm2 (fixedProj (ℓ i).2) ≤ o) →
      (∀ i, norm2 (ℓ i).1 ≤ ρ / 2 ∧ norm2 (ℓ i).2 ≤ ρ / 2) →
      2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
      (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → supportedSet ≤ Real.exp E →
      ∃ U : LocalApproximationData h p ℓ A ρ o, U.s.residueCount ≤ Real.exp (E ^ c₀ * c₀) ∧ U.ApproximationErrorBounds2 (c₀ * supportedSet * ρ ^ 2 * o) := by
  classical
  obtain ⟨constTwo, hConstTwoLower, hbc⟩ := ConstantChoice.exists_uniform_busemann_bound (L := L)
  obtain ⟨c, hc, hConstantEstimate⟩ := ConstantChoice.exists_log_power_cutoff_with_exp_bound 152 (10 ^ 30 * constTwo) 69 (by norm_num) (by nlinarith)
  refine ⟨max c 300, le_trans hc (le_max_left _ _), ?_⟩
  intro h supportedSet m0 hL p ι _ ℓ A R B ρ o E hA hρ ho hOLeInvRho hwAux hpr hℓ hE hι hR hB hALeG hRhoLeG hInvOLeG hFactorLeG
  obtain ⟨K, hK, hKSpec⟩ := hConstantEstimate E hE
  set G : ℝ := Real.exp E with hGEq2
  have hSevenLeG : 7 ≤ G := ConstantChoice.seven_le_exp_of_two_le hE
  have hGPos : 0 < G := by linarith
  have hOneLeG : 1 ≤ G := by linarith
  have hHundredLeFactor : 100 ≤ supportedSet := hL.hundred
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hInvGLeO : G⁻¹ ≤ o := (inv_le_comm₀ ho hGPos).mp hInvOLeG
  have hInvRhoLeHalf : ρ⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  set r' : ℝ := 4 * G ^ 7 with hr'
  have hOneLeRPrime : 1 ≤ r' := by have : 1 ≤ G ^ 7 := one_le_pow₀ hOneLeG; linarith
  set radiusBound : ℝ := 2 * K * r' with hLProperty
  set deltaOne : ℝ := (((K : ℝ) + 1) ^ 8 * G ^ 80)⁻¹ with hδ1
  set w : ℝ := h.logPrimeWeight p with hw
  have hw0 : 0 ≤ w := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hRadiusBoundNonneg : 0 ≤ radiusBound := mul_nonneg (by positivity) (by linarith)
  have hden : 1 ≤ 1 + w * radiusBound := le_add_of_nonneg_right (mul_nonneg hw0 hRadiusBoundNonneg)
  set δ : ℝ := deltaOne / (1 + w * radiusBound) with hδ
  set κ : ℝ := (A : ℝ) * δ * r' with hκ
  have hDeltaOnePos : 0 < deltaOne := inv_pos.mpr (mul_pos (by positivity) (pow_pos hGPos 80))
  have hDeltaPos : 0 < δ := div_pos hDeltaOnePos (by linarith)
  have hDeltaLeNumerator : δ ≤ deltaOne := div_le_self hDeltaOnePos.le hden
  obtain ⟨hKappaPos, hKappaBound, hUpper, hDeltaOneLeInvG, hDeltaOneLeOne, -⟩ :=
    ConstantChoice.kappa_and_delta_bounds (K := K) hSevenLeG hA' hALeG hδ1 hDeltaPos.le hDeltaLeNumerator hκ
  have hDeltaLeO : δ ≤ o := hDeltaLeNumerator.trans (hDeltaOneLeInvG.trans hInvGLeO)
  have hDeltaLeOne : δ ≤ 1 := hDeltaLeNumerator.trans hDeltaOneLeOne
  set R₁ : ℝ := max R 1 with hROneDef2
  set nonnegB : ℝ := max B 0 with hBMax
  set R' : ℝ := supportedSet * R₁ with hRDef3
  set adjustedB : ℝ := nonnegB + R' * Real.log (2 * R' * (1 + w * radiusBound) / deltaOne) with hAuxDef5
  have hR₁ : 1 ≤ R₁ := le_max_right _ _
  have hR' : 1 ≤ R' := one_le_mul_of_one_le_of_one_le (by linarith) hR₁
  have hLogRatioNonneg : 0 ≤ Real.log (2 * R' * (1 + w * radiusBound) / deltaOne) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hDeltaOnePos]
    have h2 : 1 ≤ 2 * R' * (1 + w * radiusBound) :=
      one_le_mul_of_one_le_of_one_le (show (1 : ℝ) ≤ 2 * R' by linarith) hden
    linarith
  have hMaxTermNonneg : 0 ≤ adjustedB := by
    have : 0 ≤ nonnegB := le_max_right _ _
    exact add_nonneg this (mul_nonneg (by linarith) hLogRatioNonneg)
  obtain ⟨pointPairs, I₀, θ, hTheta, hThetaLeG, hIndexSetCond, hFrameCond⟩ : ∃ (pointPairs : ι → h.W.M.F × h.W.M.F) (I₀ : Finset CoordSlot) (θ : ℝ),
      0 < θ ∧ θ ≤ ρ ∧ θ ≤ 4 * supportedSet * o ∧ ∀ i,
        (SupportedOn I₀ (pointPairs i).1 ∧ SupportedOn I₀ (pointPairs i).2) ∧
        (h.IsRat (pointPairs i).1 R' adjustedB ∧ h.IsRat (pointPairs i).2 R' adjustedB) ∧
        (o + dist (pointPairs i).1 (ℓ i).1 ≤ θ ∧ o + dist (pointPairs i).2 (ℓ i).2 ≤ θ) ∧
        (norm2 (pointPairs i).1 ≤ ρ ∧ norm2 (pointPairs i).2 ≤ ρ) ∧
        (norm2 (fixedProj (pointPairs i).1) ≤ δ ∧ norm2 (fixedProj (pointPairs i).2) ≤ δ) := by
    have hn : ∀ x y : h.W.M.F, norm2 x ≤ dist x y + norm2 y := fun x y => dist_triangle x y 0
    have hHundredMulOLeFactorMulO : 100 * o ≤ supportedSet * o := mul_le_mul_of_nonneg_right hHundredLeFactor ho.le
    by_cases hRhoLarge : 2 * (supportedSet + 2) * o ≤ ρ
    · obtain ⟨pointPairs, I₀, hrec⟩ := exists_supported_rational_pairs hL ℓ (R := R₁) (B := nonnegB) (o := o) hR₁ hDeltaPos hDeltaLeOne
        (fun i => ⟨(hwAux i).1.mono (le_max_left _ _) (le_max_left _ _),
          (hwAux i).2.mono (le_max_left _ _) (le_max_left _ _)⟩) hpr
      have hScaledLogRatioLe : supportedSet * R₁ * Real.log (2 * R₁ / δ) ≤ R' * Real.log (2 * R' * (1 + w * radiusBound) / deltaOne) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply Real.log_le_log (div_pos (by linarith) hDeltaPos)
        rw [hδ, div_div_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hDeltaOnePos.le
        have : R₁ ≤ R' := le_mul_of_one_le_left (by linarith) (by linarith)
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      refine ⟨pointPairs, I₀, (supportedSet + 2) * o, mul_pos (by linarith only [hHundredLeFactor]) ho, by linarith only [hRhoLarge, hHundredMulOLeFactorMulO, ho],
        by linarith only [hHundredMulOLeFactorMulO, ho], fun i => ?_⟩
      obtain ⟨hlv, ⟨hr1, hRSecond⟩, ⟨hDistFirst, hDistLe⟩, ⟨hp1, hp2⟩⟩ := hrec i
      have hB1 : nonnegB + supportedSet * R₁ * Real.log (2 * R₁ / δ) ≤ adjustedB := by rw [hAuxDef5]; linarith only [hScaledLogRatioLe]
      have hFactorMulROneLeRPrime : supportedSet * R₁ ≤ R' := le_of_eq hRDef3.symm
      refine ⟨hlv, ⟨hr1.mono hFactorMulROneLeRPrime hB1, hRSecond.mono hFactorMulROneLeRPrime hB1⟩,
        ⟨by linarith only [hDistFirst, hDeltaLeO], by linarith only [hDistLe, hDeltaLeO]⟩, ⟨?_, ?_⟩, ⟨hp1, hp2⟩⟩
      · have := hn (pointPairs i).1 (ℓ i).1
        linarith only [this, hDistFirst, (hℓ i).1, hDeltaLeO, hRhoLarge, ho, hHundredMulOLeFactorMulO]
      · have := hn (pointPairs i).2 (ℓ i).2
        linarith only [this, hDistLe, (hℓ i).2, hDeltaLeO, hRhoLarge, ho, hHundredMulOLeFactorMulO]
    · push_neg at hRhoLarge
      have h0 : h.IsRat (0 : h.W.M.F) R' adjustedB := Ext.IsRat.topPath.mono (by linarith only [hR']) hMaxTermNonneg
      have hZeroSupportedOnEmpty : SupportedOn (∅ : Finset CoordSlot) (0 : h.W.M.F) := fun g _ _ _ => h.W.actOn_zero g
      have hOLeHalfRho : o ≤ ρ / 2 := by
        have : ρ⁻¹ ≤ ρ / 2 := by linarith only [hInvRhoLeHalf, hρ]
        linarith only [this, hOLeInvRho]
      refine ⟨fun _ => (0, 0), ∅, o + ρ / 2, by linarith only [ho, hρ], by linarith only [hOLeHalfRho],
        by linarith only [hRhoLarge, hHundredMulOLeFactorMulO, ho], fun i => ?_⟩
      have hd : ∀ y : h.W.M.F, dist 0 y = norm2 y := fun y => dist_comm 0 y
      refine ⟨⟨hZeroSupportedOnEmpty, hZeroSupportedOnEmpty⟩, ⟨h0, h0⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simp only [hd]; linarith only [(hℓ i).1]
      · simp only [hd]; linarith only [(hℓ i).2]
      · simp only [normOf_zero]; linarith only [hρ]
      · simp only [normOf_zero]; linarith only [hρ]
      · rw [ConstantChoice.normFromZero_fixedProj_zero]; exact hDeltaPos.le
      · rw [ConstantChoice.normFromZero_fixedProj_zero]; exact hDeltaPos.le
  have hFrameFirst := fun i => (hFrameCond i).1
  have hFrameSecond := fun i => (hFrameCond i).2.1
  have hFrameThird := fun i => (hFrameCond i).2.2.1
  have hnm := fun i => (hFrameCond i).2.2.2.1
  have hp0 := fun i => (hFrameCond i).2.2.2.2
  set φ := (permutingSymmetry h.toExt).φ with hφ
  obtain ⟨g, hg⟩ := (permutingSymmetry h.toExt).spec I₀
  have hφ1 : ∀ i, φ (pointPairs i).1 = g • (pointPairs i).1 := fun i => hg _ (hFrameFirst i).1
  have hφ2 : ∀ i, φ (pointPairs i).2 = g • (pointPairs i).2 := fun i => hg _ (hFrameFirst i).2
  have hgn : ∀ x : h.W.M.F, norm2 (g • x) = norm2 x := fun x => by
    have h1 := _root_.dist_smul g x (0 : h.W.M.F)
    have h2 : g • (0 : h.W.M.F) = 0 := h.W.actOn_zero g
    rw [h2] at h1
    exact h1
  have hc1 : ∀ i, HasZeroFirstMoment (φ (pointPairs i).1) := fun i => by rw [hφ1]; exact ((hFrameSecond i).1.modularAction g).mean
  have hSecondMean : ∀ i, HasZeroFirstMoment (φ (pointPairs i).2) := fun i => by rw [hφ2]; exact ((hFrameSecond i).2.modularAction g).mean
  have hn1 : ∀ i, norm2 (φ (pointPairs i).1) ≤ ρ := fun i => by rw [hφ1, hgn]; exact (hnm i).1
  have hn2 : ∀ i, norm2 (φ (pointPairs i).2) ≤ ρ := fun i => by rw [hφ2, hgn]; exact (hnm i).2
  have hb2 : ∀ i, IsBoundedStep2 (A • φ (pointPairs i).2) := fun i => by
    rw [hφ2]; exact ⟨A * R', ((hFrameSecond i).2.modularAction g).range.smul A⟩
  set Y : Finset h.W.M.F := (Finset.univ.image fun i => φ (pointPairs i).1) ∪
    (Finset.univ.image fun i => A • φ (pointPairs i).2) ∪ {0} with hYDef
  set pairSet : Finset (h.W.M.F × h.W.M.F) :=
    (Finset.univ.image fun i => (φ (pointPairs i).1, A • φ (pointPairs i).2)) ∪
      (Finset.univ.image fun i => (φ (pointPairs i).1, (0 : h.W.M.F))) with hRewriteEq3
  have hYMemCases : ∀ y ∈ Y, (∃ i, y = φ (pointPairs i).1) ∨ (∃ i, y = A • φ (pointPairs i).2) ∨ y = 0 := by
    intro y hy
    rw [hYDef] at hy
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hy
    rcases hy with (⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr rfl)
  have hPairSetMemCases : ∀ q ∈ pairSet, ∃ i, q = (φ (pointPairs i).1, A • φ (pointPairs i).2) ∨ q = (φ (pointPairs i).1, 0) := by
    intro q hq
    rw [hRewriteEq3] at hq
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
  have hFirstMemY : ∀ i, φ (pointPairs i).1 ∈ Y := fun i => by
    rw [hYDef]
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => φ (pointPairs i).1) (Finset.mem_univ i)))
  have hScaledSecondMemY : ∀ i, A • φ (pointPairs i).2 ∈ Y := fun i => by
    rw [hYDef]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => A • φ (pointPairs i).2) (Finset.mem_univ i)))
  have hZeroMemY : (0 : h.W.M.F) ∈ Y := by
    rw [hYDef]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have hP1 : ∀ i, (φ (pointPairs i).1, A • φ (pointPairs i).2) ∈ pairSet := fun i => by
    rw [hRewriteEq3]
    exact Finset.mem_union_left _
      (Finset.mem_image_of_mem (fun i => (φ (pointPairs i).1, A • φ (pointPairs i).2)) (Finset.mem_univ i))
  have hP2 : ∀ i, (φ (pointPairs i).1, (0 : h.W.M.F)) ∈ pairSet := fun i => by
    rw [hRewriteEq3]
    exact Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun i => (φ (pointPairs i).1, (0 : h.W.M.F))) (Finset.mem_univ i))
  have hCardYLeFourG : (Y.card : ℝ) ≤ 4 * G := by
    have h1 : Y.card ≤ Fintype.card ι + Fintype.card ι + 1 := by
      rw [hYDef]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le.trans Finset.card_univ.le)
          (Finset.card_image_le.trans Finset.card_univ.le))) (Finset.card_singleton _).le)
    have h2 : (Y.card : ℝ) ≤ Fintype.card ι + Fintype.card ι + 1 := by exact_mod_cast h1
    linarith only [h2, hι, hOneLeG]
  have hPc : (pairSet.card : ℝ) ≤ 4 * G := by
    have h1 : pairSet.card ≤ Fintype.card ι + Fintype.card ι := by
      rw [hRewriteEq3]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add
        (Finset.card_image_le.trans Finset.card_univ.le) (Finset.card_image_le.trans Finset.card_univ.le))
    have h2 : (pairSet.card : ℝ) ≤ Fintype.card ι + Fintype.card ι := by exact_mod_cast h1
    linarith only [h2, hι, hOneLeG]
  have hGLeSq : G ≤ G ^ 2 := le_self_pow₀ hOneLeG (by norm_num)
  have hAMulRhoLeGSq : (A : ℝ) * ρ ≤ G ^ 2 := by
    rw [pow_two]; exact mul_le_mul hALeG hRhoLeG (by linarith only [hρ]) hGPos.le
  have hYSqBound : IsBoundedTestFamily Y pairSet (2 * G ^ 2) := by
    refine ⟨fun y hy => ?_, fun q hq => ?_⟩
    · rcases hYMemCases y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · exact ⟨hc1 i, by linarith only [hn1 i, hRhoLeG, hGLeSq, hGPos]⟩
      · refine ⟨BusemannSystem.isCentered_smul (hSecondMean i) A, ?_⟩
        rw [normOf_smul]
        have := mul_le_mul_of_nonneg_left (hn2 i) A.coe_nonneg
        linarith only [this, hAMulRhoLeGSq, hGLeSq, hGPos]
      · exact ⟨Filtration2.first_moment_eq_zero2, by rw [normOf_zero]; positivity⟩
    · obtain ⟨i, rfl | rfl⟩ := hPairSetMemCases q hq
      · exact ⟨hFirstMemY i, hScaledSecondMemY i, hb2 i⟩
      · exact ⟨hFirstMemY i, hZeroMemY, ⟨0, (Ext.IsRat.topPath (h := h.toExt)).range⟩⟩
  have hadm : AdmissibleSteps Y r' κ (admissibleLocalDirections h.toExt r') := by
    intro z hz
    obtain ⟨zWitness, hzb, hzBound, J, hJBound, hzJ⟩ := hz
    refine ⟨zWitness, hzb, hzBound, fun y hy => ?_⟩
    have hNormZNonneg : 0 ≤ norm2 z := normOf_nonneg z
    have hip : ∀ x : h.W.M.F, SupportedOn I₀ x → norm2 (fixedProj x) ≤ δ → |pairing2 (φ x) z| ≤ δ * r' :=
      fun x hx hpx => (ConstantChoice.abs_gram_blockEmbedding_le h.toExt hx hJBound hzJ).trans
        (mul_le_mul hpx hzBound hNormZNonneg hDeltaPos.le)
    have hκ' : δ * r' ≤ κ := by
      rw [hκ, mul_assoc]
      exact le_mul_of_one_le_left (mul_nonneg hDeltaPos.le (by linarith only [hOneLeRPrime])) hA'
    rcases hYMemCases y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact (hip _ (hFrameFirst i).1 (hp0 i).1).trans hκ'
    · rw [inner_smul_left2, abs_mul, abs_of_nonneg A.coe_nonneg, hκ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hip _ (hFrameFirst i).2 (hp0 i).2) A.coe_nonneg
    · rw [gram_zero_left4, abs_zero]; exact hKappaPos
  set H₀ : ℝ := 10 ^ 4 * constTwo * G ^ 6 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 with hHeightLe24
  set H : ℝ := 10 ^ 4 * constTwo * G ^ 7 * (1 + Real.log ((K : ℝ) + 1)) ^ 2 with hHDef
  have hScaledConstNonneg : 0 ≤ 10 ^ 4 * constTwo := mul_nonneg (by norm_num) (by linarith only [hConstTwoLower])
  have hHZeroNonneg : 0 ≤ H₀ := mul_nonneg (mul_nonneg hScaledConstNonneg (pow_nonneg hGPos.le 6)) (sq_nonneg _)
  have hHZeroLeH : H₀ ≤ H :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeG (by norm_num)) hScaledConstNonneg)
      (sq_nonneg _)
  have hHNonneg : 0 ≤ H := hHZeroNonneg.trans hHZeroLeH
  have hAMulHZeroLeH : (A : ℝ) * H₀ ≤ H := by
    have h1 : G * H₀ = H := by rw [hHeightLe24, hHDef]; ring
    rw [← h1]; exact mul_le_mul_of_nonneg_right hALeG hHZeroNonneg
  have hRPrimeLeGSq : R' ≤ G ^ 2 := by
    rw [hRDef3, pow_two]; exact mul_le_mul hFactorLeG (max_le hR hOneLeG) (by linarith only [hR₁]) hGPos.le
  have hMaxBZeroNonneg : (0 : ℝ) ≤ nonnegB := le_max_right B 0
  have hMaxBLeG : nonnegB ≤ G := max_le hB hGPos.le
  have hStateRatEstimate : ∀ s : SumProductState h p, s.residueCount ≤ radiusBound → ∀ x : h.W.M.F, h.IsRat x R' adjustedB → norm2 (fixedProj x) ≤ δ →
      (h.stageFactor p).b (φ x) s.point2 ≤ H₀ := by
    intro s hs x hx hpx
    have hScaledProjNormLeDeltaOne : norm2 (fixedProj x) * (1 + w * radiusBound) ≤ deltaOne := by
      rw [hδ, le_div_iff₀ (by linarith only [hden])] at hpx; exact hpx
    have h1 := hbc h supportedSet m0 hL p s x R' nonnegB radiusBound deltaOne hR' hDeltaOnePos hDeltaOneLeOne hs hx hScaledProjNormLeDeltaOne
    rw [max_eq_left hMaxBZeroNonneg] at h1
    exact h1.trans (ConstantChoice.log_height_term_le_growth hGEq2.symm hE hConstTwoLower (by linarith only [hHundredLeFactor]) hFactorLeG hR' hRPrimeLeGSq hMaxBZeroNonneg hMaxBLeG)
  have hRPrimeNonneg : 0 ≤ r' := by linarith only [hOneLeRPrime]
  have hbound : ∀ n ∈ (IntegralModelData.rayGeometry (h.matrixBlock p)).reachableWithin (admissibleLocalDirections h.toExt r') ImportedChain.o (2 * K),
      ∀ y ∈ Y, (IntegralModelData.rayGeometry (h.matrixBlock p)).b y n ≤ H := by
    intro n hn y hy
    obtain ⟨s, hsn, -, hDegreeSplit2, -⟩ := SumProductState.exists_state_of_mem_forwardClosure hRPrimeNonneg (fun z hz => hz) hn
    subst hsn
    have hsL : s.residueCount ≤ radiusBound := by
      have : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
      rw [this] at hDegreeSplit2; exact hDegreeSplit2
    have hvol : s.point2 ∈ zeroVolumePoints (h.matrixBlock p) := s.point_to_model_spec.1
    show (h.matrixBlock p).stageFactor.b y s.point2 ≤ H
    rcases hYMemCases y hy with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · exact (hStateRatEstimate s hsL _ (hFrameSecond i).1 (hp0 i).1).trans hHZeroLeH
    · rw [busemann_smul hvol A (hSecondMean i)]
      exact (mul_le_mul_of_nonneg_left (hStateRatEstimate s hsL _ (hFrameSecond i).2 (hp0 i).2) A.coe_nonneg).trans hAMulHZeroLeH
    · rw [busemann_zero hvol]; exact hHNonneg
  have hBZeroOnY : ∀ y ∈ Y, (IntegralModelData.rayGeometry (h.matrixBlock p)).b y ImportedChain.o = 0 :=
    fun y _ => IndexSet.busemann_origin (v := (h.matrixBlock p).stageFactor) y
  obtain ⟨hKFirstBound, hXUpper⟩ := ConstantChoice.iteration_base_nonneg_le (K := K) hSevenLeG hConstTwoLower hHDef
  have hK2 : (152 : ℝ) * (4 * G * (H + 1) * (2 * G ^ 2) * (4 * G ^ 7) / (10 ^ 6 * G ^ 13)⁻¹ ^ 4) ^
      (152 : ℝ) ≤ K :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hKFirstBound hXUpper (by norm_num)) (by norm_num)).trans hK
  have hK1 := ConstantChoice.iteration_mul_fourthRoot_le_one hKFirstBound hKappaPos hKappaBound hK2
  have hOneLeGSq : 1 ≤ G ^ 2 := one_le_pow₀ hOneLeG
  have hε0 : 0 < (100 * G ^ 3)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) (pow_pos hGPos 3))
  have hInvHundredGCubeLeOne : (100 * G ^ 3)⁻¹ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    have := one_le_pow₀ (n := 3) hOneLeG
    linarith only [this]
  have he0 : 0 < (10 ^ 6 * G ^ 13)⁻¹ ^ 4 := pow_pos (inv_pos.mpr (mul_pos (by norm_num) (pow_pos hGPos 13))) 4
  obtain ⟨Λ, hΛ, hst⟩ := BusemannSystem.exists_stable_point_in_closure (IntegralModelData.rayGeometry (h.matrixBlock p)) ImportedChain.o Y pairSet
    (admissibleLocalDirections h.toExt r') (4 * G) (2 * G ^ 2) r' H (100 * G ^ 3)⁻¹ ((10 ^ 6 * G ^ 13)⁻¹ ^ 4) κ K
    origin_mem_ray_domain hYSqBound hCardYLeFourG hPc hadm hbound hBZeroOnY (by linarith only [hOneLeG]) (by linarith only [hOneLeGSq])
    hOneLeRPrime hHNonneg hε0 hInvHundredGCubeLeOne he0 (ConstantChoice.power_bound hSevenLeG) hKappaPos hK1 hK2
  obtain ⟨s, hStateCond, -, hDegreeSplit2, -⟩ := SumProductState.exists_state_of_mem_forwardClosure hRPrimeNonneg (fun z hz => hz) hΛ
  have hsL : s.residueCount ≤ radiusBound := by
    have : ((2 * K : ℕ) : ℝ) = 2 * (K : ℝ) := by push_cast; ring
    rw [this] at hDegreeSplit2; exact hDegreeSplit2
  have hRhoAddThetaLeTwoG : ρ + θ ≤ 2 * G := by linarith only [hThetaLeG, hRhoLeG]
  have hGSqLeGSeventh : G ^ 2 ≤ G ^ 7 := pow_le_pow_right₀ hOneLeG (by norm_num)
  refine ⟨{
      pointPairs := pointPairs, I₀ := I₀, supported3 := hFrameFirst, θ := θ, hThetaPos2 := hTheta, controlled_approx_of_same_point := hFrameThird, norm_le := hnm,
      s := s, Y := Y, pairConsistencyIndicator := pairSet, mem := fun i => ⟨hFirstMemY i, hScaledSecondMemY i, hP1 i, hP2 i⟩,
      e := (10 ^ 6 * G ^ 13)⁻¹ ^ 4, ε := (100 * G ^ 3)⁻¹, κ := κ, r := 2 * G ^ 2, r' := r',
      t := ⟨G ^ 6, by positivity⟩, covers3 := hYSqBound, adm := hadm,
      bounded_images_form_sublattice := by rw [hStateCond]; exact hst, kappa_nonneg2 := hKappaPos, power_bound := ?_, t_pos := ?_, scaled_radius_le := ?_,
      one_le_A := hA, radius_le := ?_, one_le := hOneLeRPrime
    }, ?_, ?_⟩
  · refine hUpper.trans (pow_le_one₀ (inv_nonneg.mpr (by positivity)) (inv_le_one_of_one_le₀ ?_))
    have := one_le_pow₀ (n := 9) hOneLeG
    linarith only [this]
  · exact NNReal.coe_pos.mp (pow_pos hGPos 6)
  · show G ^ 6 * (ρ + θ) ≤ r'
    have h1 := mul_le_mul_of_nonneg_left hRhoAddThetaLeTwoG (pow_nonneg hGPos.le 6)
    have h2 : G ^ 6 * (2 * G) = 2 * G ^ 7 := by ring
    have h3 : 0 ≤ G ^ 7 := pow_nonneg hGPos.le 7
    rw [hr']; linarith only [h1, h2, h3]
  · have h1 := mul_le_mul hALeG hRhoAddThetaLeTwoG (by linarith only [hTheta, hρ]) hGPos.le
    have h2 : G * (2 * G) = 2 * G ^ 2 := by ring
    have h3 : 0 ≤ G ^ 7 := pow_nonneg hGPos.le 7
    rw [hr']; linarith only [h1, h2, hGSqLeGSeventh, h3]
  · exact ConstantChoice.le_exp_rpow_of_scaled_bound hGEq2.symm hE hConstTwoLower hc (le_max_left _ _) hsL hKSpec
  · obtain ⟨hScaledNOneLeKZeroMulTwoPowT, hAMulNOneLeTagCapacity, hFirstIndexCardLeTwoPowT, hFirstCostLeSize, hFirstSizeLeTwoPowT, hFirstBound⟩ := ConstantChoice.growth_parameter_constraints (c := max c 300) hSevenLeG hA' hALeG hρ hRhoLeG ho hInvGLeO hOLeInvRho
      hHundredLeFactor hTheta hThetaLeG hIndexSetCond he0.le hKappaPos hUpper (le_max_right _ _)
    exact ⟨hScaledNOneLeKZeroMulTwoPowT, hAMulNOneLeTagCapacity, hFirstIndexCardLeTwoPowT, hFirstCostLeSize, hFirstSizeLeTwoPowT, hFirstBound⟩

end ZetaTheory.ScalarExtensionEquiv
