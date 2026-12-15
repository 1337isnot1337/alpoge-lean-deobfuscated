/- Reading edition
Combines algebraic size bounds for logarithmic Jacobian determinants with local volume
estimates and a logarithmic inequality derived from a product identity.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.L.LocalVolumeComparisonAtRationalPlaces
public import P.Arithmetic.L.LocalPointEvaluationArithmetic
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open StatementData Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7.stages2 ArithmeticCore.V.TensorValuationExtension
open ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound.Local2 (place_norm_nonneg prime_le_place_norm_of_one_lt placeAbsoluteValue place_absolute_value_apply)
open ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly (mem_and_val_mul val_pow2)

private theorem bounded_mono60 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono60 h hb, hz⟩

private theorem size_mono23 {X : GaussianRayAgreement} {g g' : ℕ} (h : g ≤ g') (hX : X.Size2 g) : X.Size2 g' where
  indep := hX.indep
  base := hX.base
  top := hX.top
  card_le := hX.card_le.trans h
  size := ⟨fun j => alg_of_size_mono2 h (hX.size.1 j), fun l => alg_of_size_mono2 h (hX.size.2.1 l),
    fun i => alg_of_size_mono2 h (hX.size.2.2 i)⟩

private theorem bounded_independent_derivations_mono {X : GaussianRayAgreement} {g g' : ℕ} {κ : Type} {u : κ → Derivation ℚ X.K X.K}
    (h : g ≤ g') (hu : X.IndependentVerticalDerivations g u) : X.IndependentVerticalDerivations g' u :=
  ⟨hu.1, hu.2.1, fun a i => alg_of_size_mono2 h (hu.2.2 a i)⟩

private theorem ht_rat_nonneg5 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem admissible_mono6 {X : GaussianRayAgreement} {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.Admissible4 g e J) : X.Admissible4 g' e' J := by
  obtain ⟨hS, hT, hJBound, hXRest⟩ := hX
  have hJNonneg : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJBound.1
  have hg' : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have heBound2 : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨size_mono23 hg hS, ⟨fun l => ?_, fun i => ?_⟩, ⟨?_, fun k => ?_⟩,
    fun f hf => hXRest f (alg_of_size_mono2 he hf)⟩
  · exact (hT.1 l).trans (mul_le_mul_of_nonneg_right hg' hJNonneg)
  · exact (hT.2 i).trans (mul_le_mul_of_nonneg_right hg' hJNonneg)
  · exact le_trans heBound2 hJBound.1
  · exact le_trans (mul_le_mul_of_nonneg_right heBound2 (ht_rat_nonneg5 _)) (hJBound.2 k)

private def independentParameterFieldOfSize3 (X : GaussianRayAgreement) {g : ℕ} (hX : X.Size2 g) : IndependentParameterField where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX.indep

private theorem alg_of_size_log_jacobian3 {G : ℕ → ℕ} (hG : Good G) (additionLawsExistIff : Size2.BoxEstimates G) (shiftDerivation : BoundedDerivationFacts G)
    {X : GaussianRayAgreement} {g n : ℕ} (hX : X.Size2 g) (u : Fin n → Derivation ℚ X.K X.K) (hu : X.IndependentVerticalDerivations g u)
    (f : Fin n → X.K) (hn : n ≤ g) (hf : ∀ i, AlgOfSize2 g X.y (f i)) :
    AlgOfSize2 (G (G (G g))) X.y (logJacobianDet u f) := by
  obtain ⟨-, hShiftMid, -⟩ := shiftDerivation X g (Fin n) u hX hu
  have hmul := additionLawsExistIff.1 (independentParameterFieldOfSize3 X hX)
  have hentry : ∀ a i, AlgOfSize2 (G (G g)) X.y (u a (f i) / f i) := by
    intro a i
    have h1 : AlgOfSize2 (G g) X.y (u a (f i)) := hShiftMid a (f i) (hf i)
    have h2 : AlgOfSize2 (G g) X.y (f i)⁻¹ := (hmul g (f i) (f i) (hf i) (hf i)).2.2.2.1
    rw [div_eq_mul_inv]
    exact (hmul (G g) (u a (f i)) (f i)⁻¹ h1 h2).2.1
  have hcard : Fintype.card (Fin n) ≤ G (G g) := by
    rw [Fintype.card_fin]
    exact hn.trans (hG.le_growth_iterate 2 g)
  exact (additionLawsExistIff.2.1 (independentParameterFieldOfSize3 X hX) (G (G g)) (Fin n)).2 (Matrix.of fun a i => u a (f i) / f i) hcard
    fun a i => hentry a i

private theorem represents_with_opposite_mono3 {X : GaussianRayAgreement} {g g' : ℕ} {Φ : Finset X.K} (h : g ≤ g')
    (hΦ : X.RepresentsWithOpposite g Φ) :
    X.RepresentsWithOpposite g' Φ :=
  ⟨⟨hΦ.1.1.trans h, fun x hx => alg_of_size_mono2 h (hΦ.1.2 x hx)⟩, hΦ.2.1, hΦ.2.2⟩

private theorem bounded_independent_coordinate_derivs {G : ℕ → ℕ} (additionLawsExistIff : Size2.BoxEstimates G) (X : GaussianRayAgreement) {g : ℕ} (hX : X.Size2 g) :
    X.IndependentVerticalDerivations (G g) X.D := by
  refine ⟨X.vertical, ?_, fun a i => ?_⟩
  · rw [linearIndependent_iff']
    intro s c hc j hj
    have key : ∀ u : Finset (Fin X.s),
        (∑ i ∈ u, c i • X.D i) (X.T j) = ∑ i ∈ u, c i * X.D i (X.T j) := by
      intro u
      refine Finset.induction_on u (by simp) ?_
      intro a u ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih,
        Derivation.smul_apply, smul_eq_mul]
    have h := key s
    rw [hc, Finset.sum_eq_single j] at h
    · simpa [X.dual] using h.symm
    · intro i _ hij
      simp [X.dual, hij]
    · intro hjs
      exact absurd hj hjs
  · have hT := hX.size.2.2 i
    have hc := (additionLawsExistIff.1 (independentParameterFieldOfSize3 X hX) g (X.T i) (X.T i) hT hT).2.2.2.2.2
    rw [X.dual]
    split_ifs
    · have h1 := hc 1 (by simpa using Nat.one_le_two_pow)
      simp only [Int.cast_one] at h1
      exact h1
    · have h0 := hc 0 (by simp)
      simp only [Int.cast_zero] at h0
      exact h0

private theorem mem_and_ne_zero_of_place_norm_pos {K : Type} [Field K] {z : RationalPoint2 K ℚ} {w : Option Nat.Primes}
    {x : K} (hx : 0 < placeNorm w (z.val x)) : x ∈ z.A ∧ x ≠ 0 := by
  have h0 : placeNorm w (0 : ℚ) = 0 := by
    rw [← place_absolute_value_apply]
    exact map_zero _
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_eq_zero_of_not_mem z h, h0] at hx
    exact lt_irrefl 0 hx
  · rintro rfl
    rw [ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_zero2 z, h0] at hx
    exact lt_irrefl 0 hx

private theorem log_product_le_of_factor_bound {coef2 slack5 gap a scaleK c denom15 : ℝ} (hc : coef2 = c) (hcpos : 0 < c) (hΔ : 0 < gap)
    (hd : 0 < denom15) (ha : 0 ≤ a) (hb : 0 ≤ scaleK) (hR : a * scaleK = gap * c * denom15) (hle : scaleK ≤ slack5) :
    Real.log coef2 + Real.log gap ≤ Real.log slack5 + Real.log a - Real.log denom15 := by
  subst hc
  have hpos : 0 < a * scaleK := by rw [hR]; positivity
  have ha' : 0 < a := lt_of_le_of_ne ha fun h => by
    rw [← h, zero_mul] at hpos; exact lt_irrefl 0 hpos
  have hb' : 0 < scaleK := lt_of_le_of_ne hb fun h => by
    rw [← h, mul_zero] at hpos; exact lt_irrefl 0 hpos
  have h1 := congrArg Real.log hR
  rw [Real.log_mul ha'.ne' hb'.ne', Real.log_mul (by positivity) hd.ne',
    Real.log_mul hΔ.ne' hcpos.ne'] at h1
  have h2 := Real.log_le_log hb' hle
  linarith

theorem volume_bound_of_log_jacobian_split : LocalVolumeComparisonStep := by
  classical
  intro G G' hGG' additionLawsExistIff values shiftDerivation volume hProjInverseRel split hExistsRelResidue X E Φ b r g t D v J hStageBound hΦ hSumBound ht
    hKSize hD hDerivations2 hVBound7 hvt
  have hG : Good G := hGG'.1
  have hle : ∀ k ≤ 99, G^[k] g ≤ G' g := fun k hk => (hG.iterate_growth_le_tower hk le_rfl).trans (hGG'.2 g)
  have hX : X.Size2 g := hStageBound.1
  have hgLeG : g ≤ G g := hG.le_growth_iterate 1 g
  have hg2 : g ≤ G (G g) := hG.le_growth_iterate 2 g
  have hIterStage : X.Admissible4 (G g) (G (G g)) J := admissible_mono6 hgLeG (hle 2 (by norm_num)) hStageBound
  have hs : X.s ≤ g := (Nat.le_add_left _ _).trans hX.card_le
  have hb : b ≤ g := by omega
  have hr : r ≤ g := by omega
  obtain ⟨Δ, hΔ, hDeltaSize, hsplit⟩ := split X b r g t D v hX hSumBound hD hDerivations2 hVBound7 hvt
  have hValDeltaNe : X.z.val Δ ≠ 0 := ((values X (G g) J).2 hIterStage Δ hDeltaSize).1 hΔ
  refine ⟨X.z.val Δ, hValDeltaNe, fun w => ?_⟩
  have hPhiStage : X.RepresentsWithOpposite (G g) Φ := represents_with_opposite_mono3 hgLeG hΦ
  obtain ⟨hVolX, -⟩ := volume X E Φ (G g) (Fin X.s) X.D J hIterStage hPhiStage (bounded_independent_coordinate_derivs additionLawsExistIff X hX)
  obtain ⟨hVolFirst, ⟨f, hf, hfne, hDeg⟩, -⟩ := hVolX w
  obtain ⟨hVolR, -⟩ := volume X E Φ (G g) (Fin r) v J hIterStage hPhiStage (bounded_independent_derivations_mono hgLeG hVBound7)
  obtain ⟨-, -, hVolThird⟩ := hVolR w
  have hFSize : ∀ k, AlgOfSize2 g X.y (f k) := fun k => hΦ.1.2 _ (hf k).1
  obtain ⟨D', hDPrimeSpec, hDerivSpec⟩ := (hProjInverseRel X g hX).1 f hFSize hfne
  obtain ⟨τ, B, hτ, hRelation, hResidueNonzero⟩ := hExistsRelResidue X (G g) b J f D' t hIterStage hDPrimeSpec hDerivSpec
    (fun i => alg_of_size_mono2 hgLeG (hFSize i)) ht (fun k => alg_of_size_mono2 hgLeG (hKSize k)) w
  have hTwoLe10 : 2 ≤ G (G g) := by have := hG.add_two_le_growth (G g); omega
  have hGGPos : (0 : ℝ) < G (G g) := by exact_mod_cast (show 0 < G (G g) by omega)
  have hNormDetPos : 0 < placeNorm w (X.z.val (logJacobianDet (D' ∘ B) τ)) := by
    rcases (place_norm_nonneg w (X.z.val (logJacobianDet (D' ∘ B) τ))).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hRelation
      norm_num at hRelation
  have hdmem := mem_and_ne_zero_of_place_norm_pos hNormDetPos
  have hcpos : 0 < placeNorm w (X.z.val (logJacobianDet X.D f)) := hDeg ▸ hVolFirst
  have hFromCpos := mem_and_ne_zero_of_place_norm_pos hcpos
  have hBInj : Function.Injective B := by
    intro a a' hBEq
    by_contra hNonzero
    apply hdmem.2
    unfold logJacobianDet
    exact Matrix.det_zero_of_row_eq hNonzero
      (funext fun k => by simp only [Matrix.of_apply, Function.comp_apply, hBEq])
  obtain ⟨B', hB'⟩ := hsplit f D' hDPrimeSpec B hBInj
  have hBTau := hB' τ (fun a => (hτ a).1)
  have hDetNe : logJacobianDet D τ ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_pow two_ne_zero] at hBTau
    exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hΔ hfne) hdmem.2) hBTau.symm
  have hDTauSize : AlgOfSize2 (G (G (G (G (G g))))) X.y (logJacobianDet D τ) :=
    alg_of_size_log_jacobian3 hG additionLawsExistIff shiftDerivation (size_mono23 hg2 hX) D (bounded_independent_derivations_mono hg2 hDerivations2) τ (hb.trans hg2)
      fun k => (hτ k).2
  have hVFSize : AlgOfSize2 (G (G (G g))) X.y (logJacobianDet v (f ∘ B')) :=
    alg_of_size_log_jacobian3 hG additionLawsExistIff shiftDerivation hX v hVBound7 (f ∘ B') hr fun k => hFSize (B' k)
  have hDetMem : logJacobianDet D τ ∈ X.z.A := hStageBound.2.2.2 _ (alg_of_size_mono2 (hle 5 (by norm_num)) hDTauSize)
  have hDetVMem : logJacobianDet v (f ∘ B') ∈ X.z.A :=
    hStageBound.2.2.2 _ (alg_of_size_mono2 (hle 3 (by norm_num)) hVFSize)
  have hDeltaMem : Δ ∈ X.z.A := hStageBound.2.2.2 _ (alg_of_size_mono2 (hle 1 (by norm_num)) hDeltaSize)
  have hValEq := congrArg X.z.val hBTau
  have hProdMem := X.z.A.mul_mem hDeltaMem hFromCpos.1
  rw [val_pow2 X.z (X.z.A.mul_mem hDetMem hDetVMem), val_pow2 X.z (X.z.A.mul_mem hProdMem hdmem.1),
    mem_and_val_mul X.z hDetMem hDetVMem, mem_and_val_mul X.z hProdMem hdmem.1, mem_and_val_mul X.z hDeltaMem hFromCpos.1] at hValEq
  have hR := congrArg (placeAbsoluteValue w) hValEq
  simp only [map_pow, map_mul, place_absolute_value_apply] at hR
  have hR' := (sq_eq_sq₀ (mul_nonneg (place_norm_nonneg _ _) (place_norm_nonneg _ _))
    (mul_nonneg (mul_nonneg (place_norm_nonneg _ _) (place_norm_nonneg _ _)) (place_norm_nonneg _ _))).1 hR
  have hNormDeltaPos : 0 < placeNorm w (X.z.val Δ) := by simpa using (placeAbsoluteValue w).pos hValDeltaNe
  have hNormBound := log_product_le_of_factor_bound hDeg hcpos hNormDeltaPos hNormDetPos (place_norm_nonneg _ _) (place_norm_nonneg _ _) hR'
    (hVolThird (f ∘ B') fun k => hf (B' k))
  refine ⟨τ, hDetNe, fun k => ⟨(hτ k).1, alg_of_size_mono2 (hle 2 (by norm_num)) (hτ k).2⟩, ?_⟩
  have hNegLogNormLe : -Real.log (placeNorm w (X.z.val (logJacobianDet (D' ∘ B) τ))) ≤ Real.log (G (G g) : ℝ) := by
    have h := Real.log_nonneg hRelation
    rw [Real.log_mul hGGPos.ne' hNormDetPos.ne'] at h
    linarith
  have hLogGG : Real.log (G (G g) : ℝ) ≤ G (G g) :=
    (Real.log_le_sub_one_of_pos hGGPos).trans (by linarith)
  have hSumLe28 : (G (G g) : ℝ) + G (G g) ≤ G' g := by
    exact_mod_cast (hG.val_add_le (i := 2) (b := g) le_rfl le_rfl).trans (hle 3 (by norm_num))
  unfold placeJacobianDefect
  rcases w with _ | q
  · simp only [Option.elim]
    linarith
  · simp only [Option.elim]
    have hLogQNonneg : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have hI : (if ∃ k, placeNorm (some q) (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0) ≤
        Real.log (q : ℕ) := by
      split_ifs <;> linarith
    have hLogTermNonneg : 0 ≤ (if q ∈ E then Real.log (q : ℕ) else 0) := by split_ifs <;> linarith
    have hIndTermNonneg : 0 ≤ (if (q : ℕ) ≤ G' g then (G' g : ℝ) else 0) := by split_ifs <;> positivity
    by_cases hqs : (q : ℕ) ≤ G (G g)
    · simp only [hqs.trans (hle 2 (by norm_num)), ↓reduceIte]
      have : Real.log (q : ℕ) ≤ Real.log (G (G g) : ℝ) :=
        Real.log_le_log (by exact_mod_cast q.2.pos) (by exact_mod_cast hqs)
      linarith
    · obtain ⟨hDvd15, hunit⟩ := hResidueNonzero q rfl (by omega)
      have hLogNormNonneg : 0 ≤ Real.log (placeNorm (some q) (X.z.val (logJacobianDet (D' ∘ B) τ))) := Real.log_nonneg hDvd15
      by_cases hqMem35 : q ∈ E
      · have : (if q ∈ E then Real.log (q : ℕ) else 0) = Real.log (q : ℕ) := by simp [hqMem35]
        linarith
      · have hfu : ∀ i, placeNorm (some q) (X.z.val (f i)) = 1 := fun i => (hf i).2 q rfl hqMem35
        rcases hunit hfu with h | h
        · have h' := Real.log_le_log (by exact_mod_cast q.2.pos) (prime_le_place_norm_of_one_lt h)
          linarith
        · have : (if ∃ k, placeNorm (some q) (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0) = 0 :=
            by simp [h]
          linarith

end ArithmeticCore.V.Main7.Main9
