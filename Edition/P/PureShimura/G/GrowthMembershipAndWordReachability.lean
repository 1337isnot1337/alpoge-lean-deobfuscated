/- Reading edition
Shows functions bounded polynomially in theta coordinates lie in the growth class, that
words in a covering set reach every domain point, and that products preserve the rational
automorphism property.
-/

import P.PureShimura.A.AnalyticContinuationOfModularLifts
import P.PureShimura.S.SpecialPointsTorusStabilizers

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura2.scaleFactor5.AnalyticContinuation
open Matrix Complex Filter Topology Set Pointwise
open EntrywiseAnalyticAt.P (base_point_mem_domain one_le_one_add_norm3)
variable {D : Datum2} {r j : ℕ} {θ : Vec2 D.n ℝ → Fin r → ℂ} {f : ComplexFunction2 D} {p : Vec2 D.n ℝ}

theorem mem_growth_of_polynomial_bound (h : D.IsHolomorphicAtIdentity f) (m : ∀ i, (θ · i) ∈ D.polynomialGrowthFunctions) {C : ℝ} (c0 : 0 ≤ C) (b : ∀ x ∈ D.X, ‖f x‖ ≤ C * (1 + ‖θ x‖) ^ j) :
    f ∈ D.polynomialGrowthFunctions := by
  choose B n e using fun i => (m i).2
  refine ⟨h, C * (1 + ∑ i, |B i|) ^ j, (∑ i, n i) * j, fun x hx => (b x hx).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add (one_le_pow₀ (one_le_one_add_norm3 x))
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (e i x hx).trans (mul_le_mul ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))) (pow_le_pow_right₀ (one_le_one_add_norm3 x)
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity)))) j) c0
theorem eventually_exists_word_mem {r₀ l : ℝ} {𝒜 : Set (SquareMatrix D.n ℚ)} (hR0Pos2 : 0 < r₀) (l1 : 1 < l)
    (hCover48 : ∀ r ≥ r₀, shiftedVertexProduct D p (l * r) ⊆ ⋃ a ∈ 𝒜, (realMatrix a).mulVec '' shiftedVertexProduct D p r) :
    ∀ y ∈ D.X, ∀ᶠ m : ℕ in atTop, ∃ w ∈ 𝒜 ^ m, ∃ x ∈ shiftedVertexProduct D p r₀, realMatrix w *ᵥ x = y := by
  have k : ∀ m : ℕ, ∀ y ∈ shiftedVertexProduct D p (l ^ m * r₀), ∃ w ∈ 𝒜 ^ m, ∃ x ∈ shiftedVertexProduct D p r₀, realMatrix w *ᵥ x = y := fun m => by
    induction m with
    | zero => exact fun y h => ⟨1, by simp, y, by simpa using h, by rw [L.realMatrix_one, one_mulVec]⟩
    | succ m ih =>
      intro y h
      rw [pow_succ', mul_assoc] at h
      obtain ⟨a, q, x, h', rfl⟩ := mem_iUnion₂.1 (hCover48 _ (le_mul_of_one_le_left hR0Pos2.le (one_le_pow₀ l1.le)) h)
      obtain ⟨w, s, x, t, rfl⟩ := ih x h'
      exact ⟨a * w, pow_succ' 𝒜 m ▸ Set.mul_mem_mul q s, x, t, by rw [L.ratMatrixToReal_mul, mulVec_mulVec]⟩
  exact fun y hy => (((tendsto_pow_atTop_atTop_of_one_lt l1).atTop_mul_const hR0Pos2).eventually_gt_atTop _).mono
    fun m h => k m y ⟨hy, h⟩
theorem rationalAuto_of_mem_pow {S : Set (SquareMatrix D.n ℚ)} (o : padicGL D 1) (h : ∀ a ∈ S, padicGL D a) (m : ℕ) : ∀ w ∈ S ^ m, padicGL D w := by
  induction m with
  | zero => exact fun w q => (Set.mem_one.1 (pow_zero S ▸ q)).symm ▸ o
  | succ m ih =>
    rw [pow_succ]
    rintro _ ⟨a, s, b, t, rfl⟩
    exact SpecialPointStructure.auto_mul (ih a s) (h b t)

theorem truncatedExp (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hBlockEnd : ConjugationDataLaws) (hcLe2 : torsionLevelFromThreeBounds) (eq_zero_of_eventually_zero_convex : ChartAnalyticityLaws) (rk : ModularAlgebraicityLaws) (ignoreExtra : ContinuationAlongContractible) (hDistLe6 : TraceBallsContractibleAndCovering) (b2 : TraceBallProperties) (frameworkInput : F.SpecialPointCountabilityAndDensity)
    (el : SpecialPointStructure2) (hFlatRep : LocalGaloisDeformation) (e1 : ThetaAnalyticContinuation2) : GlobalGaloisDeformation := by
  intro D K k r θ B ι _ j f 𝒢 Q hf g1 g2 hAux hExtra
  obtain ⟨p, -, hp⟩ := closure_nonempty_iff.1 ⟨_, (frameworkInput D).2.2 ⊤ _ ⟨base_point_mem_domain, fun _ _ _ _ => trivial, L.mem_realSpan_top⟩⟩
  obtain ⟨U, u, R⟩ := hFlatRep D K k r θ B p hp
  obtain ⟨r₀, l, n, l1, sub, 𝒜, a1, a2, a3, hCover48⟩ := (hDistLe6 D p hp.1).2.2.2 U u
  have hKMem := fun g (h : padicGL D g) => scaleFactor5.K.isGood_realMatrix_of_rational h.1
  have hInvMulVec : ∀ g, padicGL D g → ∀ x, realMatrix g⁻¹ *ᵥ realMatrix g *ᵥ x = x := fun g h x => by
    rw [mulVec_mulVec, mul_eq_one_comm.1 (scaleFactor5.K.realMatrix_mul_realMatrix_inv h.1), one_mulVec]
  have wd := eventually_exists_word_mem ((Nat.cast_nonneg _).trans_lt n) l1 hCover48
  obtain ⟨m, h1, h2⟩ := (((eventually_all_finite g1).2 fun g q => wd _ ((hKMem g (g2 g q)).2 p hp.1)).and
    ((eventually_all_finite hAux).2 fun q h => wd q (hExtra q h).1)).exists
  choose! w hWidthBound x x1 scaled_C_zero_add_beta_le_C_zero_aux using h1
  choose! v v1 z hOneLeZ2 topGram using h2
  have hGenS := rationalAuto_of_mem_pow (a3 1 a2).1 (fun a h => (a3 a h).1) m
  obtain ⟨S, s0, s1, s, s2⟩ : ∃ S : Set (SquareMatrix D.n ℚ), S.Finite ∧ 𝒜 ⊆ S ∧ (∀ a ∈ S, padicGL D a ∧ realMatrix a *ᵥ p ∈ shiftedVertexProduct D p r₀) ∧
      𝒢 ⊆ S ^ (m + 1) := by
    refine ⟨_, a1.union (g1.image fun g => (w g)⁻¹ * g), subset_union_left, ?_, fun g h => ?_⟩
    · rintro _ (h | ⟨g, h, rfl⟩)
      · exact a3 _ h
      · exact ⟨SpecialPointStructure.auto_mul (SpecialPointStructure.inv_mem3 (hGenS _ (hWidthBound g h))) (g2 g h), by
          rw [L.ratMatrixToReal_mul, ← mulVec_mulVec, ← scaled_C_zero_add_beta_le_C_zero_aux g h, hInvMulVec _ (hGenS _ (hWidthBound g h))]; exact x1 g h⟩
    · rw [pow_succ]
      exact ⟨_, pow_subset_pow_left subset_union_left (hWidthBound g h), _, .inr ⟨g, h, rfl⟩, (mul_assoc _ _ _).symm.trans (by
        rw [SpecialPointStructure.mul_inv_self_of_auto (hGenS _ (hWidthBound g h)), one_mul])⟩
  have hGenS2 := rationalAuto_of_mem_pow (a3 1 a2).1 fun a h => (s a h).1
  have up : ∀ i ≤ m + 1, S ^ i ⊆ S ^ (m + 1) := fun i => pow_subset_pow_right (s1 a2)
  have : ∀ i : ℕ, (S ^ i).Finite := fun i => by
    induction i with
    | zero => exact pow_zero S ▸ finite_one
    | succ i ih => exact pow_succ S i ▸ ih.mul s0
  have := (this (m + 1)).fintype
  obtain ⟨J, F, hJInl, hJInr, f1, f2⟩ : ∃ (J : Fin r ⊕ ι → ℕ) (F : Fin r ⊕ ι → ComplexFunction2 D), (∀ i, k * J (.inl i) = k) ∧ (∀ i, J (.inr i) = j i) ∧
    (∀ i, F (.inl i) = (θ · i)) ∧ ∀ i, F (.inr i) = f i := ⟨Sum.elim (fun _ => 1) j, Sum.elim (fun i => (θ · i)) f,
      fun _ => mul_one k, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have r1 : ∀ a, TaggedMatrixRank D (k * J a) (F a) := by
    rintro (i | i)
    · rw [hJInl, f1]; exact exists_lift_embedding cn B i
    · rw [hJInr, f2]; exact hf i
  have r2 := fun a : ↥(S ^ (m + 1)) × (Fin r ⊕ ι) => slash_preserves_tagged rk K B (dvd_mul_right _ _) (r1 a.2) (hGenS2 _ _ a.1.2)
  obtain ⟨op, hOp, -⟩ := b2 D p hp.1 r₀
  have p0 := (hOp n).1
  refine (R _ _ _ S r2 s0 (fun a h => ⟨(s a h).1, sub (s a h).2⟩) (z '' Q) (image_subset_iff.2 fun q h => sub (hOneLeZ2 q h))
    (hAux.image _) (forall_mem_image.2 fun q h => ?_)).mono fun σ ⟨θ', F', h⟩ => ?_
  · obtain ⟨α, a, -⟩ := ((el D).1 q (hExtra q h)).2.1 0 (zero_mem _) _ univ_mem
    have := (SpecialPointStructure.conj_stabilizer (SpecialPointStructure.inv_mem3 (hGenS _ (v1 q h))) a).2.1
    rwa [show realMatrix (v q)⁻¹ *ᵥ q = z q from (congrArg _ (topGram q h)).symm.trans (hInvMulVec _ (hGenS _ (v1 q h)) _)] at this
  obtain ⟨c, ⟨rfl, rfl, hFinite⟩, -, slotLabels, widthFactor⟩ := h p (sub p0)
  obtain ⟨θ₁, t1, t2, hTheta⟩ := e1 D K k r θ B c θ' r₀ l 𝒜 n l1 a1 a2 hFinite (fun a q => ⟨(a3 a q).1, (a3 a q).2,
    (widthFactor rfl a (s1 q)).1⟩) hCover48 fun x q => (h x (sub q)).imp fun d a => a.1
  obtain ⟨Φ, hPhiProp, hPhiSpec⟩ := ignoreExtra D K k r θ B c θ₁ D.X _ _ _ nhdsWithin_self (hDistLe6 D _ hp.1).2.1 hTheta hp.1 (FieldInequalityAt.congr_eqOn hBlockEnd ⟨rfl, rfl, hFinite⟩ op p0 t1).2.2 r2
  have hΦ : ∀ a, ∀ x ∈ D.X, isChartAnalyticAt D (Φ a) x := fun a x q => (hPhiSpec x q).elim fun d e => e.1.2.1 ▸ holomorphic hBlockEnd (e.2 a)
  have e0 : ∀ a, EqOn (F' a) (Φ a) (shiftedVertexProduct D c.y' r₀) := fun a => (eq_zero_of_eventually_zero_convex D _).2.2 _ _ op
    (inter_self (shiftedVertexProduct D c.y' r₀) ▸ (hDistLe6 D _ hp.1).2.2.1 _ hp.1 r₀) (fun y q => ⟨(h y (sub q)).elim fun d e =>
      e.1.2.1 ▸ holomorphic hBlockEnd (e.2.2.1 a), hΦ a y q.1⟩) _ p0 ((huSpec3 hBlockEnd (slotLabels a)).1 (hPhiProp a))
  have o : 1 ∈ S ^ (m + 1) := one_mem_pow (s1 a2)
  have s1' : ∀ w φ, EqOn (certificateBoxes D (realMatrix 1) w φ) φ D.X := fun w φ y q => L.realMatrix_one.symm ▸ scaleFactor5.K.slash_one_apply cn q
  have E : ∀ a, ∀ i ≤ m + 1, ∀ u ∈ S ^ i, ∀ hu, EqOn (Φ (⟨u, hu⟩, a)) (certificateBoxes D (realMatrix u) (k * J a) (Φ (⟨1, o⟩, a))) D.X := fun a i => by
    induction i with
    | zero =>
      intro _ u q hu
      obtain rfl := Set.mem_one.1 (pow_zero S ▸ q)
      exact (s1' _ _).symm
    | succ i ih =>
      rw [pow_succ S i]
      rintro le _ ⟨u, q, b, t, rfl⟩ hu y hy
      have hu' := up i (Nat.le_of_succ_le le) q
      have hMulB := hKMem b (s b t).1
      have e : ∀ φ, EqOn (certificateBoxes D (realMatrix b) (k * J a) (certificateBoxes D (realMatrix u) (k * J a) φ)) (certificateBoxes D (realMatrix (u * b)) (k * J a) φ) D.X :=
        fun φ y q => (L.ratMatrixToReal_mul u b).symm ▸ scaleFactor5.K.slash_slash_eq_slash_mul cn _ hMulB q
      exact ((eq_zero_of_eventually_zero_convex D _).2.2 _ _ nhdsWithin_self isPreconnected_connectedComponentIn (fun y q => ⟨hΦ _ y q, (hPhiSpec _ (hMulB.2 y q)).elim fun d e =>
        hsAux7 cn hBlockEnd hcLe2 hMulB q e.1.2.1 (e.2 (⟨u, hu'⟩, a))⟩) _ hp.1 (((huSpec3 hBlockEnd (hPhiProp (⟨_, hu⟩, a))).1 (congr_left_eqOn hBlockEnd ((widthFactor rfl b t).2 (⟨u, hu'⟩, a))
          (e _))).trans (slash_congr_nhds hMulB ((e0 _).eventuallyEq_of_mem (op _ (s b t).2).2))) hy).trans
        ((congrArg (· / _) (ih (Nat.le_of_succ_le le) u q hu' (hMulB.2 y hy))).trans (e _ hy))
  have M : ∀ a, Φ (⟨1, o⟩, a) ∈ D.polynomialGrowthFunctions := fun a => (int hBlockEnd rk B (r2 (⟨1, o⟩, a)) c.σ).elim fun C b =>
    mem_growth_of_polynomial_bound ((eq_zero_of_eventually_zero_convex D _).1.2 (hΦ _)) t2 b.1 fun x q => (hPhiSpec x q).elim fun d e => b.2 x d _ _ e.1 (e.2 _)
  have A : ∀ d : HasBoundedDuplicationModel D, (∀ a, K.J d (k * J a) (F a) (Φ (⟨1, o⟩, a))) → K.IsComponentwiseRelated d k θ (fun x i => Φ (⟨1, o⟩, .inl i) x) ∧
      ∀ i, K.J d (k * j i) (f i) (Φ (⟨1, o⟩, .inr i)) := fun d e =>
    ⟨fun i => by simpa only [hJInl, f1] using e (.inl i), fun i => by simpa only [hJInr, f2] using e (.inr i)⟩
  refine ⟨fun x i => Φ (⟨1, o⟩, .inl i) x, fun i => Φ (⟨1, o⟩, .inr i), fun i => M _, fun i => M _, fun y hy => ?_⟩
  obtain ⟨d, d1, d2⟩ := hPhiSpec y hy
  have d3 := A d fun a => congr_left_eqOn hBlockEnd (d2 (⟨1, o⟩, a)) (s1' _ _)
  refine ⟨?_, d, ⟨d1.1, d1.2.1, d3.1⟩, d3.2, fun g q => ?_⟩
  · by_cases q : y ∈ Q
    · obtain ⟨d, ⟨hScaledLe, b2, -⟩, hDProp, hDSpec, -⟩ := h _ (sub (hOneLeZ2 y q))
      have hPowSub := up m m.le_succ (pow_subset_pow_left s1 (v1 y q))
      have hBranch := hKMem _ (hGenS2 _ _ hPowSub)
      obtain ⟨e, u1, hUMid, hMonodromyZero, u4⟩ := exists_translated_config (K := K) cn hBlockEnd hcLe2 hBranch d
      have := A e fun a => congr_right_eqOn hBlockEnd (u4 _ _ _ (congr_right_eqOn hBlockEnd (hDSpec (⟨_, hPowSub⟩, a)) op (b2.symm ▸ hOneLeZ2 y q) fun x t =>
        (e0 _ t).trans (E a _ le_rfl _ hPowSub hPowSub t.1))) nhdsWithin_self e.ok.2.1 (action_inv_action_eqOn cn hBranch)
      exact ⟨e, ⟨u1.trans hScaledLe, by rw [hMonodromyZero, b2, topGram y q], this.1⟩, fun _ => by rw [hUMid, hDProp ⟨y, q, rfl⟩, topGram y q], this.2⟩
    · exact ⟨d, ⟨d1.1, d1.2.1, d3.1⟩, fun t => (q t).elim, d3.2⟩
  · have := fun a => congr_right_eqOn hBlockEnd (d2 (⟨g, s2 q⟩, a)) nhdsWithin_self d.ok.2.1 (E a _ le_rfl g (s2 q) _)
    exact ⟨fun i => by have := this (.inl i); rwa [hJInl, f1] at this, fun i => by simpa only [hJInr, f2] using this (.inr i)⟩

end PureShimura2.scaleFactor5.AnalyticContinuation
