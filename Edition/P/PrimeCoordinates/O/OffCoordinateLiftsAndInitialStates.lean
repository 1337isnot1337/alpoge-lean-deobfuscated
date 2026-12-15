/- Reading edition
Derives off-coordinate lifts from bounded input lifts and uses rational approximation
estimates to construct initial sum-product states with controlled norm.
-/

module

public import P.PrimeCoordinates.B.BudgetCoordinatesAndRationalLifts
import P.Auxiliary.C.ConeGenerationAndReduction

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ImportedChain
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ} (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)

include hA in
theorem hasBoundedInputLifts_zero (a : ℕ) : HasBoundedInputLifts d n C₀ 0 a 0 := by
  filter_upwards [eventually_scale_bounds] with s hs 𝒮 V _ _
  refine ⟨0, (IsRat.topPath hA).mono (by linarith [hs.t]) (by simp), ForMostGoodPrimes.of_forall2 (hs.errorBound_pos a).le fun p E hE => ?_⟩
  have red : A.restrictValue p.1 0 = 0 := normOf_eq_zero.1 ((degree_reduce p.1 0).2.trans normOf_zero)
  beta_reduce
  rw [red, (𝒮 p).T.generator_zero_level E hE.1, ImportedHeightTransferSite.pushforward_zero, dist_self]
  exact (hs.errorBound_pos a).le

include h₀
theorem offCoordinateLift_of_bounded_lifts {j a c : ℕ} (h : HasBoundedInputLifts d n C₀ j a c) : ∀ᶠ s : Sc in scaleFilter, ∀ 𝒮 : StructuralData A n C₀ s,
    ∃ (B : BudgetBox s n C₀ j) (G : A.M.F), OffCoordinateLift d 𝒮 B G (s.invLogPow a) (s.lam ^ c) := by
  filter_upwards [h, eventually_sizeParams_integerLift n h₀] with s h hConstantCase2 𝒮
  obtain ⟨G, hG, lift⟩ := h 𝒮 _ (hConstantCase2 (ex n j) 0 (one_le_ex n j)) (abs_integerLift_le_modulus _)
  obtain ⟨I, hI⟩ := exists_support_of_finiteBasic hG.fin
  obtain ⟨l, hl⟩ := exists_coord_index_outside (s.budget n C₀ (ex n j + 1)) (insert (digitIndex (s.budget n C₀ (ex n j)) 0) I)
  rw [Finset.mem_insert, not_or] at hl
  obtain ⟨B, hX, hY⟩ := exists_box_of_distinct_indices (s.two_le_budget n C₀ _) (s.two_le_budget n C₀ _) hl.1
  exact ⟨B, G, hG, by rwa [Box.Y, hY], I, hI, hX ▸ hl.2⟩

theorem norm_le_two_of_good_coord_approx : ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ) (G : A.M.F), 1 ≤ k →
    ε < 1 → GoodApprox 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lift2 (coord2 (s.budget n C₀ k) l)) → norm2 G ≤ 2 := by
  filter_upwards [eventually_coord_primePowerApprox n h₀, eventually_tower_norm_le_one n, eventually_goodPrimeCount_pos h₀] with s hat hG hP 𝒮 j hj k l ε G hk hε lift
  obtain ⟨p, hp⟩ := ForMostGoodPrimes.exists_of_lt_one lift hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  have := norm_le_norm_add_dist (A.restrictValue p.1 G) ((𝒮 p).shiftIncrement ((𝒮 p).T.G j E))
  rw [(degree_reduce p.1 G).2, (ImportedHeightTransferSite.pushforward_firstMoment_and_norm _ _).2] at this
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1]

include hA
theorem exists_rat_near_stabilizerProj (k c : ℕ) (hk : 2 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R : ℝ) (localLift : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Small2 s q → Small2 s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, Invariant2 (pair2 B.X B.Y) (localLift p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (stabilizerProj B.X w) ≤ s.invLambdaPow 2 ∧
      norm2 w ≤ 3 * norm2 z + s.lam * s.t / 5 + 20 ∧ ForMostGoodPrimes (s.invLambdaPow 1) fun p =>
        let e := 3 * dist (A.restrictValue p.1 z) ((𝒮 p).shiftIncrement (localLift p)) + 20
        let u := cutBoxAtSix (upperLevel s.etaOfScale s.lam) B (localLift p)
        dist (B.g 6 • A.restrictValue p.1 w) ((𝒮 p).shiftIncrement (stabilizerProj B.pointAtSix u)) ≤ e ∧ norm2 (fixedProj u) ≤ e ∧ norm2 (fixedProj (stabilizerProj B.pointAtSix u)) ≤ e := by
  obtain ⟨C₁, hQ⟩ := exists_rational_box_approx (n := n) hA h₀ k
  refine ⟨c + C₁ + 1, ?_⟩
  filter_upwards [eventually_scale_bounds, hQ, eventually_mul_lambda_pow_le_J 1 c] with s hs hQ hIndexJ 𝒮 q q' B z R localLift hq hq' sq sq' hz hR fix
  unfold Small2 at sq sq'
  have ht := hs.t_pos
  obtain ⟨w, hw, controlled_approx_of_same_point, hGramBound6, red⟩ := hQ 𝒮 B z R _ localLift hq hq' (by linarith [sq_nonneg s.t]) hz
    (by linarith [hs.one_le_lam_pow k]) (by linarith) fix
  refine ⟨w, hw.mono ?_ ?_, controlled_approx_of_same_point.trans (hs.exceptionRate_antitone hk), hGramBound6.trans ?_, red.mono (hs.exceptionRate_antitone (by omega)) fun _ h => h⟩
  · linarith [hs.hundred_mul_lam_mul_t_sq_le_lam_sq, hs.twice_pow_le hk, hs.one_le_lam_pow k]
  · linarith [hs.hundred_mul_lam_pow_le_of_lt (show c < c + C₁ + 1 by omega), hs.hundred_mul_lam_pow_le_of_lt (show C₁ < c + C₁ + 1 by omega),
      hs.one_le_lam_pow (c + C₁ + 1)]
  · have : √(Real.log q + Real.log q') ≤ s.t / 10 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith [hs.eventually_lam_pos]

omit hA h₀ in
theorem box_height_transfer_estimate {p : Nat.Primes} {lam η : ℝ} (S : ImportedHeightTransferSite (p := p) (A.res p) n lam η) {q q' : ℕ} [NeZero q]
    (hq : 2 ≤ q) (B : Box q q') {u : S.W.M.F} {w : A.M.F} {j : ℕ} {δ e : ℝ} {R : ℝ≥0} (hw : IsBoundedBy w R)
    (hShiftLift2 : TaggedSlotIndex S.T j δ (orbitExtension B.pointAtSix (stabilizerProj B.pointAtSix u))) (controlled_approx_of_same_point : dist (B.g 6 • A.restrictValue p w) (S.shiftIncrement (stabilizerProj B.pointAtSix u)) ≤ e) :
    ∃ yo, TaggedSlotIndex S.T j (δ + 4 * e) yo ∧ IsBoundedBy (yo B.X) R ∧ dist (A.restrictValue p w) (S.shiftIncrement (yo B.X)) ≤ e := by
  have hX := nondegenerate_coord2 hq B.firstIndex
  have back : rename2 (B.g 6)⁻¹ B.pointAtSix = B.X := rename_inv_rename _ _
  set x := (B.g 6)⁻¹ • stabilizerProj B.pointAtSix u with hx
  have read : orbitExtension B.pointAtSix (stabilizerProj B.pointAtSix u) B.X = x := by rw [← back]; exact orbit_extension_apply_smul (fixed_proj _ _) _
  have fix : Invariant2 B.X x := back ▸ (fixed_proj B.pointAtSix u).smul _
  have hDistShiftIncrement : dist (A.restrictValue p w) (S.shiftIncrement x) ≤ e := by
    rwa [hx, S.pushforward_group_smul, ← dist_smul (B.g 6), smul_inv_smul]
  have hDistModifiedIncrement : dist (A.restrictValue p w) (S.shiftIncrement (x.truncate2 R)) ≤ e := by
    rw [S.pushforward_truncate, ← ((reduce_range_and_grid (δ := 0) p).1 hw).truncate_eq_self]
    exact le_trans (by simpa using (Filtration2.lipschitz_truncate R).dist_le_mul _ _) hDistShiftIncrement
  obtain ⟨eqv, hTruncate⟩ := orbit_extension_eqv_and_base hX (y := x.truncate2 R) fun g hg => by rw [smul_truncate, fix g hg]
  refine ⟨orbitExtension B.X (x.truncate2 R), (hShiftLift2.controlled_approx_of_same_point eqv hX (e := 2 * e) ?_).mono (by linarith), ?_, ?_⟩
  · rw [read, hTruncate, ← S.dist_pushforward]
    linarith [dist_triangle_left (S.shiftIncrement x) (S.shiftIncrement (x.truncate2 R)) (A.restrictValue p w)]
  · rw [hTruncate]
    exact isBoundedBy_truncate R x
  · rwa [hTruncate]

theorem one2 (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BudgetBox s n C₀ j) (G : A.M.F), OffCoordinateLift d 𝒮 B G (s.invLogPow a) (s.lam ^ c) →
    ∃ y, SumProductState d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.invLogPow a') ∧ norm2 y ≤ s.t * s.lam := by
  obtain ⟨a₁, hloc⟩ := exists_box_witness n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, hFirstEstimate⟩ := exists_rat_partition_sum_approx hA h₀ 2
  obtain ⟨C₂, hQ⟩ := exists_rat_near_stabilizerProj (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl
  refine ⟨C₂, ?_⟩
  filter_upwards [eventually_scale_bounds, hloc, hFirstEstimate, hQ, eventually_small_budget n h₀, eventually_coord_primePowerApprox n h₀, norm_le_two_of_good_coord_approx (A := A) (n := n) h₀,
    eventually_mul_lambda_pow_le_J 1 (c + 1), eventually_one_le_invLogPow_mul_lambda (a₁ + a' + 2), eventually_invLambda_le_invLogPow 1 (a' + 1)]
    with s hs hloc hFirstEstimate hQ small hat hGramBound6 hIndexJ one invLambdaPow 𝒮 j hj B G hG
  set ε := s.invLogPow (a₁ + a' + 2)
  have hl := hs.eventually_lam_pos
  have ht := hs.t
  have hlt : 100 * (s.lam * s.t) ≤ s.lam * s.t ^ 2 := by nlinarith [hs.hundred_mul_t_le_sq]
  have hHundredLamLeLamT : 100 * s.lam ≤ s.lam * s.t := by nlinarith
  have hq := s.two_le_budget n C₀ (ex n j + 1)
  have hScaledRat := hG.rat.smul hA s.lambdaNNReal
  rw [hs.lambdaNNReal, ← pow_succ'] at hScaledRat
  obtain ⟨z, hz, hZApprox, hZBound⟩ := hFirstEstimate B.X _ _ _ (nondegenerate_coord2 hq _) (small _ (ex_add_one_le n j)) hScaledRat
    (by linarith [hs.hundred_mul_lam_mul_t_sq_le_lam_sq]) (by linarith)
  have hScaleEstimate := hGramBound6 𝒮 j hj.le _ _ _ G (one_le_ex n j) (by linarith [hs.hundred_mul_errorBound_le_one (show 0 < a₁ + a' + 2 by omega)])
    hG.lift
  rw [normOf_smul, hs.lambdaNNReal] at hZApprox
  choose localLift fix controlled_approx_of_same_point sh using fun p => hloc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, hDist, hNormBound2, hYBound⟩ := hQ 𝒮 B z _ localLift hq (s.two_le_budget n C₀ _) (small _ (ex_add_one_le n j))
    (small _ ((Nat.le_succ _).trans (ex_add_one_le n j)))
    (hz.mono le_rfl (hs.add_lam_pow_le_of_lt (by omega) (by omega)))
    (by linarith [hs.hundred_mul_lam_mul_t_sq_le_lam_sq, hs.hundred_le_lam]) fix
  refine ⟨y, ⟨hy, hDist, ((hZBound.conj2 hG.lift).conj2 hYBound).mono ?_ fun p hp => ?_⟩, by nlinarith [hs.hundred_le_lam]⟩
  · linarith [hs.hundred_mul_errorBound_succ_le a', hs.errorBound_antitone (show a' + 1 ≤ a₁ + a' + 2 by omega), hs.errorBound_pos (a' + 1)]
  obtain ⟨⟨hp₁, hp₂⟩, hp₃, hp₄, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.secondIndex (one_le_ex n j) p
  have hz₀ : dist (A.restrictValue p.1 z) ((𝒮 p).shiftIncrement (localLift p)) ≤ 4 * (ε * s.lam) := by
    have h₁ := controlled_approx_of_same_point p E hE
    rw [← (𝒮 p).dist_pushforward, box_comm, ImportedHeightTransferSite.pushforward_add, ImportedHeightTransferSite.pushforward_smul, ImportedHeightTransferSite.pushforward_smul,
      ImportedHeightTransferSite.pushforward_partitionElement _ (nondegenerate_coord2 hq _).1, dist_comm] at h₁
    have h₂ := dist_box_eq_of_compatible (A.restrictValue p.1 (s.lambdaNNReal • G)) (s.lambdaNNReal • partitionValue (A.res p.1) B.X) (s.lambdaNNReal • (𝒮 p).shiftIncrement ((𝒮 p).T.G j E))
      (s.lambdaNNReal • partitionValue (A.res p.1) B.X)
    rw [dist_self, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, hs.lambdaNNReal, ← ArithmeticModel.reduce_smul] at h₂
    have h₃ := mul_le_mul_of_nonneg_left (hp₂ E hE) hl.le
    linarith [dist_triangle4 (A.restrictValue p.1 z) (A.restrictValue p.1 (s.lambdaNNReal • G) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) B.X)
      (s.lambdaNNReal • (𝒮 p).shiftIncrement ((𝒮 p).T.G j E) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) B.X) ((𝒮 p).shiftIncrement (localLift p))]
  have hScaledErrorAOne := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_le_of_lt (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have hScaledErrorASucc := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_le_of_lt (show a' + 1 < a₁ + a' + 2 by omega)) hl.le
  have hScaledErrorA := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_succ_le a') hl.le
  have range : IsBoundedBy y (s.lam ^ 2).toNNReal := by rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, hShiftLift2, hrange, hRangeApprox⟩ := box_height_transfer_estimate (𝒮 p) hq B range (sh p (by linarith))
    (hp₃.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hrange
  exact ⟨yo, hShiftLift2.mono (by linarith), hrange, by linarith⟩

end AuxiliaryTheory.PrimeCoordinates.ImportedChain
