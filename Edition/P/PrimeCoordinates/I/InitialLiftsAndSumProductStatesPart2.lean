/- Reading edition
Establishes bounded input lifts at level zero and converts sufficiently accurate
off-coordinate lifts into sum-product states with controlled norm and rationality
parameters.
-/

module
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximationPart2
import P.Auxiliary.G.GeneratedSubobjectsAndReduction

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ImportedChain
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ} (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)

include hA in
theorem hasBoundedInputLifts_zero (a : ℕ) : HasBoundedInputLifts d n C₀ 0 a 0 := by
  filter_upwards [eventually_scale_pos, eventually_invPowers_pos_antitone] with s ht pos 𝒮 V _ _
  refine ⟨0, (IsRat.topPath hA).mono (by linarith [ht.1]) (by simp),
    ForMostGoodPrimes.of_forall2 (pos.1 a).le fun p E hE => le_of_eq_of_le ?_ (pos.1 a).le⟩
  change dist _ ((𝒮 p).shiftIncrement ((𝒮 p).T.G 0 E)) = 0
  rw [(𝒮 p).T.generator_zero_level E hE.1, ImportedHeightTransferSite.pushforward_zero, ← norm2, (degree_reduce p.1 0).2]
  simp [norm2]

include h₀
theorem offCoordinateLift_of_bounded_lifts {j a c : ℕ} (h : HasBoundedInputLifts d n C₀ j a c) : ∀ᶠ s : Sc in scaleFilter, ∀ 𝒮 : StructuralData A n C₀ s,
    ∃ (B : BudgetBox s n C₀ j) (G : A.M.F), OffCoordinateLift d 𝒮 B G (s.invLogPow a) (s.lam ^ c) := by
  filter_upwards [h, eventually_sizeParams_integerLift n h₀] with s hL hConstantCase2 𝒮
  set q := s.budget n C₀ (ex n j + 1)
  set q' := s.budget n C₀ (ex n j)
  have : NeZero q' := ⟨by have := s.two_le_budget n C₀ (ex n j); omega⟩
  have hV : ∀ ω, |(lift2 (coord2 q' 0) ω : ℝ)| ≤ q' := fun ω => by
    rw [lift2, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le
  obtain ⟨G, hG, lift⟩ := hL 𝒮 _ (hConstantCase2 _ 0 (one_le_ex n j)) hV
  obtain ⟨I, hI⟩ := exists_support_of_finiteBasic hG.fin
  obtain ⟨newX, hX⟩ := exists_coord_index_outside q (insert (digitIndex q' 0) I)
  obtain ⟨B, rfl, hY⟩ := exists_box_of_distinct_indices (s.two_le_budget n C₀ _) (s.two_le_budget n C₀ _)
    (fun e => hX (Finset.mem_insert.2 (Or.inl e)))
  refine ⟨B, G, hG, ?_, I, hI, fun e => hX (Finset.mem_insert_of_mem e)⟩
  rw [Box.Y, hY]
  exact lift

theorem norm_le_two_of_good_coord_approx : ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s), ∀ j ≤ n, ∀ (k l : ℕ) (ε : ℝ)
    (G : A.M.F), 1 ≤ k → ε < 1 →
    GoodApprox 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lift2 (coord2 (s.budget n C₀ k) l)) → norm2 G ≤ 2 := by
  filter_upwards [eventually_goodPrimeCount_pos h₀, eventually_coord_primePowerApprox n h₀, eventually_tower_norm_le_one n]
    with s hP hat hG 𝒮 j hj k l ε G hk hε hL
  obtain ⟨p, hp⟩ := ForMostGoodPrimes.exists_of_lt_one hL hε hP
  obtain ⟨E, hE⟩ := hat k l hk p
  rw [← (degree_reduce p.1 G).2]
  linarith [hp E hE, hG (𝒮 p).T j hj E hE.1, ((𝒮 p).pushforward_firstMoment_and_norm ((𝒮 p).T.G j E)).2,
    norm_le_norm_add_dist (A.restrictValue p.1 G) ((𝒮 p).shiftIncrement ((𝒮 p).T.G j E))]

include hA
theorem exists_rat_near_stabilizerProj (k c : ℕ) (hk : 2 ≤ k) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s)
    {q q' : ℕ} (B : Box q q') (z : A.M.F) (R : ℝ) (localLift : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' →
    Small2 s q → Small2 s q' →
    IsRat d z R (s.lam ^ c) → 4 * R ≤ s.lam ^ k → (∀ p, Invariant2 (pair2 B.X B.Y) (localLift p)) →
    ∃ w, IsRat d w (s.lam ^ k) (s.lam ^ C') ∧ dist w (stabilizerProj B.X w) ≤ s.invLambdaPow 2 ∧
      norm2 w ≤ 3 * norm2 z + s.lam * s.t / 5 + 20 ∧ ForMostGoodPrimes (s.invLambdaPow 1) fun p =>
        let e := 3 * dist (A.restrictValue p.1 z) ((𝒮 p).shiftIncrement (localLift p)) + 20
        let u := cutBoxAtSix (upperLevel s.etaOfScale s.lam) B (localLift p)
        dist (B.g 6 • A.restrictValue p.1 w) ((𝒮 p).shiftIncrement (stabilizerProj B.pointAtSix u)) ≤ e ∧ norm2 (fixedProj u) ≤ e ∧
          norm2 (fixedProj (stabilizerProj B.pointAtSix u)) ≤ e := by
  obtain ⟨C₁, hQ⟩ := exists_rational_box_approx (n := n) hA h₀ k
  refine ⟨c + C₁ + 1, ?_⟩
  filter_upwards [eventually_scale_bounds, hQ, eventually_mul_lambda_pow_le_J 1 c] with s hs hQ hIndexJ 𝒮 q q' B z R localLift hq hq' sq sq' hz hR fix
  unfold Small2 at sq sq'
  have ht := hs.t_pos
  have root : √(Real.log q + Real.log q') ≤ s.t / 10 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
  obtain ⟨w, hw, hX, hn, hWBound⟩ := hQ 𝒮 B z R _ localLift hq hq' (by nlinarith) hz
    (by linarith [hs.one_le_lam_pow k]) (by linarith) fix
  refine ⟨w, hw.mono (by linarith [hs.hundred_mul_lam_mul_t_sq_le_lam_sq, hs.twice_pow_le hk, hs.one_le_lam_pow k]) ?_,
    hX.trans (hs.exceptionRate_antitone hk), by nlinarith [hs.eventually_lam_pos], hWBound.mono (hs.exceptionRate_antitone (by omega)) fun _ h => h⟩
  linarith [hs.hundred_mul_lam_pow_le_of_lt (show c < c + C₁ + 1 by omega), hs.hundred_mul_lam_pow_le_of_lt (show C₁ < c + C₁ + 1 by omega),
    hs.one_le_lam_pow (c + C₁ + 1)]

omit hA h₀ in
theorem box_height_transfer_estimate {p : Nat.Primes} {lam η : ℝ} (S : ImportedHeightTransferSite (p := p) (A.res p) n lam η) {q q' : ℕ}
    [NeZero q] (hq : 2 ≤ q) (B : Box q q') {u : S.W.M.F} {w : A.M.F} {j : ℕ} {δ e : ℝ} {R : ℝ≥0}
    (hw : IsBoundedBy w R) (hShiftLift2 : TaggedSlotIndex S.T j δ (orbitExtension B.pointAtSix (stabilizerProj B.pointAtSix u)))
    (controlled_approx_of_same_point : dist (B.g 6 • A.restrictValue p w) (S.shiftIncrement (stabilizerProj B.pointAtSix u)) ≤ e) :
    ∃ yo, TaggedSlotIndex S.T j (δ + 4 * e) yo ∧ IsBoundedBy (yo B.X) R ∧
      dist (A.restrictValue p w) (S.shiftIncrement (yo B.X)) ≤ e := by
  set v := stabilizerProj B.pointAtSix u
  have exists_integral_conj_of_lang : Invariant2 B.pointAtSix v := fixed_proj B.pointAtSix u
  have back : orbitExtension B.pointAtSix v B.X = (B.g 6)⁻¹ • v := by
    have := orbit_extension_apply_smul exists_integral_conj_of_lang (B.g 6)⁻¹
    rwa [show rename2 (B.g 6)⁻¹ B.pointAtSix = B.X by rw [Box.pointAtSix, rename_inv_rename]] at this
  set r := A.restrictValue p w
  have hr : r.truncate2 R = r := IsBoundedBy.truncate_eq_self ((reduce_range_and_grid p (δ := 0)).1 hw)
  have hx : dist r (S.shiftIncrement (orbitExtension B.pointAtSix v B.X)) ≤ e := by
    rwa [back, ImportedHeightTransferSite.pushforward_group_smul, ← dist_smul (B.g 6), smul_inv_smul]
  have hNonexpand : ∀ x y : (A.res p).M.F, dist (x.truncate2 R) (y.truncate2 R) ≤ dist x y := fun x y => by
    simpa using (Filtration2.lipschitz_truncate R).dist_le_mul x y
  have hc : dist r (S.shiftIncrement ((orbitExtension B.pointAtSix v B.X).truncate2 R)) ≤ e := by
    rw [ImportedHeightTransferSite.pushforward_truncate, ← hr]
    exact (hNonexpand _ _).trans (hr.symm ▸ hx)
  have move : dist (orbitExtension B.pointAtSix v B.X) ((orbitExtension B.pointAtSix v B.X).truncate2 R) ≤ 2 * e := by
    rw [← ImportedHeightTransferSite.dist_pushforward S, ImportedHeightTransferSite.pushforward_truncate]
    linarith [dist_triangle_left (S.shiftIncrement (orbitExtension B.pointAtSix v B.X)) ((S.shiftIncrement (orbitExtension B.pointAtSix v B.X)).truncate2 R) r,
      (ImportedHeightTransferSite.pushforward_truncate S R _) ▸ hc]
  have eqv : Eqv fun X : SampleDomain → ZMod q => (orbitExtension B.pointAtSix v X).truncate2 R := fun g X hX => by
    rw [smul_truncate, hShiftLift2.eqv g X hX]
  refine ⟨fun X => (orbitExtension B.pointAtSix v X).truncate2 R, ?_, isBoundedBy_truncate R _, hc⟩
  exact (TaggedSlotIndex.controlled_approx_of_same_point hShiftLift2 eqv (nondegenerate_coord2 hq _) move).mono (by linarith)

theorem one2 (a' : ℕ) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j : ℕ),
    j < n →
    ∀ (B : BudgetBox s n C₀ j) (G : A.M.F), OffCoordinateLift d 𝒮 B G (s.invLogPow a) (s.lam ^ c) →
    ∃ y, SumProductState d 𝒮 B y (s.lam ^ 2) (s.lam ^ C') (s.invLogPow a') ∧ norm2 y ≤ s.t * s.lam := by
  obtain ⟨a₁, loc⟩ := exists_box_witness n h₀ (a' + 1)
  refine ⟨a₁ + a' + 2, fun c => ?_⟩
  obtain ⟨C₁, box⟩ := exists_rat_partition_sum_approx hA h₀ 2
  obtain ⟨C₂, word⟩ := exists_rat_near_stabilizerProj (n := n) hA h₀ 2 (c + C₁ + 2) le_rfl
  refine ⟨C₂, ?_⟩
  filter_upwards [eventually_scale_bounds, loc, box, word, eventually_small_budget n h₀, eventually_coord_primePowerApprox n h₀,
    norm_le_two_of_good_coord_approx (A := A) (n := n) h₀, eventually_mul_lambda_pow_le_J 1 (c + 1), eventually_one_le_invLogPow_mul_lambda (a₁ + a' + 2), eventually_invLambda_le_invLogPow 1 (a' + 1)]
    with s hs loc box word small hat hLiftBound6 hIndexJ one invLambdaPow 𝒮 j hj B G hG
  set ε := s.invLogPow (a₁ + a' + 2)
  have hl := hs.eventually_lam_pos
  have hq := s.two_le_budget n C₀ (ex n j + 1)
  have hHundredLeT : 100 ≤ s.t := by nlinarith [hs.hundred_mul_t_le_sq, hs.t_pos]
  have e₂ := hs.hundred_mul_errorBound_le_of_lt (show a' + 1 < a₁ + a' + 2 by omega)
  have e₃ := hs.hundred_mul_errorBound_succ_le a'
  have hScaledRat := hG.rat.smul hA s.lambdaNNReal
  rw [hs.lambdaNNReal, ← pow_succ'] at hScaledRat
  obtain ⟨z, hz, nz, hZBound⟩ := box B.X _ _ _ (nondegenerate_coord2 hq _) (small _ (ex_add_one_le n j)) hScaledRat
    (by nlinarith [hs.hundred_mul_lam_mul_t_sq_le_lam_sq, hs.t_pos]) (by linarith)
  rw [normOf_smul, hs.lambdaNNReal] at nz
  have hEstimate := hLiftBound6 𝒮 j hj.le _ B.secondIndex ε G (one_le_ex n j)
    (by linarith [hs.hundred_mul_errorBound_le_one (show 0 < a₁ + a' + 2 by omega)]) hG.lift
  choose localLift fix hDistEq4 hHeightBound14 using fun p => loc p (𝒮 p).W (𝒮 p).T j hj B
  obtain ⟨y, hy, hyBound, ny, ry⟩ := word 𝒮 B z _ localLift hq (s.two_le_budget n C₀ _) (small _ (ex_add_one_le n j))
    (small _ ((Nat.le_succ _).trans (ex_add_one_le n j)))
    (hz.mono le_rfl (hs.add_lam_pow_le_of_lt (by omega) (by omega)))
    (by nlinarith [hs.hundred_mul_lam_mul_t_sq_le_lam_sq, hs.hundred_le_lam, hs.t_pos]) fix
  refine ⟨y, ⟨hy, hyBound, ((hZBound.conj2 hG.lift).conj2 ry).mono (by linarith [hs.errorBound_pos (a' + 1)])
    fun p hp => ?_⟩, by nlinarith [hs.hundred_le_lam]⟩
  obtain ⟨⟨proj3, lift⟩, hLiftSpec2, hLiftEq3, -⟩ := hp
  obtain ⟨E, hE⟩ := hat _ B.secondIndex (one_le_ex n j) p
  have hDistLe : dist (A.restrictValue p.1 z) ((𝒮 p).shiftIncrement (localLift p)) ≤ 4 * (ε * s.lam) := by
    have a := hDistEq4 p E hE
    rw [← (𝒮 p).dist_pushforward, box_comm, ImportedHeightTransferSite.pushforward_add, ImportedHeightTransferSite.pushforward_smul, ImportedHeightTransferSite.pushforward_smul,
      ImportedHeightTransferSite.pushforward_partitionElement _ (nondegenerate_coord2 hq _).1, dist_comm] at a
    have b := dist_box_eq_of_compatible (A.restrictValue p.1 (s.lambdaNNReal • G)) (s.lambdaNNReal • partitionValue (A.res p.1) B.X)
      (s.lambdaNNReal • (𝒮 p).shiftIncrement ((𝒮 p).T.G j E)) (s.lambdaNNReal • partitionValue (A.res p.1) B.X)
    rw [dist_self, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, hs.lambdaNNReal, ← ArithmeticModel.reduce_smul] at b
    have c := mul_le_mul_of_nonneg_left (lift E hE) hl.le
    linarith [dist_triangle4 (A.restrictValue p.1 z) (A.restrictValue p.1 (s.lambdaNNReal • G) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) B.X)
      (s.lambdaNNReal • (𝒮 p).shiftIncrement ((𝒮 p).T.G j E) ⊞₂ s.lambdaNNReal • partitionValue (A.res p.1) B.X) ((𝒮 p).shiftIncrement (localLift p))]
  have m₁ := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_le_of_lt (show a₁ < a₁ + a' + 2 by omega)) hl.le
  have m₂ := mul_le_mul_of_nonneg_right e₂ hl.le
  have m₃ := mul_le_mul_of_nonneg_right e₃ hl.le
  have hYRange : IsBoundedBy y (s.lam ^ 2).toNNReal := by
    rw [Real.coe_toNNReal _ (sq_nonneg _)]; exact hy.range
  obtain ⟨yo, sh, hYoSpec, hYoAux⟩ := box_height_transfer_estimate (𝒮 p) hq B hYRange (hHeightBound14 p (by linarith))
    (hLiftSpec2.trans (show _ ≤ 32 * (ε * s.lam) by linarith))
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hYoSpec
  exact ⟨yo, sh.mono (by linarith), hYoSpec, by linarith⟩

end AuxiliaryTheory.PrimeCoordinates.ImportedChain
