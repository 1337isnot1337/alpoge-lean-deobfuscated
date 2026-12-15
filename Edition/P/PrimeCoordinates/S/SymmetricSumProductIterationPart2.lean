/- Reading edition
Iterates the construction of sum-product states to obtain label symmetry and derives the
explicit approximation condition from bounded input lifts below level n.
-/

module
public import P.PrimeCoordinates.I.InitialLiftsAndSumProductStatesPart2
public import P.PrimeCoordinates.A.AveragingAndProjectionDecrementPart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ImportedChain
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ} (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)

theorem offCoordinateLift_mono_error {s : Sc} {𝒮 : StructuralData A n C₀ s} {j : ℕ} {B : BudgetBox s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : OffCoordinateLift d 𝒮 B G ε D) (hε : ε ≤ ε') : OffCoordinateLift d 𝒮 B G ε' D :=
  ⟨h.rat, h.lift.mono hε hε, h.off⟩

theorem sumProductState_mono {s : Sc} (hs : ScaleBounds3 s) {𝒮 : StructuralData A n C₀ s} {j : ℕ} {B : BudgetBox s n C₀ j}
    {y : A.M.F} {R R' D D' ε ε' : ℝ} (h : SumProductState d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D')
    (hε : ε ≤ ε') :
    SumProductState d 𝒮 B y R' D' ε' := by
  have hl : ε * s.lam ≤ ε' * s.lam := mul_le_mul_of_nonneg_right hε hs.eventually_lam_pos.le
  exact ⟨h.rat.mono hR hD, h.hDistLeInvLamSq, h.shadow.mono hε fun _ ⟨yo, sh, range, controlled_approx_of_same_point⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, controlled_approx_of_same_point.trans hl⟩⟩

theorem box_prime_shift_estimate {s : Sc} {p : Nat.Primes} (S : ImportedHeightTransferSite (p := p) (A.res p) n s.lam s.etaOfScale) {q q' : ℕ}
    [NeZero q] [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n)
    {y G : (A.res p).M.F}
    {yo : (SampleDomain → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (controlled_approx_of_same_point : dist y (S.shiftIncrement (yo B.X)) ≤ δ)
    (lift : ∀ E, PrimePowerApproximation s E (lift2 B.Y) → dist G (S.shiftIncrement (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (y ⊞₂ upperScaleNN s.etaOfScale s.lam • G)) (y ⊞₂ upperScaleNN s.etaOfScale s.lam • G) ≤ e) :
    ApproxPrimeShift S.T s j (e + 2 * δ + 2 * (upperScaleNN s.etaOfScale s.lam * ε)) q' yo := by
  intro X Y E hXY hE
  have hConjData := B.exists_uniform_multiplier_of_lifts hq hq'
  obtain ⟨k, hk⟩ := conj' hConjData.1 hXY.1 fun c => (hConjData.2 c).trans (hXY.2 c).symm
  obtain rfl : rename2 k B.X = X := funext fun ω => congrArg Prod.fst (congrFun hk ω)
  obtain rfl : rename2 k B.Y = Y := funext fun ω => congrArg Prod.snd (congrFun hk ω)
  obtain ⟨E₁, rfl⟩ : ∃ E₁, rename2 k E₁ = E := ⟨_, rename_rename_inv k E⟩
  obtain ⟨E₂, rfl⟩ : ∃ E₂, rename2 (B.g p) E₂ = E₁ := ⟨_, rename_rename_inv _ E₁⟩
  have uXY := nondegenerate_pair_iff.1 hConjData
  have hRenamedApprox : PrimePowerApproximation s (rename2 (B.g p) E₂) (lift2 B.Y) := by
    have h := hE.rename2 (loc_integerLift (uXY.2.1.rename2 k).1) k⁻¹
    rwa [show rename2 k⁻¹ (lift2 (rename2 k B.Y)) = lift2 (rename2 k⁻¹ (rename2 k B.Y)) from rfl, rename_inv_rename,
      rename_inv_rename] at h
  have hApprox : PrimePowerApproximation s E₂ (lift2 B.Y) := by
    have h := hRenamedApprox.rename2 (loc_integerLift uXY.2.1.1) (B.g p)⁻¹
    have hY : rename2 (B.g p)⁻¹ B.Y = B.Y :=
      (congrArg (rename2 (B.g p)⁻¹) (B.rename_invariant p)).symm.trans (rename_inv_rename _ _)
    rwa [show rename2 (B.g p)⁻¹ (lift2 B.Y) = lift2 (rename2 (B.g p)⁻¹ B.Y) from rfl, hY, rename_inv_rename] at h
  have hSymmEquiv := (S.T.up_symmetric j hj).eqv
  set c := upperScaleNN s.etaOfScale s.lam
  set g := B.g p
  set a := S.shiftIncrement (yo B.X)
  set b := S.shiftIncrement (S.T.G j E₂)
  have hb : S.shiftIncrement (S.T.G j (rename2 g E₂)) = g • b := by rw [← hSymmEquiv g E₂ hApprox.1, S.pushforward_group_smul]
  have hshift : shift2 (rename2 k B.X) (fun ω => (p : ℤ) * lift2 (rename2 k B.Y) ω) = rename2 k (rename2 g B.X) := by
    rw [B.hRenameShift]; rfl
  calc _ = dist (g • (a ⊞₂ c • b)) (a ⊞₂ c • (g • b)) := by
        rw [hshift, ← eqv k _ (uXY.1.rename2 g), ← eqv g _ uXY.1, ← eqv k _ uXY.1, ← hSymmEquiv k _ hRenamedApprox.1,
          ← smul_comm k c, ← smul_box2, ← smul_box2, _root_.dist_smul, ← S.dist_pushforward, S.pushforward_add, S.pushforward_add,
          S.pushforward_smul, S.pushforward_group_smul, hb, ← smul_comm g c, ← smul_box2]
    _ ≤ _ := by
      set z := y ⊞₂ c • G
      have side : ∀ w, dist G w ≤ ε → dist z (a ⊞₂ c • w) ≤ δ + c * ε := fun w hw => by
        refine (dist_box_eq_of_compatible y (c • G) a (c • w)).trans ?_
        rw [MetricCone.dist_smul_smul]
        exact add_le_add controlled_approx_of_same_point (mul_le_mul_of_nonneg_left hw c.2)
      have one := side b (lift E₂ hApprox)
      have two := side (g • b) (hb ▸ lift _ hRenamedApprox)
      rw [dist_comm, ← _root_.dist_smul g] at one
      linarith [dist_triangle4 (g • (a ⊞₂ c • b)) (g • z) z (a ⊞₂ c • (g • b))]

include h₀
theorem remaining_condition : ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (j : ℕ), j < n →
    ∀ (B : BudgetBox s n C₀ j) (G y : A.M.F) (R D D' ε ε' ς e : ℝ), OffCoordinateLift d 𝒮 B G ε' D' →
    SumProductState d 𝒮 B y R D ε → HasLabelSymmetry B y G ς e →
    ForMostGoodPrimes (ε + ε' + ς) fun p => ∃ yo, TaggedSlotIndex (𝒮 p).T j (ε * s.lam) yo ∧
      ApproxPrimeShift (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.budget n C₀ (ex n j)) yo ∧
      dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [eventually_scale_bounds, eventually_coord_primePowerApprox n h₀] with s hs hLiftExists8 𝒮 j hj B G y R D D' ε ε' ς e offCoordinateLift_of_bounded_lifts st mv
  refine (st.shadow.conj2 offCoordinateLift_of_bounded_lifts.lift).conj2 mv |>.mono le_rfl
    fun p ⟨⟨⟨yo, sh, _, controlled_approx_of_same_point⟩, lift⟩, move⟩ => ?_
  obtain ⟨E₀, hBaseApprox⟩ := hLiftExists8 (ex n j) B.secondIndex (one_le_ex n j) p
  have := (lift E₀ hBaseApprox).trans' dist_nonneg
  refine ⟨yo, sh, (box_prime_shift_estimate (𝒮 p) (s.two_le_budget _ _ _) (s.two_le_budget _ _ _) B hj.le sh.eqv controlled_approx_of_same_point lift
    move).mono (by nlinarith [hs.upperScaleNN_le_two_mul]), controlled_approx_of_same_point⟩

include hA
theorem iterate (b : ℕ) (hb : 0 < b) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter,
    ∀ (𝒮 : StructuralData A n C₀ s) (j : ℕ), j < n → ∀ (B : BudgetBox s n C₀ j) (G : A.M.F),
    OffCoordinateLift d 𝒮 B G (s.invLogPow a) (s.lam ^ c) → ∃ y, SumProductState d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.invLogPow b) ∧
      HasLabelSymmetry B y G (s.invLogPow b) (3 * (s.invLogPow b * s.lam) + 1) := by
  obtain ⟨a₁, hFirstThreshold⟩ := exists_energy_decrement hA h₀ (3 * b + 4)
  obtain ⟨a₂, hSecondThreshold⟩ := one2 hA h₀ (3 * b + 4)
  refine ⟨max a₁ a₂, fun c => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hFirstThreshold c
  obtain ⟨C₂, hC₂⟩ := hSecondThreshold c
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [hC₁, hC₂, eventually_scale_bounds, eventually_mul_log_pow_le_lambda 12 (2 * b + 3), eventually_mul_lambda_pow_le_J 1 (C₁ + C₂ + 2)]
    with s hst hon hs hl hIndexJ 𝒮 j hj B G hG
  have hLamPos8 := hs.eventually_lam_pos
  have ht := hs.t_pos
  have e₁ := hs.errorBound_pos (3 * b + 4)
  have e₂ := hs.errorBound_pos (2 * b)
  obtain ⟨P, hP, hPl, hPAux, hPe⟩ : ∃ P : ℝ, 1 ≤ P ∧ 12 * P * s.t ≤ s.lam ∧
      s.t ^ 2 = P * s.invLogPow (2 * b) ∧ 4 * P * s.invLogPow (3 * b + 4) ≤ s.invLogPow b := by
    have h := hs.t_pow_mul_errorBound_add (2 * b + 2) (b + 2)
    rw [show b + 2 + (2 * b + 2) = 3 * b + 4 by ring] at h
    have h' : s.t ^ (2 * b) * s.invLogPow (2 * b) = 1 := by simpa [Sc.invLogPow] using hs.t_pow_mul_errorBound_add (2 * b) 0
    have h₃ : s.t ^ (2 * b + 3) = s.t ^ (2 * b + 2) * s.t := by ring
    refine ⟨s.t ^ (2 * b + 2), one_le_pow₀ (by linarith [hs.t]), by linarith,
      by linear_combination (-s.t ^ 2) * h', by
        nlinarith [hs.hundred_mul_errorBound_le_of_lt (show b < b + 2 by omega), hs.errorBound_pos (b + 2)]⟩
  obtain ⟨M, hTwoPLtM, hMLeThreeP⟩ : ∃ M : ℕ, 2 * P < M ∧ (M : ℝ) ≤ 3 * P := ⟨⌊2 * P⌋₊ + 1, by
    push_cast; exact Nat.lt_floor_add_one _, by
      have := Nat.floor_le (by positivity : 0 ≤ 2 * P); push_cast; linarith⟩
  have hIterateBounds : ∀ i ≤ M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₂ + i * s.lam ^ C₁ ≤ s.lam ^ (C₁ + C₂ + 2) ∧
      ((i : ℝ) + 1) * s.invLogPow (3 * b + 4) ≤ s.invLogPow b := by
    intro i hi
    have hi : (i : ℝ) ≤ 3 * P := (Nat.cast_le.2 hi).trans hMLeThreeP
    have hILeLam : (i : ℝ) ≤ s.lam := by nlinarith [hs.t]
    have hD : (i : ℝ) * s.lam ^ C₁ ≤ s.lam ^ (C₁ + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right hILeLam (by positivity)
    have := hs.add_lam_pow_le_of_lt (a := C₂) (b := C₁ + 1) (m := C₁ + C₂ + 2) (by omega) (by omega)
    refine ⟨?_, by linarith, by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_right hi (by positivity : (0 : ℝ) ≤ 4 * s.lam * s.t),
      mul_le_mul_of_nonneg_right (show 2 ≤ s.lam by linarith [hs.hundred_le_lam]) (sq_nonneg s.lam)]
  obtain ⟨i, hi, y, hy, good⟩ := exists_of_finite_descent (M := M) (N₀ := (s.t * s.lam) ^ 2)
    (St := fun i y => SumProductState d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t))
      (s.lam ^ C₂ + i * s.lam ^ C₁) ((i + 1) * s.invLogPow (3 * b + 4))) (N := fun y : A.M.F => norm2 y ^ 2)
    (Good := fun y => HasLabelSymmetry B y G (s.invLogPow b) (3 * (s.invLogPow b * s.lam) + 1))
    (κ := s.invLogPow (2 * b) * s.lam ^ 2 / 2)
    (by positivity) (fun y => sq_nonneg _) (by nlinarith [mul_pos e₂ (pow_pos hLamPos8 2)])
    (by
      obtain ⟨y, hy, hn⟩ := hon 𝒮 j hj B G (offCoordinateLift_mono_error hG (hs.errorBound_antitone (le_max_right a₁ a₂)))
      exact ⟨y, sumProductState_mono hs hy (by simp) (by simp) (by simp),
        pow_le_pow_left₀ (normOf_nonneg _) hn 2⟩)
    (by
      intro i hi y hy hN
      obtain ⟨hR, hD, hE⟩ := hIterateBounds i hi.le
      obtain ⟨y', Ψ, -, hy', hn', hFiberEstimate4⟩ := hst 𝒮 j hj B G y _ _ _
        (offCoordinateLift_mono_error hG (hs.errorBound_antitone (le_max_left _ _))) hy hR (by linarith)
        (by linarith [hs.hundred_mul_errorBound_le_one hb]) (by nlinarith [normOf_nonneg y, mul_pos ht hLamPos8])
      by_cases small : Ψ ≤ (s.invLogPow b * s.lam) ^ 2
      · refine .inl (hFiberEstimate4.mono (hs.errorBound_antitone (by omega)) fun p hp => hp.trans ?_)
        linarith [(Real.sqrt_le_sqrt small).trans_eq (Real.sqrt_sq (mul_pos (hs.errorBound_pos b) hLamPos8).le)]
      refine .inr ⟨y', sumProductState_mono hs hy' (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith), ?_⟩
      have := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_le_of_lt (show 2 * b < 3 * b + 4 by omega))
        (sq_nonneg s.lam)
      have hInvLogScaleSq : (s.invLogPow b * s.lam) ^ 2 = s.invLogPow (2 * b) * s.lam ^ 2 := by unfold Sc.invLogPow; ring
      nlinarith)
  obtain ⟨hR, hD, hE⟩ := hIterateBounds i hi.le
  exact ⟨y, sumProductState_mono hs hy hR hD hE, good⟩

theorem eq_zero_of_zsmul_eq_zero {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, HasBoundedInputLifts d n C₀ j a c → ExplicitAbc d n C₀ j a' C' := by
  obtain ⟨a₀, hIterate⟩ := iterate hA h₀ (a' + 1) (Nat.succ_pos a')
  refine ⟨max a₀ (a' + 1), fun c => ?_⟩
  refine (hIterate c).imp fun C' hC' hS => ?_
  filter_upwards [offCoordinateLift_of_bounded_lifts h₀ hS, hC', remaining_condition (d := d) h₀, eventually_scale_bounds, eventually_mul_log_pow_le_lambda 10 a']
    with s hcZero hIterate hper hs hl 𝒮
  obtain ⟨B, G, hG⟩ := hcZero 𝒮
  obtain ⟨y, hy, hFiberEstimate4⟩ := hIterate 𝒮 j hj B G (offCoordinateLift_mono_error hG (hs.errorBound_antitone (le_max_left _ _)))
  have hLamPos8 := hs.eventually_lam_pos
  have hHundredMulScaleLe : 100 * (s.invLogPow (a' + 1) * s.lam) ≤ s.invLogPow a' * s.lam := by
    have := mul_le_mul_of_nonneg_right (hs.hundred_mul_errorBound_succ_le a') hLamPos8.le
    linarith
  have hTenLeScale : 10 ≤ s.invLogPow a' * s.lam := by
    have h1 : s.invLogPow a' * s.t ^ a' = 1 := by simpa [mul_comm, Sc.invLogPow] using hs.t_pow_mul_errorBound_add a' 0
    nlinarith [hs.errorBound_pos a']
  have hxl : s.invLogPow (a' + 1) * s.lam ≤ s.invLogPow a' * s.lam := by nlinarith [hs.errorBound_pos (a' + 1)]
  refine ⟨B.firstIndex, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ hG hy hFiberEstimate4).mono ?_
    fun p ⟨yo, sh, remaining_condition, controlled_approx_of_same_point⟩ => ⟨yo, sh.mono hxl, remaining_condition.mono ?_, controlled_approx_of_same_point.trans hxl⟩⟩
  · linarith [hs.hundred_mul_errorBound_succ_le a', hs.errorBound_antitone (le_max_right a₀ (a' + 1)), hs.errorBound_pos (a' + 1)]
  · nlinarith [mul_le_mul_of_nonneg_right (hs.errorBound_antitone (le_max_right a₀ (a' + 1))) hLamPos8.le]

end AuxiliaryTheory.PrimeCoordinates.ImportedChain
