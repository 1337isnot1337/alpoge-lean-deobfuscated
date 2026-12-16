/- Reading edition
Combines scale estimates and reduction properties to approximate points, box sums,
averages and fiber points by rational elements whose reductions modulo most good primes
stay close to the originals.
-/

module

public import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.Auxiliary.F.FiltrationDiscretizationEstimates

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ}

private theorem exceptionRate_eventually_bounds (k : ℝ) (c : ℕ) :
    ∀ᶠ s : Sc in scaleFilter, 0 < s.invLambdaPow (c + 1) ∧ k * s.invLambdaPow (c + 1) ≤ s.invLambdaPow c ∧ s.invLambdaPow c ≤ 1 := by
  filter_upwards [eventually_lambda_power_absorption k 0 c, eventually_le_lambda 1, eventually_invPowers_pos_antitone] with s h h1 ⟨_, _, h0, _⟩
  exact ⟨h0 _, (by simpa using h),
    pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h1)⟩
private theorem mostPrimes_of_log_weighted_sum {C₀ : ℕ} (h₀ : 10 ≤ C₀) (b c : ℕ) : ∀ᶠ s : Sc in scaleFilter,
    ∀ f : Nat.Primes → ℝ, (∀ P, 0 ≤ f P) →
    (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ s.J ^ 6) →
    ForMostGoodPrimes (s.invLambdaPow c) fun p : PowerOfTwoConstraints C₀ s.J => s.lam ^ b * f p.1 ≤ s.invLambdaPow c ^ 2 := by
  filter_upwards [eventually_J_pow_nine_le_primeCount h₀, eventually_mul_lambda_pow_le_J 2 (b + 3 * c), eventually_le_J 1, eventually_le_lambda 1, eventually_invPowers_pos_antitone]
    with s hn hIndexJ hJ1 hOneLe23 ⟨_, _, h0, _⟩ f hf hT
  have := h0 c
  have hx : s.invLambdaPow c * s.invLambdaPow c ^ 2 * s.lam ^ (b + 3 * c) = s.lam ^ b := by
    rw [Sc.invLambdaPow, inv_pow]; field_simp; ring
  refine ForMostGoodPrimes.of_log_weighted_sum_bound (fun P => s.lam ^ b * f P) (fun P => mul_nonneg (by positivity) (hf P))
    (B := s.lam ^ b * s.J ^ 6) (by positivity) (fun T => ?_) ?_
  · simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hT T) (by positivity)
  have := mul_le_mul_of_nonneg_left (hIndexJ.trans (le_self_pow₀ hJ1 (by norm_num : 3 ≠ 0)))
    (by positivity : 0 ≤ s.invLambdaPow c * s.invLambdaPow c ^ 2 * s.J ^ 6)
  have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ s.invLambdaPow c * s.invLambdaPow c ^ 2)
  rw [← hx]
  linarith
private theorem dist_box_le_add_of_dist_le {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {a b c x : X} {e f : ℝ}
    (h : dist a (b ⊞₂ x) ≤ e) (h' : dist b c ≤ f) : dist a (c ⊞₂ x) ≤ e + f := by
  linarith [dist_triangle a (b ⊞₂ x) (c ⊞₂ x), dist_box_eq_of_compatible b x c x, dist_self x]
variable (hA : DegreeEstimates d C) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include hA
private theorem exists_rat_approx_of_adapted (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ x : PartitionPath CoordSlot, x.IsFinitelyAdapted →
    norm2 (A.F x) ^ 2 ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ 1) ∧ dist w (A.F x) ≤ s.invLambdaPow c := by
  filter_upwards [eventually_dist_truncate_le_rate (c + 1), eventually_le_log 400, eventually_mul_log_pow_le_lambda 1 2, eventually_mul_log_pow_le_lambda (2 * C) 1, exceptionRate_eventually_bounds 2 c,
    eventually_le_lambda 1] with s hDistBound2 ht hScaleAux24 hFibreCondition ⟨hδ, h2, h1⟩ hOneLe23 x hx hn
  have hC := hA.nonneg
  have hNormBound := normOf_nonneg (A.F x)
  have hn' : norm2 (A.F x) ≤ s.t := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ) = s.t ^ 2 - 1 := ⟨⟨_, by nlinarith⟩, rfl⟩
  have hsq : √s.t ≤ s.t / 20 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have cl := hDistBound2 (A.F x) a (gaussian_moments_of_adapted hx)
    (by linarith [le_self_pow₀ (n := c + 1) hOneLe23 (by omega)])
    (calc 10 * √s.t * norm2 (A.F x) ≤ 10 * (s.t / 20) * s.t := by gcongr
      _ ≤ a := by nlinarith)
  obtain ⟨fin, hD⟩ := hA.scaledPartitionFamily x _ 0 hδ a hx
  have hr := Filtration2.dist_discretize_le (θ := 0) hδ (A.F x)
  rw [mass_sub_eq_one A, Real.sqrt_one, mul_one] at hr
  set y := (A.F x).discretize _ 0 hδ
  have l := (Filtration2.lipschitz_truncate a).dist_le_mul y (A.F x)
  rw [NNReal.coe_one, one_mul] at l
  have hm := dist_truncation_le (mass_sub_eq_one A) (y.truncate2 a) (A.toEquivariantModel.degree_norm_embed hx).1
  have hy : dist (y.truncate2 a) (A.F x) ≤ 2 * s.invLambdaPow (c + 1) := by
    linarith [dist_triangle (y.truncate2 a) ((A.F x).truncate2 a) (A.F x), dist_comm (A.F x) y,
      dist_comm (A.F x) ((A.F x).truncate2 a)]
  refine ⟨_, (IsRat.center2 hA fin (isBoundedBy_truncate a _)).mono (by linarith [hm.2])
    (hD.trans (by nlinarith)), hm.1.trans (by linarith)⟩
theorem exists_rat_approx_partitionElement (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ {Γ : Type} (Z : SampleDomain → Γ), Loc Z →
    H Z ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (partitionValue A.toEquivariantModel Z) ≤ s.invLambdaPow c := by
  exact ⟨1, (exists_rat_approx_of_adapted hA c).mono fun s hs _ Z hZProp hH =>
    hs _ (partitionPath_isAdapted hZProp) ((normFromZero_partitionElement_sq (W := A.toEquivariantModel) hZProp).trans_le hH)⟩
theorem exists_rat_approx_indexElement (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ I : Finset CoordSlot, H (restrictTo I) ≤ s.t ^ 2 →
    ∃ w, IsRat d w (s.t ^ 2) (s.lam ^ C') ∧ dist w (indexElement A.toEquivariantModel I) ≤ s.invLambdaPow c := by
  exact ⟨1, (exists_rat_approx_of_adapted hA c).mono fun s hs I hI =>
    hs _ (negStep_top_adapted I) ((indexElement_moments_and_norm_sq (W := A.toEquivariantModel) I).2.trans_le hI)⟩
include h₀
private theorem exists_perturbed_pair_reduction (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ (y z : A.M.F) (R R' B B' : ℝ),
    IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 → ∃ y' z' : A.M.F,
      dist y' y ≤ 2 * s.invLambdaPow (c + 1) ∧ dist z' z ≤ 2 * s.invLambdaPow (c + 1) ∧ A.isFiniteBasic (y' ⊞₂ z') ∧
      IsBoundedBy (y' ⊞₂ z') (R + R' + 4 * s.invLambdaPow (c + 1)) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + s.lam ^ (3 * c + 2) ∧
      ForMostGoodPrimes (s.invLambdaPow (c + 1)) fun p : PowerOfTwoConstraints C₀ s.J =>
        dist (A.restrictValue p.1 (y' ⊞₂ z')) (A.restrictValue p.1 y' ⊞₂ A.restrictValue p.1 z') ≤ s.invLambdaPow (c + 1) ∧
        dist y' z' ≤ dist (A.restrictValue p.1 y') (A.restrictValue p.1 z') + s.invLambdaPow (c + 1) := by
  filter_upwards [mostPrimes_of_log_weighted_sum h₀ (c + 1) (c + 1), eventually_le_lambda (18 * C + 24), eventually_mul_lambda_pow_le_J 1 (3 * c + 2),
    eventually_le_J 2, exceptionRate_eventually_bounds 1 c] with s hM hl hIndexJ hJ2 ⟨hδ, h1, hDistConeLe⟩ y z R R' B B' hy hz hR hR' hB hB'
  have hC := hA.nonneg
  have hOneLe23 : 1 ≤ s.lam := by linarith
  have hL : 1 ≤ s.lam ^ c := one_le_pow₀ hOneLe23
  have hX : (0 : ℝ) ≤ s.lam ^ (3 * c + 1) := by positivity
  obtain ⟨y', z', f, hDegY4, hDist7, fin, pieceRange, hD, hSecondD, fs, hf⟩ :=
    exists_approximants_reduction_bounds hA hy hz hδ (S := 3 * s.lam ^ c) (by linarith) (by linarith)
  have hH : C * (3 * s.lam ^ c) * (2 * (3 * s.lam ^ c) / s.invLambdaPow (c + 1)) ≤ s.lam ^ (3 * c + 2) := by
    rw [Sc.invLambdaPow, inv_pow, div_inv_eq_mul]
    linarith [mul_le_mul_of_nonneg_right hl hX, show C * (3 * s.lam ^ c) *
      (2 * (3 * s.lam ^ c) * s.lam ^ (c + 1)) = 18 * C * s.lam ^ (3 * c + 1) by ring,
      show s.lam ^ (3 * c + 2) = s.lam * s.lam ^ (3 * c + 1) by ring]
  have hJLeCube : s.J ≤ s.J ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  refine ⟨y', z', hDegY4, hDist7, fin, pieceRange, hD.trans (by linarith), (hM f hSecondD fun T => (fs T).trans
    (by nlinarith [pow_le_pow_left₀ (by norm_num) hJ2 3])).mono le_rfl fun p hp => ?_⟩
  obtain ⟨e1, e2⟩ := hf p.1
  have hTenPowNineLe := (mul_le_mul_of_nonneg_right (show 8 * (3 * s.lam ^ c) ≤ s.lam ^ (c + 1) by
    rw [pow_succ]; nlinarith) (hSecondD p.1)).trans hp
  exact ⟨(pow_le_pow_iff_left₀ dist_nonneg hδ.le two_ne_zero).1 (e1.trans hTenPowNineLe),
    by nlinarith [dist_nonneg (x := y') (y := z'), dist_nonneg (x := A.restrictValue p.1 y') (y := A.restrictValue
      p.1 z')]⟩
theorem exists_rat_approx_add_reduction (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (y z : A.M.F) (R R' B B' : ℝ),
    IsRat d y R B → IsRat d z R' B' →
    R ≤ s.lam ^ c → R' ≤ s.lam ^ c → B ≤ s.J ^ 3 → B' ≤ s.J ^ 3 →
    ∃ w, IsRat d w (R + R' + 1) (B + B' + s.lam ^ C') ∧ dist w (y ⊞₂ z) ≤ s.invLambdaPow c ∧
      ForMostGoodPrimes (s.invLambdaPow c) fun p : PowerOfTwoConstraints C₀ s.J => dist (A.restrictValue p.1 w) (A.restrictValue p.1 y ⊞₂ A.restrictValue p.1 z)
        ≤ s.invLambdaPow c := by
  refine ⟨3 * c + 2, ?_⟩
  filter_upwards [exists_perturbed_pair_reduction hA h₀ c, exceptionRate_eventually_bounds 9 c] with s hs ⟨hδ, hTenPowNineLe, h1⟩ y z R R' B B' hy hz hR hR'
    hB hB'
  obtain ⟨y', z', hDegY4, hDist7, fin, pieceRange, hD, hM⟩ := hs y z R R' B B' hy hz hR hR' hB hB'
  have m : |(y' ⊞₂ z').mean2| ≤ 4 * s.invLambdaPow (c + 1) := by
    rw [Filtration2.degree_box]
    linarith [abs_add_le y'.mean2 z'.mean2, (dist_truncation_le (mass_sub_eq_one A) y' hy.mean).2,
      (dist_truncation_le (mass_sub_eq_one A) z' hz.mean).2]
  have sh : dist (y' ⊞₂ z').center2 (y' ⊞₂ z') ≤ 4 * s.invLambdaPow (c + 1) :=
    ((Filtration2.dist_translate_self (mass_sub_eq_one A) _ _).trans (abs_neg _)).le.trans m
  refine ⟨_, (IsRat.center2 hA fin pieceRange).mono (by linarith) hD, ?_, hM.mono (by linarith) fun p hp => ?_⟩
  · linarith [dist_triangle (y' ⊞₂ z').center2 (y' ⊞₂ z') (y ⊞₂ z), dist_box_eq_of_compatible y' z' y z]
  · refine (dist_triangle4 _ (A.restrictValue p.1 (y' ⊞₂ z')) (A.restrictValue p.1 y' ⊞₂ A.restrictValue p.1 z') _).trans ?_
    linarith [hp.1, (lipschitz_reduce p.1 _ _).trans sh, (dist_box_eq_of_compatible _ _ _ _).trans
      (add_le_add ((lipschitz_reduce p.1 _ _).trans hDegY4) ((lipschitz_reduce p.1 _ _).trans hDist7))]
private theorem exists_rat_approx_boxSum (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ),
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (N * (R + 1)) (N * (B + s.lam ^ C')) ∧
      dist w (boxSum u N) ≤ N * s.invLambdaPow (2 * c + 1) ∧
      ForMostGoodPrimes (N * s.invLambdaPow (2 * c + 1)) fun p : PowerOfTwoConstraints C₀ s.J =>
        dist (A.restrictValue p.1 w) (boxSum (fun i => A.restrictValue p.1 (u i)) N) ≤ N * s.invLambdaPow (2 * c + 1) := by
  obtain ⟨C', hC'⟩ := exists_rat_approx_add_reduction hA h₀ (2 * c + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_le_lambda 2, eventually_mul_lambda_pow_le_J 4 c, eventually_mul_lambda_pow_le_J 2 (c + C'), eventually_le_J 1] with s hs hl hLambdaPowLeJ hJ2 hJ1
    u N R B hu hN hR hB
  have hL : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have hJLeCube : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ1 (by norm_num)
  induction N with
  | zero =>
    refine ⟨0, (by simpa using IsRat.topPath hA), (by simp [boxSum]),
      ForMostGoodPrimes.of_forall2 (by simp) fun p => ?_⟩
    simp only [boxSum, Nat.cast_zero, zero_mul]
    exact ((degree_reduce p.1 0).2.trans (dist_self _)).le
  | succ n ih =>
    have hn' : (n : ℝ) + 1 ≤ s.lam ^ c := by exact_mod_cast hN
    obtain ⟨w, hw, hWitnessBound3, hWitnessEstimate⟩ := ih (fun i hi => hu i (by omega)) (by linarith)
    have hu' := hu n (by omega)
    have hRNonneg : 0 ≤ R := hu'.range.radius_nonneg2 (mass_sub_eq_one A)
    have hB0 : 0 ≤ B := (d.D_nonneg hu'.fin).trans hu'.ht
    obtain ⟨w', hw', hwAux, hwSpec⟩ := hs w (u n) _ R _ B hw hu'
      (by rw [pow_succ, two_mul, pow_add, mul_assoc]; gcongr <;>
        linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s.lam ^ c)])
      (hR.trans (pow_le_pow_right₀ (by linarith) (by omega)))
      (calc (n : ℝ) * (B + s.lam ^ C')
            ≤ s.lam ^ c * (2 * s.J ^ 2 + s.lam ^ C') := by gcongr; linarith
        _ ≤ s.J ^ 3 := by
          linarith [pow_add s.lam c C', mul_le_mul_of_nonneg_right hLambdaPowLeJ (sq_nonneg s.J)])
      (by linarith [mul_le_mul_of_nonneg_right (show 2 ≤ s.J by linarith) (sq_nonneg s.J)])
    refine ⟨w', hw'.mono (by push_cast; linarith) (by push_cast; linarith), ?_,
      (hwSpec.conj2 hWitnessEstimate).mono (by push_cast; linarith) fun p hp => ?_⟩ <;>
      simp only [boxSum] <;> push_cast
    · linarith [dist_box_le_add_of_dist_le hwAux hWitnessBound3]
    · linarith [dist_box_le_add_of_dist_le hp.1 hp.2]
theorem exists_rat_approx_boxAverage (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (u : ℕ → A.M.F) (N : ℕ) (R B : ℝ), 0 < N →
    (∀ i < N, IsRat d (u i) R B) → (N : ℝ) ≤ s.lam ^ c → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (boxAverage u N) ≤ s.invLambdaPow c ∧
      ForMostGoodPrimes (s.invLambdaPow c) fun p : PowerOfTwoConstraints C₀ s.J => dist (A.restrictValue p.1 w) (boxAverage (fun i => A.restrictValue p.1 (u i)) N) ≤
        s.invLambdaPow c := by
  obtain ⟨C', hC'⟩ := exists_rat_approx_boxSum hA h₀ c
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_lambda_power_absorption 1 c c, eventually_invPowers_pos_antitone] with s hs hti ⟨_, _, hpos, anti⟩ u N R B hN hu hInputBound3
    hR hB
  obtain ⟨w, hw, hWitnessBound3, hWitnessEstimate⟩ := hs u N R B hu hInputBound3 hR hB
  have e : ((N : ℝ≥0)⁻¹ : ℝ≥0) * (N : ℝ) = 1 := by
    push_cast; exact inv_mul_cancel₀ (Nat.cast_pos.2 hN).ne'
  have sc : ∀ x : ℝ, x ≤ N * s.invLambdaPow (2 * c + 1) → ((N : ℝ≥0)⁻¹ : ℝ≥0) * x ≤ s.invLambdaPow c := fun x hx =>
    (mul_le_mul_of_nonneg_left hx (by positivity)).trans
      (by rw [← mul_assoc, e, one_mul]; exact anti (by omega))
  refine ⟨_, (hw.smul hA (N : ℝ≥0)⁻¹).mono (by rw [← mul_assoc, e, one_mul])
    (by rw [← mul_assoc, e, one_mul]), (MetricCone.dist_smul_smul _ _ _).trans_le (sc _ hWitnessBound3),
    hWitnessEstimate.mono (by rw [two_mul]; nlinarith [hpos (c + c + 1)]) fun p hp => ?_⟩
  rw [ArithmeticModel.reduce_smul]
  exact (MetricCone.dist_smul_smul _ _ _).trans_le (sc _ hp)
theorem dist_le_reduced_dist_mostPrimes (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ (y z : A.M.F) (R B : ℝ), IsRat d y R B →
    IsRat d z R B →
    R ≤ s.lam ^ c → B ≤ s.J ^ 3 →
    ForMostGoodPrimes (s.invLambdaPow c) fun p : PowerOfTwoConstraints C₀ s.J => dist y z ≤ dist (A.restrictValue p.1 y) (A.restrictValue p.1 z) + s.invLambdaPow c := by
  filter_upwards [exists_perturbed_pair_reduction hA h₀ c, exceptionRate_eventually_bounds 9 c] with s hs ⟨hδ, hTenPowNineLe, _⟩ y z R B hy hz hR hB
  obtain ⟨y', z', hDegY4, hDist7, -, -, -, hM⟩ := hs y z R R B B hy hz hR hR hB hB
  refine hM.mono (by linarith) fun p hp => ?_
  linarith [hp.2, dist_triangle4 y y' z' z, dist_comm y y', dist_comm z z', lipschitz_reduce p.1 y' y,
    lipschitz_reduce p.1 z z', dist_triangle4 (A.restrictValue p.1 y') (A.restrictValue p.1 y) (A.restrictValue p.1 z) (A.restrictValue p.1 z')]
theorem reduction_genericFiber_close (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k), (E.degree2 : ℝ) ≤ s.lam ^ c →
    Real.log (2 * E.H * E.degree2) ≤ s.lam ^ c → ∑ v, d.D (E.z v) ≤ s.J ^ 4 →
    ForMostGoodPrimes (s.invLambdaPow c) fun p : PowerOfTwoConstraints C₀ s.J => ∀ E' : LocalModels.Data2 (A.res p.1).M k, E.IsReduction p.1 E' →
      ∀ x : ℤ × ℤ, E'.IsAdapted (x.1, x.2) →
      dist (A.restrictValue p.1 (E.eval2 (intPairToRat x))) (E'.eval2 (x.1, x.2)) ≤ s.invLambdaPow c := by
  filter_upwards [mostPrimes_of_log_weighted_sum h₀ (c + 1) c, eventually_le_lambda 4, eventually_mul_lambda_pow_le_J 4 c, eventually_mul_lambda_pow_le_J (4 * C) (4 * c), eventually_le_J 2,
    eventually_invPowers_pos_antitone] with s hM hl hIndexJ hJC hJ2 ⟨_, _, hti, _⟩ k E hR hLogBound28 hD
  obtain ⟨reductionDefect, e0, hDefectBound, hDefectAux⟩ := hA.goodReduction E
  have hC := hA.nonneg
  refine (hM reductionDefect e0 fun T => (hDefectBound T).trans ?_).mono le_rfl fun p hp E' hEReduction x hx =>
    (pow_le_pow_iff_left₀ dist_nonneg (hti c).le two_ne_zero).1
      (((hDefectAux p.1 E' hEReduction).2 x hx).trans (le_trans ?_ hp))
  · have h1 : C * (E.degree2 : ℝ) ^ 2 * Real.log (2 * E.H * E.degree2) ≤ C * (s.lam ^ c) ^ 2 * s.lam ^ c :=
      (mul_le_mul_of_nonneg_left hLogBound28 (by positivity)).trans (by gcongr)
    have := mul_le_mul_of_nonneg_left (add_le_add hD h1) (by positivity : 0 ≤ 2 * (E.degree2 : ℝ))
    have := mul_le_mul_of_nonneg_right (show 2 * (E.degree2 : ℝ) ≤ 2 * s.lam ^ c by linarith)
      (by positivity : 0 ≤ s.J ^ 4 + C * (s.lam ^ c) ^ 2 * s.lam ^ c)
    have := mul_le_mul_of_nonneg_right hIndexJ (by positivity : 0 ≤ s.J ^ 4)
    have := mul_le_mul_of_nonneg_left hJ2 (by positivity : 0 ≤ s.J ^ 5)
    have := le_self_pow₀ (n := 5) (by linarith : 1 ≤ s.J) (by norm_num)
    linarith [show C * (s.lam ^ c) ^ 2 * s.lam ^ c * s.lam ^ c = C * s.lam ^ (4 * c) by ring,
      show s.J ^ 6 = s.J ^ 5 * s.J by ring]
  · refine mul_le_mul_of_nonneg_right ?_ (e0 _)
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ s.lam ^ c)]
end AuxiliaryTheory.PrimeCoordinates
