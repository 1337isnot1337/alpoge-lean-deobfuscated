/- Reading edition
Rewrites theta series with characteristics through shifted lattice indices. It bounds
fiber sizes and coefficients to show that theta constants, their derivatives, and the
scaled Jacobian have bounded cyclotomic Fourier expansions.
-/

module
public import P.AbelianHeights.B.BoundedCyclotomicFourierExpansions
public import P.AbelianHeights.D.DerivedThetaFourierExpansions
public import P.AbelianHeights.W.WeightedThetaSeriesDerivatives
public import P.AbelianHeights.T.ThetaRelationBudgets

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations

open Matrix Complex

variable {g M : ℕ}

private def scaledShiftedCoordinate2 (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def thetaFrequency (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (p : SymmetricIndex g) : ℤ :=
  scaledShiftedCoordinate2 M c n p.1.1 * scaledShiftedCoordinate2 M c n p.1.2

private def weightedThetaCoefficient2 (s : Multiset (Fin g)) (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : ℂ :=
  multisetMonomial s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
    thetaRootOfUnity M ^ (8 * ∑ j, scaledShiftedCoordinate2 M c n j * ((c.2 j : ℕ) : ℤ))

private theorem card_symmetric_index3 (g : ℕ) : Fintype.card (SymmetricIndex g) = normalizedDimensionGain g := by
  rw [normalizedDimensionGain, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem cast_scaled_shifted_coordinate (hM : 0 < M) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (j : Fin g) :
    (scaledShiftedCoordinate2 M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [scaledShiftedCoordinate2]
  push_cast
  field_simp

private theorem theta_frequency_admissible (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) :
    isAdmissibleFrequency (thetaFrequency M c n) := by
  intro p
  simp only [thetaFrequency, diagonalSymmetricIndex, abs_mul]
  have h := two_mul_le_add_sq |scaledShiftedCoordinate2 M c n p.1.1| |scaledShiftedCoordinate2 M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem shifted_index_diag (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (j : Fin g) :
    thetaFrequency M c n (diagonalSymmetricIndex j) = scaledShiftedCoordinate2 M c n j * scaledShiftedCoordinate2 M c n j :=
  rfl

private theorem shifted_sq_le_trace (M : ℕ) (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (j : Fin g) :
    scaledShiftedCoordinate2 M c n j * scaledShiftedCoordinate2 M c n j ≤ frequencyTrace (thetaFrequency M c n) :=
  Finset.single_le_sum (f := fun i => scaledShiftedCoordinate2 M c n i * scaledShiftedCoordinate2 M c n i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)

private theorem finite_theta_frequency_trace_le (hM : 0 < M) (c : ThetaCharacteristic g M) (B : ℕ) :
    {n : Fin g → ℤ | frequencyTrace (thetaFrequency M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : frequencyTrace (thetaFrequency M c n) ≤ B := hn
  have hj : ∀ j, scaledShiftedCoordinate2 M c n j * scaledShiftedCoordinate2 M c n j ≤ B := fun j =>
    (shifted_sq_le_trace M c n j).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := hj j
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    have h1 := Int.le_self_sq (scaledShiftedCoordinate2 M c n j)
    have h2 := Int.le_self_sq (-scaledShiftedCoordinate2 M c n j)
    simp only [scaledShiftedCoordinate2] at h h1 h2
    rcases le_or_gt 0 (n j) with hSign7 | hSign7
    · nlinarith [mul_le_mul_of_nonneg_right hM1 hSign7]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 hSign7.le]

private theorem weighted_fourier_term_eq_theta_term (hM : 0 < M) (s : Multiset (Fin g)) (c : ThetaCharacteristic g M)
    (n : Fin g → ℤ) (x : ExtendedSymmetricIndex g → ℂ) :
    weightedThetaCoefficient2 s M c n * homogeneousFourierTerm M 0 (thetaFrequency M c n) x =
      multisetMonomial s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        thetaExpTerm (symmetricMatrixOfCoordinates x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := cast_scaled_shifted_coordinate hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (thetaFrequency M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [thetaFrequency, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, scaledShiftedCoordinate2 M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [weightedThetaCoefficient2, homogeneousFourierTerm, thetaExpTerm, symmetricMatrixOfCoordinates, quadForm_symmetricMatrixOfCoords, pow_zero, one_mul,
    Complex.exp_add, thetaRootOfUnity, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

private theorem has_sum_theta_derivative_series (hM : 0 < M) (s : Multiset (Fin g)) (c : ThetaCharacteristic g M)
    (x : siegelChartOpen g) :
    HasSum (fun n => weightedThetaCoefficient2 s M c n * homogeneousFourierTerm M 0 (thetaFrequency M c n) x.1) ((derivedThetaFunction s M c).1 x) ∧
      Summable fun n => ‖weightedThetaCoefficient2 s M c n * homogeneousFourierTerm M 0 (thetaFrequency M c n) x.1‖ := by
  have hs := summable_norm_weighted_term s (τ := symmetricMatrixOfCoordinates x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [weighted_fourier_term_eq_theta_term hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem root_zpow_eq_mod (hM : 0 < M) (e : ℤ) :
    thetaRootOfUnity M ^ e = thetaRootOfUnity M ^ (e % (8 * M ^ 2 : ℕ)).toNat := by
  have h1 : thetaRootOfUnity M ^ (8 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [thetaRootOfUnity, ← Complex.exp_nat_mul]
    have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
      push_cast
      field_simp
    rw [h, Complex.exp_two_pi_mul_I]
  have h0 : thetaRootOfUnity M ≠ 0 := Complex.exp_ne_zero _
  have hN : ((8 * M ^ 2 : ℕ) : ℤ) ≠ 0 := by positivity
  have hk : (((e % (8 * M ^ 2 : ℕ)).toNat : ℕ) : ℤ) = e % (8 * M ^ 2 : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN)
  conv_lhs => rw [← Int.emod_add_mul_ediv e (8 * M ^ 2 : ℕ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, h1, _root_.one_zpow, mul_one]
  conv_lhs => rw [← hk, zpow_natCast]

private theorem eq_of_mul_self_eq_same_sign {s s' : ℤ} (h : s * s = s' * s') (hs : 0 ≤ s ↔ 0 ≤ s') : s = s' := by
  rcases mul_self_eq_mul_self_iff.1 h with h | h
  · exact h
  · rcases le_or_gt 0 s with h0 | h0
    · have := hs.1 h0
      omega
    · have h1 : s' < 0 := by
        by_contra h1
        exact absurd (hs.2 (not_lt.1 h1)) (not_le.2 h0)
      omega

private theorem card_filter_shifted_index_le (hM : 0 < M) (c : ThetaCharacteristic g M) (S : Finset (Fin g → ℤ))
    (m : SymmetricIndex g → ℤ) : (S.filter fun n => thetaFrequency M c n = m).card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ scaledShiftedCoordinate2 M c n j))
    (s := S.filter fun n => thetaFrequency M c n = m) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa using h
  · intro n hn n' hn' hsg
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn')).2
    funext j
    have hsq : scaledShiftedCoordinate2 M c n j * scaledShiftedCoordinate2 M c n j = scaledShiftedCoordinate2 M c n' j * scaledShiftedCoordinate2 M c n' j := by
      rw [← shifted_index_diag, ← shifted_index_diag, h1, h2]
    have hs := congrFun hsg j
    simp only [decide_eq_decide] at hs
    have hs' := eq_of_mul_self_eq_same_sign hsq hs
    simp only [scaledShiftedCoordinate2] at hs'
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem bounded_expansion_of_series (hM : 0 < M) (c : ThetaCharacteristic g M) {d K E : ℕ} {F : SiegelChartAlgebra g}
    (a : (Fin g → ℤ) → ℂ) (w e : (Fin g → ℤ) → ℤ) (ha : ∀ n, a n = (w n : ℂ) * thetaRootOfUnity M ^ e n)
    (hw : ∀ n, |w n| ≤ K * ((frequencyTrace (thetaFrequency M c n)).toNat + 1) ^ E)
    (hF : ∀ x : siegelChartOpen g, HasSum (fun n => a n * homogeneousFourierTerm M d (thetaFrequency M c n) x.1) (F.1 x) ∧
      Summable fun n => ‖a n * homogeneousFourierTerm M d (thetaFrequency M c n) x.1‖)
    (hd : isHomogeneousInScale d F) : hasBoundedCyclotomicExpansion M d (2 ^ g * K) E F := by
  classical
  have hm := theta_frequency_admissible M c
  have hfin : ∀ D B : ℕ, {n | (fun _ => d) n ≤ D ∧ frequencyTrace (thetaFrequency M c n) ≤ B}.Finite :=
    fun D B => (finite_theta_frequency_trace_le hM c B).subset fun n hn => hn.2
  refine ⟨⟨Fin g → ℤ, fun _ => d, thetaFrequency M c, a, fun _ => trivial, hm, hfin, hF⟩, hd, fun m => ?_⟩
  rw [fourier_coeff_eq_tsum_matching (d := fun _ => d) hM hm hfin hF]
  set S := (finite_theta_frequency_trace_le hM c (frequencyTrace m).toNat).toFinset.filter
    (fun n => thetaFrequency M c n = m) with hS
  have hsum : (∑' n, if d = d ∧ thetaFrequency M c n = m then a n else 0) = ∑ n ∈ S, a n := by
    rw [tsum_eq_sum (s := S) ?_]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [ite_eq_left_iff]
      exact fun h => absurd ⟨rfl, (Finset.mem_filter.1 hn).2⟩ h
    · intro n hn
      rw [ite_eq_right_iff]
      rintro ⟨-, h⟩
      refine absurd ?_ hn
      refine Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ?_, h⟩
      show frequencyTrace (thetaFrequency M c n) ≤ _
      rw [h]
      exact Int.self_le_toNat _
  have hr : ∀ n, (e n % (8 * M ^ 2 : ℕ)).toNat < 8 * M ^ 2 := by
    intro n
    have hpos : 0 < 8 * M ^ 2 := by positivity
    generalize 8 * M ^ 2 = N at hpos ⊢
    have h0 : (0 : ℤ) < N := by exact_mod_cast hpos
    have := Int.emod_lt_of_pos (e n) h0
    have := Int.emod_nonneg (e n) h0.ne'
    omega
  let r : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n => ⟨(e n % (8 * M ^ 2 : ℕ)).toNat, hr n⟩
  refine ⟨fun j => ∑ n ∈ S with r n = j, w n, ?_, ?_⟩
  · rw [hsum]
    have hj : ∀ j : Fin (8 * M ^ 2), ((∑ n ∈ S with r n = j, w n : ℤ) : ℂ) * thetaRootOfUnity M ^ (j : ℕ) =
        ∑ n ∈ S with r n = j, (w n : ℂ) * thetaRootOfUnity M ^ (r n : ℕ) := by
      intro j
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.1 hn).2]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_fiberwise]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ha, root_zpow_eq_mod hM]
  · have hcard := card_filter_shifted_index_le hM c
      (finite_theta_frequency_trace_le hM c (frequencyTrace m).toNat).toFinset m
    rw [← hS] at hcard
    calc ∑ j, |∑ n ∈ S with r n = j, w n| ≤ ∑ j, ∑ n ∈ S with r n = j, |w n| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |w n| := Finset.sum_fiberwise S r _
      _ ≤ ∑ n ∈ S, (K * ((frequencyTrace m).toNat + 1) ^ E : ℤ) := Finset.sum_le_sum fun n hn => by
          have h := hw n
          rwa [(Finset.mem_filter.1 hn).2] at h
      _ = S.card * (K * ((frequencyTrace m).toNat + 1) ^ E : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ g * (K * ((frequencyTrace m).toNat + 1) ^ E : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcard
      _ = _ := by push_cast; ring

private theorem abs_shifted_le_trace_succ (c : ThetaCharacteristic g M) (n : Fin g → ℤ) (j : Fin g) :
    |scaledShiftedCoordinate2 M c n j| ≤ ((frequencyTrace (thetaFrequency M c n)).toNat : ℤ) + 1 := by
  have h1 := shifted_sq_le_trace M c n j
  have h2 := Int.self_le_toNat (frequencyTrace (thetaFrequency M c n))
  have h3 : |scaledShiftedCoordinate2 M c n j| ≤ scaledShiftedCoordinate2 M c n j * scaledShiftedCoordinate2 M c n j := by
    rw [← abs_mul_abs_self]
    rcases (abs_nonneg (scaledShiftedCoordinate2 M c n j)).eq_or_lt with h | h
    · rw [← h]
      simp
    · nlinarith
  linarith

private theorem bounded_expansion_derivative_theta (hM : 0 < M) (c : ThetaCharacteristic g M) (j : Fin g) :
    hasBoundedCyclotomicExpansion M 0 (2 ^ g * 1) 1 ((M : ℂ) • derivedThetaFunction {j} M c) := by
  refine bounded_expansion_of_series hM c (fun n => (M : ℂ) * weightedThetaCoefficient2 {j} M c n) (fun n => scaledShiftedCoordinate2 M c n j)
    (fun n => 8 * ∑ i, scaledShiftedCoordinate2 M c n i * ((c.2 i : ℕ) : ℤ)) (fun n => ?_) (fun n => ?_) (fun x => ?_) ?_
  · simp only [weightedThetaCoefficient2, multisetMonomial, Multiset.map_singleton, Multiset.prod_singleton]
    rw [cast_scaled_shifted_coordinate hM]
    ring
  · simpa using abs_shifted_le_trace_succ c n j
  · obtain ⟨h1, h2⟩ := has_sum_theta_derivative_series hM {j} c x
    have hWitness : ((M : ℂ) • derivedThetaFunction {j} M c).1 x = M * (derivedThetaFunction {j} M c).1 x := rfl
    refine ⟨?_, ?_⟩
    · rw [hWitness]
      simpa only [mul_assoc] using h1.mul_left (M : ℂ)
    · simpa only [mul_assoc, norm_mul] using h2.mul_left ‖(M : ℂ)‖
  · refine ⟨fun τ => (M : ℂ) * weightedThetaSeries2 {j} M τ 0 c, fun x => ?_⟩
    rw [pow_zero, one_mul]
    rfl

theorem bounded_expansion_theta_constant (hM : 0 < M) (c : ThetaCharacteristic g M) : hasBoundedCyclotomicExpansion M 1 (2 ^ g) 0 (thetaGenerator M c) := by
  have h := bounded_expansion_of_series (d := 1) (K := 1) (E := 0) (F := thetaGenerator M c) hM c (weightedThetaCoefficient2 0 M c)
    (fun _ => 1) (fun n => 8 * ∑ j, scaledShiftedCoordinate2 M c n j * ((c.2 j : ℕ) : ℤ))
    (fun n => by simp [weightedThetaCoefficient2, multisetMonomial]) (fun n => by simp) (fun x => ?_)
    (scaled_theta_constant_homogeneous M c)
  · simpa using h
  · obtain ⟨h1, h2⟩ := has_sum_theta_derivative_series hM 0 c x
    have hWitness : (thetaGenerator M c).1 x = x.1 none * (derivedThetaFunction 0 M c).1 x := rfl
    have ht : ∀ n, weightedThetaCoefficient2 0 M c n * homogeneousFourierTerm M 1 (thetaFrequency M c n) x.1 =
        x.1 none * (weightedThetaCoefficient2 0 M c n * homogeneousFourierTerm M 0 (thetaFrequency M c n) x.1) := fun n => by
      simp only [homogeneousFourierTerm, pow_one, pow_zero]
      ring
    refine ⟨?_, (h2.mul_left ‖x.1 none‖).congr fun n => by rw [ht]; exact (norm_mul _ _).symm⟩
    rw [hWitness]
    convert h1.mul_left (x.1 none) using 1
    funext n
    exact ht n

theorem bounded_expansion_jacobian (hM : 0 < M) (E : Fin g → ThetaCharacteristic g M) :
    hasBoundedCyclotomicExpansion M (g + 2) (jacobianHeightConst g) (jacobianExponent g) (((M : ℂ) ^ g) • scaledGradientDet M E) := by
  classical
  set A : Matrix (Fin g) (Fin g) (SiegelChartAlgebra g) := Matrix.of fun i j => derivedThetaFunction {j} M (E i) with hA
  have heq : ((M : ℂ) ^ g) • scaledGradientDet M E = scaleCoordinate2 g ^ (g + 2) * ((M : ℂ) • A).det := by
    rw [Matrix.det_smul_of_tower, Fintype.card_fin, mul_smul_comm]
    rfl
  have hFactorialEstimate : hasBoundedCyclotomicExpansion M 0 (g.factorial * (2 ^ normalizedDimensionGain g * (2 ^ g * 1)) ^ g) (g * (1 + normalizedDimensionGain g))
      ((M : ℂ) • A).det := by
    rw [Matrix.det_apply]
    have h := bounded_expansion_sum (M := M) (s := (Finset.univ : Finset (Equiv.Perm (Fin g)))) (d := 0)
      (E := g * (1 + normalizedDimensionGain g)) (H := fun _ => (2 ^ normalizedDimensionGain g * (2 ^ g * 1)) ^ g)
      (F := fun σ => Equiv.Perm.sign σ • ∏ i, ((M : ℂ) • A) (σ i) i) (hF := fun σ _ => ?_)
    · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using h
    · have hp := bounded_expansion_prod hM (Finset.univ : Finset (Fin g)) (fun _ => 0) (fun _ => 2 ^ g * 1) (fun _ => 1)
        (fun i => ((M : ℂ) • A) (σ i) i) fun i _ => bounded_expansion_derivative_theta hM (E (σ i)) i
      simp only [Finset.sum_const_zero, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, card_symmetric_index3] at hp
      have hz := hp.int_smul2 (Equiv.Perm.sign σ : ℤ)
      rw [Int.units_natAbs, one_mul, Int.cast_smul_eq_zsmul, ← Units.smul_def] at hz
      exact hz
  have hPowerProductBound := ((bounded_expansion_scale_coordinate (g := g) hM).pow hM (g + 2)).mul hM hFactorialEstimate
  rw [card_symmetric_index3] at hPowerProductBound
  have hd : 1 * (g + 2) + 0 = g + 2 := by ring
  rw [hd] at hPowerProductBound
  rw [heq]
  refine hPowerProductBound.mono ?_ ?_
  · rw [jacobianHeightConst]
    have h1 : 2 ^ normalizedDimensionGain g * (2 ^ normalizedDimensionGain g * 1) ^ (g + 2) * (g.factorial * (2 ^ normalizedDimensionGain g * (2 ^ g * 1)) ^ g) =
        g.factorial * 2 ^ (normalizedDimensionGain g + normalizedDimensionGain g * (g + 2) + (normalizedDimensionGain g + g) * g) := by
      ring
    rw [h1]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (g * g)]))
  · rw [jacobianExponent]
    nlinarith [Nat.zero_le (g * normalizedDimensionGain g)]

end ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations
