/- Reading edition
Defines grid approximations of shifted rational points and proves they eventually exist,
controls the degree and reductions of generic fibre points, and bounds Galois displacement
by averaged sampling errors.
-/

module

public import P.AuxiliaryBounds.S.SuccessorChartGenericFiberBounds
public import P.PrimeCoordinates.S.SamplingCollisionsAndPrimeSpacedPairsPart2
public import P.AuxiliaryBounds.S.ScaleFilterNumericAsymptotics

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (IsRat ForMostGoodPrimes eventually_invPowers_pos_antitone eventually_scale_pos eventually_le_log norm_sample_filtration_eq)
export _root_.AuxiliaryTheory.PrimeCoordinates (mass_sub_eq_one exists_rat_approx_add_reduction reduction_genericFiber_close lipschitz_reduce)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.IsRat
export _root_.AuxiliaryTheory.PrimeCoordinates.IsRat (discretize)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.IsRat
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ForwardStep
export _root_.AuxiliaryTheory.PrimeCoordinates.ForwardStep (exists_prime_spaced_pair_rms_le)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ForwardStep
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ForwardStep
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.ForwardStep
open MetricCone GenericFiberSampling

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {C₀ : ℕ}

structure DiscreteShiftApproximation (d : DegreeTheory A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ)
    (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * s.t ≤ r * s.invLambdaPowNN 16
  high : (r : ℝ) * s.invLambdaPowNN 16 ≤ R + 3 * s.lam * s.t + s.invLambdaPow 16
  fin : A.isFiniteBasic z₀
  clippedFloor : IsDiscreteBounded z₀ (s.invLambdaPowNN 16) (r * s.invLambdaPowNN 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.mean2| ≤ 2 * s.invLambdaPow 16
  controlled_approx_of_same_point : dist z₀ (y ⊞₂ hiNNReal s.etaOfScale s.lam • G) ≤ 3 * s.invLambdaPow 16
  red : ForMostGoodPrimes (s.invLambdaPow 16) fun p : PowerOfTwoConstraints C₀ s.J =>
    dist (A.restrictValue p.1 z₀) (A.restrictValue p.1 y ⊞₂ hiNNReal s.etaOfScale s.lam • A.restrictValue p.1 G) ≤ 3 * s.invLambdaPow 16

theorem IsRat.radius_nonneg3 {y : A.M.F} {R D : ℝ} (h : IsRat d y R D) : 0 ≤ R := by
  by_contra hR
  have h₁ : ValuedLattice.val (⊤ : A.M.Sub Unit) = 1 := mass_sub_eq_one A
  rw [h.range.1.symm.trans (h.range.2 _ (by linarith)), CompleteValuedLattice.val_bot] at h₁
  exact zero_ne_one h₁

theorem exists_discrete_shift_approximation (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (c : ℕ) :
    ∃ C₁ : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, DiscreteShiftApproximation d C₀ s y G R (D + s.lam ^ C₁) r z₀ := by
  obtain ⟨C', hC'⟩ := exists_rat_approx_add_reduction hA h₀ (c + 16)
  refine ⟨c + C' + 3, ?_⟩
  filter_upwards [hC', eventually_scale_pos, eventually_le_log 4, eventually_le_lambda 4, eventually_invPowers_pos_antitone, eventually_mul_lambda_pow_le_J 1 (c + 2)]
    with s hMeasurable2 hp ht hl hti hIndexJ
  intro y G R D hy hG hR hD
  have hN := upper_scale_nn_le_two_mul_lam (s := s) (by linarith) (by linarith)
  have hT := hti.2.2.1 16
  have hOneLeT5 : s.invLambdaPow 16 ≤ 1 := by simpa [Sc.invLambdaPow] using hti.2.2.2 (Nat.zero_le 16)
  have hRatAux := IsRat.radius_nonneg3 hy
  have h0 : (0 : ℝ) ≤ s.lam := by linarith
  have hLamPowMono : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ (by linarith)
  have hc := pow_nonneg h0 c
  have e₁ : hiNNReal s.etaOfScale s.lam * (s.t + 1) ≤ s.lam ^ 3 := by
    nlinarith [mul_le_mul hN (show s.t + 1 ≤ 2 * s.lam by linarith) (by linarith) (by linarith)]
  have e₂ : hiNNReal s.etaOfScale s.lam * s.lam ^ c ≤ s.lam ^ (c + 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hN hc, mul_le_mul_of_nonneg_right hl hc,
      pow_add s.lam c 2]
  have hJLeCube := le_self_pow₀ (by linarith : 1 ≤ s.J) (show 3 ≠ 0 by norm_num)
  obtain ⟨u, hu, hdu, huSpec⟩ := hMeasurable2 y _ R _ D _ hy (hG.smul hA _) (hR.trans (hLamPowMono (by omega)))
    (e₁.trans (hLamPowMono (by omega))) (hD.trans hJLeCube) ((e₂.trans (by simpa using hIndexJ)).trans hJLeCube)
  have hx : 0 ≤ (R + 3 * s.lam * s.t) / s.invLambdaPow 16 := div_nonneg (by nlinarith) hT.le
  have hCeilMulLt := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one hx) hT
  rw [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at hCeilMulLt
  have hLeCeilMul := (div_le_iff₀ hT).1 (Nat.le_ceil ((R + 3 * s.lam * s.t) / s.invLambdaPow 16))
  generalize ⌈(R + 3 * s.lam * s.t) / s.invLambdaPow 16⌉₊ = r at hCeilMulLt hLeCeilMul
  obtain ⟨z₀, hfin, hZSpec, hDz, hDiscretizeBound, hIntegralZero⟩ := IsRat.discretize hA hu hT (R' := r * s.invLambdaPow 16) (by
    nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : 0 ≤ s.t + 1),
      mul_le_mul_of_nonneg_left ht h0])
  have hCoeCutWeight := coe_inv_lambda_pow_nn (s := s) (by linarith) 16
  have hInvLambdaPowLe := hti.2.2.2 (show 16 ≤ c + 16 by omega)
  refine ⟨r, z₀, by rwa [hCoeCutWeight], by rw [hCoeCutWeight]; exact hCeilMulLt.le, hfin, by rwa [hCoeCutWeight], ?_, hIntegralZero,
    (dist_triangle _ u _).trans (by linarith), huSpec.mono hInvLambdaPowLe fun p hq => ?_⟩
  · nlinarith [hLamPowMono (show c + 2 ≤ c + C' + 2 by omega), hLamPowMono (show C' ≤ c + C' + 2 by omega),
      pow_succ s.lam (c + C' + 2), mul_le_mul_of_nonneg_right hl (pow_nonneg h0 (c + C' + 2))]
  · rw [show A.restrictValue p.1 (hiNNReal s.etaOfScale s.lam • G) = hiNNReal s.etaOfScale s.lam • A.restrictValue p.1 G from
      Filtration2.map_smul2 ..] at hq
    linarith [lipschitz_reduce p.1 z₀ u, dist_triangle (A.restrictValue p.1 z₀) (A.restrictValue p.1 u)
      (A.restrictValue p.1 y ⊞₂ hiNNReal s.etaOfScale s.lam • A.restrictValue p.1 G)]

theorem eventually_generic_fiber_point_reduction (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.floorJPowTriple C₀ + 1) → RenamingGroup) (σ : Fin (2 * r) → Fin (s.floorJPowTriple C₀ + 1)), A.isFiniteBasic z₀ →
    IsDiscreteBounded z₀ (s.invLambdaPowNN 16) (r * s.invLambdaPowNN 16) → (r : ℝ) * s.invLambdaPowNN 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (succCast ℚ ∘ σ) →
    A.isFiniteBasic (genericFiberPoint A.mass (succCast ℚ) (s.invLambdaPowNN 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (genericFiberPoint A.mass (succCast ℚ) (s.invLambdaPowNN 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    ForMostGoodPrimes (s.invLambdaPow 21) fun p : PowerOfTwoConstraints C₀ s.J => Function.Injective (succCast (algClosureZMod p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : algClosureZMod p.1) ≠ succCast _ (σ v)) →
      dist (A.restrictValue p.1 (genericFiberPoint A.mass (succCast ℚ) (s.invLambdaPowNN 16) r (fun i => g i • z₀) σ x))
        (genericFiberPoint (A.res p.1).mass (succCast _) (s.invLambdaPowNN 16) r (fun i => g i • A.restrictValue p.1 z₀) σ x) ≤
          s.invLambdaPow 21 := by
  filter_upwards [eventually_radius_and_prime_bounds h₀, reduction_genericFiber_close hA h₀ 21, eventually_scale_pos, eventually_le_lambda (4 * C), eventually_invPowers_pos_antitone,
    eventually_mul_lambda_pow_le_J 1 16] with s hs hStep56 hp hBaseLe10 hti hIndexJ
  intro r z₀ g σ fin clippedFloor hr hD hinj
  obtain ⟨hRadialSpec, hRadialBound, -, -⟩ := hs r hr
  have hl : 0 < s.lam := by linarith
  have hCoeCutWeight := coe_inv_lambda_pow_nn hl.le 16
  have hT : s.invLambdaPow 16 * s.lam ^ 16 = 1 := by simpa [Sc.invLambdaPow] using inv_lambda_pow_add_mul_pow hl 0 16
  have hInvLambdaPowNonneg := (hti.2.2.1 16).le
  have hOneLeT5 : s.invLambdaPow 16 ≤ 1 := by simpa [Sc.invLambdaPow] using hti.2.2.2 (Nat.zero_le 16)
  have hScalePowPos : 0 < s.invLambdaPowNN 16 := by rw [← NNReal.coe_pos, hCoeCutWeight]; exact hti.2.2.1 16
  obtain ⟨hfin, hFiniteAux⟩ := generic_fiber_point_zero_finite_degree_le g hA hScalePowPos fin clippedFloor hinj
  refine ⟨hfin, hFiniteAux.trans ?_, ?_⟩
  · have h₁ : C * (2 * r) ^ 2 * Real.log (2 * (s.floorJPowTriple C₀ + 1) * (2 * r)) ≤
        C * (2 * s.lam ^ 20) ^ 2 * s.lam :=
      (mul_le_mul_of_nonneg_left hRadialBound (mul_nonneg hA.nonneg (sq_nonneg _))).trans
        (by have := hA.nonneg; gcongr)
    rw [hCoeCutWeight]
    nlinarith [mul_le_mul_of_nonneg_left h₁ hInvLambdaPowNonneg, congrArg (4 * C * s.lam ^ 25 * ·) hT,
      mul_le_mul_of_nonneg_right (hBaseLe10.trans (le_self_pow₀ (by linarith) (by norm_num : 17 ≠ 0)))
        (pow_pos hl 25).le]
  obtain ⟨hU, hsum⟩ := shifted_step_finite_and_degree_sum g (σ := σ) hA hScalePowPos fin clippedFloor
  obtain ⟨E, hE, hH, hESpec⟩ := exists_integral_support_data_of_chart hinj hU
  have hTotalRadius : E.degree2 = 2 * r := by simp [LocalModels.Data2.degree2, hE, chartData3]
  refine (hStep56 E ?_ ?_ ?_).mono le_rfl fun p hq h' x hx => ?_
  · rw [hTotalRadius]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 2 ≤ s.lam) (pow_pos hl 20).le,
      pow_succ s.lam 20]
  · rw [hTotalRadius, hH]; push_cast; exact hRadialBound.trans (le_self_pow₀ (by linarith) (by norm_num))
  · have e : ∑ v, d.D (E.z v) = s.lam ^ 16 * d.D z₀ := by
      rw [← hsum, ← mul_assoc, show s.lam ^ 16 * (s.invLambdaPowNN 16 : ℝ) = 1 by rw [hCoeCutWeight, mul_comm, hT],
        one_mul]; simp only [hE, chartData3]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hD (pow_pos hl 16).le, pow_le_pow_right₀
      (by linarith : 1 ≤ s.J) (show 3 ≤ 4 by norm_num), mul_le_mul_of_nonneg_right (one_mul
        (s.lam ^ 16) ▸ hIndexJ) (sq_nonneg s.J)]
  · exact (dist_reduce_generic_fiber_point_le g p.1 hinj h' hE hESpec hq x hx).trans
      (by rw [hCoeCutWeight]; exact mul_le_of_le_one_left (hti.2.2.1 21).le hOneLeT5)

theorem generic_fiber_point_orbit_estimate {K ι : Type} [Field K] [Infinite K] [Fintype ι] [Nonempty ι]
    {W : EquivariantModel K} (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (g : ι → RenamingGroup) (z₀ : W.M.F)
    (σ : Fin (2 * r) → ι) :
    let ξ := genericFiberPoint W.mass ν ϑ r (fun i => g i • z₀) σ
    (𝔼 i, dist (g i • z₀) (ξ (ν i)) ^ 2) =
      norm2 z₀ ^ 2 - norm2 (ξ 0) ^ 2 + 2 * (norm2 (ξ 0) ^ 2 - 𝔼 i, pairing2 (g i • z₀) (ξ (ν i))) := by
  intro ξ
  have hd : ∀ i, dist (g i • z₀) (ξ (ν i)) ^ 2 =
      norm2 z₀ ^ 2 + norm2 (ξ 0) ^ 2 - 2 * pairing2 (g i • z₀) (ξ (ν i)) := fun i => by
    rw [pairing2, norm_sample_filtration_eq W.mass σ (ν i) 0, show norm2 (g i • z₀) = norm2 z₀ by
      rw [norm2, norm2, ← (isometry_smul W.M.F (g i)).dist_eq z₀ 0, action_zero]]; ring
  simp_rw [hd]
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  ring

theorem dist_prime_smul_reduction_le_rms (P : Nat.Primes) {m k : ℕ} (hk : 8 * k ≤ (P : ℕ)) (hm : 4 * (P : ℕ) ≤ m + 1)
    {g : ℕ → RenamingGroup} (hg : ∀ v v', g (v + v') = g v * g v') (z₀ : A.M.F) (ξ : ℚ → A.M.F)
    (compositeMap : algClosureZMod P → (A.res P).M.F) (c : Fin k → algClosureZMod P) {δ : ℝ}
    (h : ∀ x : ℕ, (∀ v, (x : algClosureZMod P) ≠ c v) → dist (A.restrictValue P (ξ x)) (compositeMap x) ≤ δ) :
    dist (g P • A.restrictValue P z₀) (A.restrictValue P z₀) ≤
      3 * √(𝔼 i : Fin (m + 1), dist (g (i + 1) • z₀) (ξ (succCast ℚ i)) ^ 2) + 2 * δ := by
  obtain ⟨i, i', hi, hi', hf⟩ := exists_prime_spaced_pair_rms_le (K := algClosureZMod P) (P : ℕ) P.2.pos hk hm c
    fun j : Fin (m + 1) => dist (g (j + 1) • z₀) (ξ (succCast ℚ j))
  have hx : succCast (algClosureZMod P) i' = succCast (algClosureZMod P) i := by
    simp only [succCast]; push_cast [hi']; rw [CharP.cast_eq_zero (algClosureZMod P) (P : ℕ)]; ring
  have e₁ : dist (A.restrictValue P (ξ (succCast ℚ i))) (compositeMap (succCast _ i)) ≤ δ := h _ hi
  have e₂ : dist (compositeMap (succCast _ i)) (A.restrictValue P (ξ (succCast ℚ i'))) ≤ δ := by
    rw [dist_comm, ← hx]; exact h _ (show ∀ v, succCast (algClosureZMod P) i' ≠ c v from hx ▸ hi)
  rw [dist_comm, ← (isometry_smul _ (g (i + 1))).dist_eq, ← mul_smul, ← hg, ← add_right_comm, ← hi',
    ← reduce_smul_action, ← reduce_smul_action]
  linarith [dist_triangle4 (A.restrictValue P (g (i + 1) • z₀)) (A.restrictValue P (ξ (succCast ℚ i)))
    (A.restrictValue P (ξ (succCast ℚ i'))) (A.restrictValue P (g (i' + 1) • z₀)),
    dist_triangle (A.restrictValue P (ξ (succCast ℚ i))) (compositeMap (succCast _ i)) (A.restrictValue P (ξ (succCast ℚ i'))),
    lipschitz_reduce P (g (i + 1) • z₀) (ξ (succCast ℚ i)),
    lipschitz_reduce P (ξ (succCast ℚ i')) (g (i' + 1) • z₀), dist_comm (ξ (succCast ℚ i')) (g (i' + 1) • z₀)]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ForwardStep
