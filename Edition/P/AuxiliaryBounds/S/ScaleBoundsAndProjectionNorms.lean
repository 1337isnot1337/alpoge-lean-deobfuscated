/- Reading edition
Computes the logarithmic size of a two-index set as log q + log q′, shows projection onto
fixed points never increases the norm, and bounds rational approximations along a scale
family.
-/

module

public import P.AuxiliaryBounds.T.ThreePointChartDataAtSix

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (neg2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (entropy_le_of_measurable signedStep_eq eventually_lambda_power_absorption exists_rat_approx_add_reduction exists_rat_approx_indexElement reduce_indexElement)
export _root_.AuxiliaryTheory.PrimeCoordinates (indexElement_moments_and_norm_sq coordinate_restriction_nondegenerate)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
export _root_.AuxiliaryTheory.PrimeCoordinates.Sc (etaOfScale)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Lift
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone

section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
theorem entropy_restrict_eq_log_add_log : H (restrictTo B.I) = Real.log q + Real.log q' := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  have u := B.exists_uniform_multiplier_of_lifts h h'
  have e : H (restrictTo B.I) = H (pair2 B.X B.Y) :=
    le_antisymm (entropy_le_of_measurable u.1 (B.pair_index_mutual_dependence h h').2) (entropy_le_of_measurable (coordinate_restriction_nondegenerate _).1 (B.pair_index_mutual_dependence h h').1)
  rw [e, u.H, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense]
theorem cut_box_at_six_eq_stabilizer_proj (hp : 7 ≤ p) (θ : ℝ≥0) {z : W.M.F} (hz : Invariant2 (pair2 B.X B.Y) z) : cutOutBoxInterpolation θ B z =
    stabilizerProj (restrictTo B.I) (hDataZ p (fun v => (interpolationNodes v : ℤ)) (fun v => B.g (interpolationNodes v) • z) 6 ⊞₂ θ • indexElement W B.I) := by
  have fix : ∀ v, Invariant2 (restrictTo B.I) (B.g (interpolationNodes v) • z) := fun v => (hz.smul _).mono fun ω ω' e => by
    obtain ⟨ex, hSndEq⟩ := Prod.ext_iff.1 ((B.pair_index_mutual_dependence h h').1 ω ω' e)
    change (rename2 _ B.X ω, rename2 _ B.Y ω) = (rename2 _ B.X ω', rename2 _ B.Y ω')
    rw [B.hRenameShift, B.rename_invariant]
    simp only [shift2, lift2, show coord2 q B.firstIndex ω = _ from ex, show coord2 q' B.secondIndex ω = _ from hSndEq]
  rw [cutOutBoxInterpolation, signedStep_eq (B := SignedDigitExpansion.copySupport B.I) (ker_restrict _) (fixed_by_stabilizer_fibre_interp_int (injective_cast_interpolation_nodes hp) fix 6), SignedDigitExpansion.neg2, SignedDigitExpansion.copySupport,
    one_smul]

end Shadow

theorem norm_stabilizer_proj_le {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type} (Z : SampleDomain → Γ) (u : W.M.F) :
    norm2 (stabilizerProj Z u) ≤ norm2 u := by
  have cc := (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone Z).2
  have z0 : stabilizerProj Z (0 : W.M.F) = 0 := CompleteCATZeroSpace.proj_eq_self cc fun g _ => action_zero g
  have := (CompleteCATZeroSpace.lipschitz_proj cc).dist_le_mul u 0
  rw [NNReal.coe_one, one_mul] at this
  change dist (stabilizerProj Z u) (stabilizerProj Z 0) ≤ dist u 0 at this
  simpa [norm2, z0] using this

theorem upper_level_le_two_mul_lam {s : Sc} (h : 0 ≤ s.lam) : (cutScale s.etaOfScale s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.etaOfScale := by unfold Sc.etaOfScale; positivity
  rw [cutScale, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by linarith)

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {C₀ : ℕ}

theorem exists_rat_projected_fibre_interp_lift (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset CoordSlot) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) →
    R ≤ s.lam ^ c → D ≤ s.J → H (restrictTo I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      norm2 w ≤ ∑ v, norm2 (y v) + 2 * s.lam * √(H (restrictTo I)) + 8 ∧
      ForMostGoodPrimes (s.invLambdaPow c) fun p : PowerOfTwoConstraints C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.restrictValue p.1 w) (hDataZ (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (interpolationNodes v : ℤ)) yb 6 ⊞₂
          θ • indexElement (A.res p.1) I) ≤ ∑ v, dist (A.restrictValue p.1 (y v)) (yb v) + 15 := by
  obtain ⟨C₁, hPos⟩ := exists_rat_fibre_interp_lift hA h₀ (c + 1)
  obtain ⟨C₂, neg⟩ := exists_rat_approx_indexElement hA (c + 2)
  obtain ⟨C₃, box⟩ := exists_rat_approx_add_reduction hA h₀ (c + 4)
  refine ⟨C₁ + C₂ + C₃ + 5, ?_⟩
  filter_upwards [hPos, neg, box, eventually_scale_pos, eventually_le_lambda 18, eventually_mul_lambda_pow_le_J 2 (C₁ + C₂ + 1), eventually_lambda_power_absorption 2 0 c,
    eventually_lambda_power_absorption 2 1 c, eventually_invPowers_pos_antitone] with s hPos neg box ⟨t2, hTLeL, hLamPowLeJ2⟩ hEighteenLeLam hLambdaBound11 ti1 ti2 ⟨_, _, tpos, hInvLambdaPowAntitone⟩
    y R D I θ hy hR hD hH hθ
  replace ti1 : 2 * s.invLambdaPow (c + 1) ≤ s.invLambdaPow c := by simpa using ti1
  replace ti2 : 2 * s.lam * s.invLambdaPow (c + 2) ≤ s.invLambdaPow c := by simpa using ti2
  have hLamPowMono : ∀ a b, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun a b => pow_le_pow_right₀ (by linarith)
  have hInvLamPowLeOne : s.invLambdaPow c ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have lc := hLamPowMono 0 c c.zero_le
  have hThetaNonneg : (0 : ℝ) ≤ θ := θ.2
  have hThetaTSqLe : (θ : ℝ) * s.t ^ 2 ≤ 2 * s.lam * s.t ^ 2 := by gcongr
  have hTwoLamTSqLeLamFourth : 2 * s.lam * s.t ^ 2 ≤ s.lam ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hTLeL 2) (by positivity :
      (0 : ℝ) ≤ 2 * s.lam), mul_le_mul_of_nonneg_right hEighteenLeLam (by positivity : (0 : ℝ) ≤ s.lam ^ 3)]
  have hEighteenLeLamFourth : 18 ≤ s.lam ^ 4 := hEighteenLeLam.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hFourJLeJCube : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul hLamPowLeJ2 hLamPowLeJ2 (by linarith) (by linarith)]
  obtain ⟨w₁, r₁, n₁, m₁⟩ := hPos y R D hy (hR.trans (hLamPowMono _ _ (by omega))) hD
  obtain ⟨w₂, r₂, d₂⟩ := neg I hH
  have hThetaLamPowLe : (θ : ℝ) * s.lam ^ C₂ ≤ 2 * s.lam ^ (C₂ + 1) := by
    rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < s.lam) C₂]
  obtain ⟨w, r, hBoxSpec, m⟩ := box w₁ (θ • w₂) _ _ _ _ r₁ (r₂.smul hA θ)
    (by rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left hEighteenLeLamFourth (by linarith : 0 ≤ s.lam ^ c)])
    (by rw [pow_add]; nlinarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ s.lam ^ 4) lc])
    (by nlinarith [hLamPowMono C₁ (C₁ + C₂ + 1) (by omega)])
    (by nlinarith [hLamPowMono (C₂ + 1) (C₁ + C₂ + 1) (by omega)])
  have nn : norm2 (indexElement A.toEquivariantModel I) = √(H (restrictTo I)) := by
    rw [← (indexElement_moments_and_norm_sq (W := A.toEquivariantModel) I).2, Real.sqrt_sq (normOf_nonneg _)]
  have nb := dist_triangle_left (w₁ ⊞₂ θ • w₂) 0 w₁
  have n₂ := dist_triangle w₂ (indexElement A.toEquivariantModel I) 0
  have n₀ := dist_triangle w (w₁ ⊞₂ θ • w₂) 0
  rw [dist_self_box] at nb
  change norm2 _ ≤ norm2 (θ • w₂) + norm2 _ at nb
  change norm2 w₂ ≤ _ + norm2 _ at n₂
  change norm2 w ≤ _ + norm2 _ at n₀
  rw [normOf_smul] at nb
  have e2 := mul_le_mul_of_nonneg_right hθ (tpos (c + 2)).le
  have hInvLamPowLe : s.invLambdaPow (c + 4) ≤ s.invLambdaPow (c + 1) := hInvLambdaPowAntitone (by omega)
  refine ⟨w, r.mono (by linarith) ?_, ?_, (m₁.conj2 m).mono (by linarith) fun p ⟨h1, h2⟩ yb => ?_⟩
  · rw [show C₁ + C₂ + C₃ + 5 = C₁ + C₂ + C₃ + 1 + 4 by omega, pow_add]
    linarith [mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ s.lam ^ 4)
      (by positivity : (0 : ℝ) ≤ s.lam ^ (C₁ + C₂ + C₃ + 1)),
      hLamPowMono C₁ (C₁ + C₂ + C₃ + 1) (by omega), hLamPowMono (C₂ + 1) (C₁ + C₂ + C₃ + 1) (by omega),
      hLamPowMono C₃ (C₁ + C₂ + C₃ + 1) (by omega)]
  · have hScaledSumLe := mul_le_mul_of_nonneg_left (n₂.trans (add_le_add d₂ nn.le)) hThetaNonneg
    rw [mul_add] at hScaledSumLe
    linarith [mul_le_mul_of_nonneg_right hθ (Real.sqrt_nonneg (H (restrictTo I)))]
  · have e1 : dist (A.restrictValue p.1 (θ • w₂)) (θ • indexElement (A.res p.1) I) ≤ θ * s.invLambdaPow (c + 2) := by
      rw [ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, ← reduce_indexElement]
      exact mul_le_mul_of_nonneg_left ((lipschitz_reduce _ _ _).trans d₂) hThetaNonneg
    have k := add_le_add (h1 yb) e1
    refine (dist_triangle _ _ _).trans ((add_le_add h2 (dist_box_eq_of_compatible _ _ _ _)).trans ?_)
    linarith only [k, hInvLamPowLe, ti1, ti2, e2, hInvLamPowLeOne]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Lift
