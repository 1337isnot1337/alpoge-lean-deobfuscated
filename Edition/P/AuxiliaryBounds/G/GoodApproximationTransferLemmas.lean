/- Reading edition
Defines good approximation through imported transfer sites, proving isometry and linearity
of transfer, monotonicity, equivariance, stability under coordinate changes, and existence
of rational approximants near projections.
-/

module

public import P.AuxiliaryBounds.E.EntropyContinuityAndBoxCutEstimates
import P.PrimeCoordinates.F.FiniteStabilizerProjectionSampling
import P.AuxiliaryBounds.S.ScaleBoundsAndProjectionNorms
import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
import P.Auxiliary.D.DimensionPreservingHomTransfer
import P.Auxiliary.F.FiltrationSupportAndDensity

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (SizeParams coord_dependsOn_singleton dist_truncation_le eventually_dist_truncate_le_rate eventually_goodPrimeCount_pos fixed_polar_iff_fixed_proj_eq_zero)
export _root_.AuxiliaryTheory.PrimeCoordinates (polar_of_firstMoment_eq_zero norm_mapFiltration goodPrimeCount partitionPath_isAdapted negStep_top_adapted stabilizer_proj_const)
export _root_.AuxiliaryTheory.PrimeCoordinates (reduce_smul_action)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SizeParams
export _root_.AuxiliaryTheory.PrimeCoordinates.SizeParams (hat)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SizeParams
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Lift
export _root_.AuxiliaryTheory.PrimeCoordinates.Lift (eventually_dist_stabilizerProj_le finite_finiteStabilizer exists_rat_subgroupProj_approx subgroupProj dist_subgroupProj_le finiteStabilizer)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Lift
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TowerApproximation
export _root_.AuxiliaryTheory.PrimeCoordinates.TowerApproximation (event_measure_le_add_of_imp_or)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.TowerApproximation
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ForMostGoodPrimes
export _root_.AuxiliaryTheory.PrimeCoordinates.ForMostGoodPrimes (exists_of_lt_one mono)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ForMostGoodPrimes
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.PowerOfTwoConstraints
export _root_.AuxiliaryTheory.PrimeCoordinates.PowerOfTwoConstraints (finite_pairs)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.PowerOfTwoConstraints
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}

abbrev StructuralData (A : ArithmeticModel) (n C₀ : ℕ) (s : Sc) :=
  ∀ p : PowerOfTwoConstraints C₀ s.J, DenseTowerRealization (p := p.1) (A.res p.1) n s.lam s.etaOfScale
def ApproximatesForMostGoodPrimes {s : Sc} (𝒮 : StructuralData A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : PowerOfTwoConstraints C₀ s.J, (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : SampleDomain → ℤ) : Prop :=
  ForMostGoodPrimes ς fun p => ∀ E, PrimePowerApproximation s E V → dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (x p E)) ≤ e

section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {ambient : ResidueClosureModel p} {lam η : ℝ} (S : DenseTowerRealization ambient n lam η)
theorem DenseTowerRealization.dist_shift_increment (x y : S.W.M.F) : dist (S.shiftIncrement x) (S.shiftIncrement y) = dist x y :=
  (FiniteRankModel.isometry_isoTransfer S.φ S.size2).dist_eq x y
theorem DenseTowerRealization.shift_increment_box (x y : S.W.M.F) : S.shiftIncrement (x ⊞₂ y) = S.shiftIncrement x ⊞₂ S.shiftIncrement y :=
  FiniteRankModel.isoTransfer_add _ _ x y
theorem DenseTowerRealization.shift_increment_smul (c : ℝ≥0) (x : S.W.M.F) : S.shiftIncrement (c • x) = c • S.shiftIncrement x :=
  FiniteRankModel.isoTransfer_smul _ _ c x
theorem DenseTowerRealization.shift_increment_renaming_smul (g : RenamingGroup) (x : S.W.M.F) : S.shiftIncrement (g • x) = g • S.shiftIncrement x :=
  S.shift_increment_renaming_smul2 g x
theorem DenseTowerRealization.shift_increment_truncate (a : ℝ≥0) (x : S.W.M.F) : S.shiftIncrement (x.truncate2 a) = (S.shiftIncrement x).truncate2 a :=
  FiniteRankModel.isoTransfer_truncate _ _ a x
theorem DenseTowerRealization.shift_increment_first_moment_and_norm (x : S.W.M.F) : (S.shiftIncrement x).mean2 = x.mean2 ∧ norm2 (S.shiftIncrement x) = norm2 x :=
  ⟨FiniteRankModel.firstMoment_mapFiltration _ _ x, norm_mapFiltration _ _ x⟩
theorem DenseTowerRealization.shift_increment_zero : S.shiftIncrement 0 = 0 :=
  FiniteRankModel.isoTransfer_zero _ _
theorem DenseTowerRealization.pushforward_partition_element {Γ : Type} {Z : SampleDomain → Γ} (h : Loc Z) : S.shiftIncrement (partitionValue S.W Z) = partitionValue ambient Z :=
  S.transfer_eq _ (partitionPath_isAdapted h)
theorem DenseTowerRealization.shift_increment_index_element (I : Finset CoordSlot) : S.shiftIncrement (indexElement S.W I) = indexElement ambient I :=
  S.transfer_eq _ (negStep_top_adapted I)
theorem DenseTowerRealization.shift_increment_proj_fixed_set (Γ : Subgroup RenamingGroup) [Finite Γ] (x : S.W.M.F) :
    S.shiftIncrement (CompleteCATZeroSpace.proj {y | ∀ g ∈ Γ, g • y = y} x) =
      CompleteCATZeroSpace.proj {y | ∀ g ∈ Γ, g • y = y} (S.shiftIncrement x) := by
  have := Fintype.ofFinite Γ
  have : IsIsometricSMul Γ S.W.M.F := ⟨fun g : Γ => isometry_smul _ (g : RenamingGroup)⟩
  have : IsIsometricSMul Γ ambient.M.F := ⟨fun g : Γ => isometry_smul _ (g : RenamingGroup)⟩
  have e : ∀ (X : Type) [MulAction RenamingGroup X],
      {y : X | ∀ g ∈ Γ, g • y = y} = MulAction.fixedPoints Γ X :=
    fun _ _ => Set.ext fun y => ⟨fun h g => h g.1 g.2, fun h g hg => h ⟨g, hg⟩⟩
  have h1 : ∑ _g ∈ (Finset.univ : Finset Γ), (1 / Fintype.card Γ : ℝ) = 1 := by simp
  rw [e, e, ← CompleteCATZeroSpace.orbit_barycenter_eq_proj_fixedPoints x, ← CompleteCATZeroSpace.orbit_barycenter_eq_proj_fixedPoints (S.shiftIncrement x)]
  refine (CompleteCATZeroSpace.isometry_barycenter _ _ _ (fun _ _ => by positivity) h1
    (FiniteRankModel.isometry_isoTransfer S.φ S.size2)).trans ?_
  congr 1
  funext g
  exact S.shift_increment_renaming_smul2 (g : RenamingGroup) x
theorem DenseTowerRealization.shift_increment_fibre_interp_int {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (z : Fin k → S.W.M.F) (s : ℤ) : S.shiftIncrement (hDataZ p c z s) = hDataZ p c (fun v => S.shiftIncrement (z v)) s :=
  (map_filtration_of_dim_preserving p hc S.φ S.size2 z s).symm
end Inc

namespace ApproximatesForMostGoodPrimes
variable {s : Sc} {𝒮 : StructuralData A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : PowerOfTwoConstraints C₀ s.J, (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : SampleDomain → ℤ}
theorem mono (h : ApproximatesForMostGoodPrimes 𝒮 ς e y x V) {upperScale2 e' : ℝ} (hScaleLe27 : ς ≤ upperScale2) (he : e ≤ e') :
    ApproximatesForMostGoodPrimes 𝒮 upperScale2 e' y x V :=
  ForMostGoodPrimes.mono h hScaleLe27 fun _ hp E hE => (hp E hE).trans he
theorem g (h : ApproximatesForMostGoodPrimes 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : RenamingGroup) :
    ApproximatesForMostGoodPrimes 𝒮 ς e (g • y) x (rename2 g V) :=
  ForMostGoodPrimes.mono h le_rfl fun p hp E hE => by
    have hat : PrimePowerApproximation s (rename2 g⁻¹ E) V := by simpa only [EquivariantPartitions.inv_rename_cancel] using hE.rename2 (hV.rename2 g) g⁻¹
    rw [← EquivariantPartitions.rename_inv_cancel g E, ← hx p g _ hat.1, DenseTowerRealization.shift_increment_renaming_smul, reduce_smul_action, _root_.dist_smul]
    exact hp _ hat
end ApproximatesForMostGoodPrimes
private theorem eventually_log_card_zmod_pow_le (n C₀ : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ p : PowerOfTwoConstraints C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [eventually_le_log 1, eventually_mul_log_pow_le_lambda (n * (C₀ + 1)) 1, eventually_mul_lambda_pow_le_J 1 1, eventually_le_J 1] with s ht hl hIndexJ hJ1 p
  have hJPos : 0 < s.J := by linarith
  have lp : Real.log (p.1 : ℕ) ≤ Real.log 2 + C₀ * s.t := by
    rw [Sc.t, ← Real.log_pow, ← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  nlinarith [Real.log_two_lt_d9, mul_le_mul_of_nonneg_left lp (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
set_option linter.unusedVariables false in
theorem approximation_of_small_disagreement (h₀ : 10 ≤ C₀) (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (ς e : ℝ)
    (y : A.M.F) x (V V' : SampleDomain → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (partitionValue (𝒮 p).W)) → SizeParams s n C₀ V' →
    prob (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → ApproximatesForMostGoodPrimes 𝒮 ς e y x V →
    ApproximatesForMostGoodPrimes 𝒮 ς (e + s.invLambdaPow c) y x V' := by
  filter_upwards [eventually_le_J 4, eventually_le_lambda 4, eventually_entropy_error_le (c + 1), eventually_log_card_zmod_pow_le n C₀, eventually_invPowers_pos_antitone] with
    s hIndexJ hl conditionalEntropy_le_error_bound card ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx hV' hElim h
  refine ForMostGoodPrimes.mono h le_rfl fun p hp E hE => ?_
  obtain ⟨E₁, u₁, h₁⟩ := hV'.2 p
  have i : s.J⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) hIndexJ
  have i0 : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  have k : 4 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4 := by rw [pow_succ]; nlinarith [pow_nonneg i0 4]
  have hat : PrimePowerApproximation s E₁ V :=
    ⟨u₁, (TowerApproximation.event_measure_le_add_of_imp_or h₁ hElim fun ω a b => by simp_all [project2]).trans (by linarith)⟩
  have F : EquivariantPartitions.EntropyBound (ZMod ((p.1 : ℕ) ^ n)) (2 * s.J⁻¹ ^ 4) (s.invLambdaPow c) :=
    ⟨by nlinarith [pow_le_pow_left₀ i0 i 4], (mul_le_mul_of_nonneg_right
      (hl.trans (le_self_pow₀ (by linarith) (by omega))) (Real.sqrt_nonneg _)).trans
      ((conditionalEntropy_le_error_bound _ _ (by positivity) (by rw [pow_succ]; nlinarith [pow_nonneg i0 3]) (card p)).trans
        (anti (by omega)))⟩
  have := F.dist_le_of_le (ϱ := 1) (hx p).1 (by simpa only [one_smul] using (hx p).2) u₁ hE.1
    (EquivariantPartitions.primePowerApprox_disagree_le ⟨u₁, h₁.trans (by linarith [pow_nonneg i0 5])⟩ hE)
  rw [NNReal.coe_one, one_mul] at this
  linarith [dist_triangle (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (x p E₁)) ((𝒮 p).shiftIncrement (x p E)),
    DenseTowerRealization.dist_shift_increment (𝒮 p) (x p E₁) (x p E), hp E₁ hat]
variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem eventually_exists_rat_reduced_radius (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x
    (V : SampleDomain → ℤ), (∀ p E, Uniform2 E → HasGaussianMoments (x p E) ∧ norm2 (x p E) ≤ 1 ∧ (x p E).mean2 = 0) →
    SizeParams s n C₀ V → ς < 1 → e ≤ 1 / 2 → IsRat d y R B → ApproximatesForMostGoodPrimes 𝒮 ς e y x V →
    ∃ y', IsRat d y' (s.t + 1) B ∧ ApproximatesForMostGoodPrimes 𝒮 ς (e + s.invLambdaPow c) y' x V := by
  filter_upwards [eventually_scale_pos, eventually_le_log 100, eventually_le_lambda 2, eventually_dist_truncate_le_rate (c + 1), SizeParams.hat, eventually_goodPrimeCount_pos h₀,
    eventually_invPowers_pos_antitone] with
    s ⟨_, hLower31, _⟩ hPowLe52 hScaleAux24 clip eventually_sizeParams_of_large_radius goodPrimeCount ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx hV hScaleLe27 he hy h
  set a := s.t.toNNReal
  have ha : (a : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  have t1 : s.invLambdaPow (c + 1) ≤ 1 / 2 := (anti (by omega : 1 ≤ c + 1)).trans
    (by rw [Sc.invLambdaPow, pow_one, inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
  have hTenLeSqrtT : 10 ≤ √s.t := (Real.le_sqrt' (by norm_num)).2 (by norm_num; linarith)
  have step : ∀ p E, PrimePowerApproximation s E V → dist (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (x p E)) ≤ e →
      dist (A.restrictValue p.1 (y.truncate2 a).center2) ((𝒮 p).shiftIncrement (x p E)) ≤ e + s.invLambdaPow (c + 1) ∧
        |(y.truncate2 a).mean2| ≤ e + s.invLambdaPow (c + 1) := by
    intro p E hE hd
    obtain ⟨sg, n1, m0⟩ := hx p E hE.1
    have k := dist_truncation_le (show mass2 ((A.res p.1).M.Sub Unit) = 1 from (A.res p.1).mass)
      ((A.restrictValue p.1 y).truncate2 a) ((((𝒮 p).shift_increment_first_moment_and_norm _).1).trans m0)
    have q := clip (x p E) a sg
      (by rw [ha, pow_succ]; nlinarith [one_le_pow₀ (by linarith : 1 ≤ s.lam) (n := c)])
      (by rw [ha]; nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ s.t), normOf_nonneg (x p E)])
    rw [← DenseTowerRealization.dist_shift_increment (𝒮 p), DenseTowerRealization.shift_increment_truncate, dist_comm] at q
    have l := (Filtration2.lipschitz_truncate a).dist_le_mul (A.restrictValue p.1 y) ((𝒮 p).shiftIncrement (x p E))
    rw [Lift.reduce_centered, ArithmeticModel.reduce_truncate, ← (degree_reduce p.1 (y.truncate2 a)).1, ArithmeticModel.reduce_truncate]
    simp only [NNReal.coe_one, one_mul] at l
    constructor <;> linarith [k.1, k.2,
      dist_triangle ((A.restrictValue p.1 y).truncate2 a) (((𝒮 p).shiftIncrement (x p E)).truncate2 a) ((𝒮 p).shiftIncrement (x p E))]
  obtain ⟨p, hp⟩ := ForMostGoodPrimes.exists_of_lt_one h hScaleLe27 goodPrimeCount
  obtain ⟨E, hE⟩ := eventually_sizeParams_of_large_radius hV p
  have := (step p E hE (hp E hE)).2
  exact ⟨_, (hy.truncate2 hA a).mono (by rw [ha]; linarith) le_rfl, ForMostGoodPrimes.mono h le_rfl fun p hp E hE =>
    (step p E hE (hp E hE)).1.trans (by linarith [anti (by omega : c ≤ c + 1)])⟩
theorem exists_rat_stabilizer_proj_approximation (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) {Γ : Type} (Z : SampleDomain → Γ)
    (v : A.M.F) (R B : ℝ) (localPoints : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c →
    B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (stabilizerProj Z v) ≤ s.invLambdaPow c ∧ ForMostGoodPrimes (s.invLambdaPow c) fun p =>
      dist (A.restrictValue p.1 w) ((𝒮 p).shiftIncrement (stabilizerProj Z (localPoints p))) ≤
        dist (A.restrictValue p.1 v) ((𝒮 p).shiftIncrement (localPoints p)) + s.invLambdaPow c := by
  obtain ⟨C', hC'⟩ := Lift.exists_rat_subgroupProj_approx hA h₀ (c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_le_lambda 1, eventually_lambda_power_absorption 3 0 c, eventually_invPowers_pos_antitone] with
    s mean hl hDistComm ⟨_, _, pos, anti⟩ 𝒮 Γ Z v R B localPoints hDataZ hWitness hR hB
  have := PowerOfTwoConstraints.finite_pairs C₀ s.J
  obtain ⟨I, hI, hIp⟩ := ((Lift.eventually_dist_stabilizerProj_le hDataZ v (pos (c + 2))).and
    (Filter.eventually_all.2 fun p => Lift.eventually_dist_stabilizerProj_le hDataZ (localPoints p) (pos (c + 2)))).exists
  have := Lift.finite_finiteStabilizer Z I
  obtain ⟨w, hw, d₁, hDist21⟩ :=
    mean (Lift.finiteStabilizer Z I) v R B hWitness (hR.trans (pow_le_pow_right₀ hl (by omega))) hB
  simp only [pow_zero, mul_one, add_zero] at hDistComm
  have := anti (by omega : c + 1 ≤ c + 2)
  refine ⟨w, hw, by linarith [dist_triangle w (Lift.subgroupProj (Lift.finiteStabilizer Z I) v) (stabilizerProj Z v)],
    hDist21.mono (by linarith [pos (c + 1)]) fun p hp => ?_⟩
  have := hIp p
  rw [← DenseTowerRealization.dist_shift_increment (𝒮 p), DenseTowerRealization.shift_increment_proj_fixed_set] at this
  linarith [Lift.dist_subgroupProj_le (Lift.finiteStabilizer Z I) (A.restrictValue p.1 v) ((𝒮 p).shiftIncrement (localPoints p)),
    dist_triangle4 (A.restrictValue p.1 w)
    (Lift.subgroupProj (Lift.finiteStabilizer Z I) (A.restrictValue p.1 v)) (Lift.subgroupProj (Lift.finiteStabilizer Z I) ((𝒮 p).shiftIncrement (localPoints p)))
    ((𝒮 p).shiftIncrement (stabilizerProj Z (localPoints p)))]
theorem wittAdditionPullback (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (v : A.M.F) (R B : ℝ)
    (localPoints : ∀ p, (𝒮 p).W.M.F), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ForMostGoodPrimes (s.invLambdaPow c) fun p =>
      norm2 (fixedProj (localPoints p)) ≤ dist (A.restrictValue p.1 v) ((𝒮 p).shiftIncrement (localPoints p)) + s.invLambdaPow c := by
  obtain ⟨C', hC'⟩ := exists_rat_stabilizer_proj_approximation hA h₀ (c + 1)
  filter_upwards [hC', eventually_le_lambda 1, eventually_lambda_power_absorption 2 0 c, eventually_invPowers_pos_antitone] with
    s op hl t2 ⟨_, _, pos, _⟩ 𝒮 v R B localPoints hWitness hR hB
  simp only [pow_zero, mul_one, add_zero] at t2
  obtain ⟨w, -, d₁, hDist21⟩ := op 𝒮 (fun _ => ()) v R B localPoints ⟨∅, fun _ _ _ => rfl⟩ hWitness
    (hR.trans (pow_le_pow_right₀ hl (by omega))) hB
  simp only [stabilizer_proj_const] at d₁ hDist21
  rw [(fixed_polar_iff_fixed_proj_eq_zero v).1 (polar_of_firstMoment_eq_zero hWitness.mean)] at d₁
  refine hDist21.mono (by linarith [pos (c + 1)]) fun p hp => ?_
  have h1 := dist_triangle ((𝒮 p).shiftIncrement (fixedProj (localPoints p))) (A.restrictValue p.1 w) 0
  have h2 := (degree_reduce p.1 w).2
  rw [← ((𝒮 p).shift_increment_first_moment_and_norm _).2]
  unfold norm2 at h2 ⊢
  rw [dist_comm] at hp
  linarith
theorem exists_rat_box_stabilizer_approximation (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) {q q' : ℕ} (B : Box q q')
    (z : A.M.F) (R D : ℝ) (basePoints : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' →
    Real.log q + Real.log q' ≤ s.t ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, Invariant2 (pair2 B.X B.Y) (basePoints p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * s.t ^ 2) (3 * D + s.lam ^ C') ∧
      dist w (stabilizerProj B.X w) ≤ s.invLambdaPow c ∧
      norm2 w ≤ 3 * norm2 z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ ForMostGoodPrimes (s.invLambdaPow c) fun p =>
        let e := 3 * dist (A.restrictValue p.1 z) ((𝒮 p).shiftIncrement (basePoints p)) + 20
        let u := cutOutBoxInterpolation (cutScale s.etaOfScale s.lam) B (basePoints p)
        dist (B.g 6 • A.restrictValue p.1 w) ((𝒮 p).shiftIncrement (stabilizerProj B.shiftedCoordinate u)) ≤ e ∧ norm2 (fixedProj u) ≤ e ∧
          norm2 (fixedProj (stabilizerProj B.shiftedCoordinate u)) ≤ e := by
  obtain ⟨C₁, hLift⟩ := Lift.exists_rat_projected_fibre_interp_lift hA h₀ (c + 4)
  obtain ⟨C₂, proj⟩ := exists_rat_stabilizer_proj_approximation hA h₀ (c + 4)
  refine ⟨C₁ + C₂ + 1, ?_⟩
  filter_upwards [hLift, proj, wittAdditionPullback hA h₀ (c + 4), EquivariantPartitions.eventually_seven_le_prime h₀, eventually_scale_pos, eventually_le_lambda 23,
    eventually_mul_lambda_pow_le_J 1 (C₁ + C₂), eventually_le_J 3, eventually_lambda_power_absorption 18 0 c, eventually_invPowers_pos_antitone] with
    s hLift proj co prime ⟨hSqAddLe, hLower31, _⟩ hl hJ4 hJLeCube hDoubleAddOneBound
    ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D basePoints hq hq' hH hz hR hD hfix
  simp only [pow_zero, mul_one, one_mul, add_zero] at hDoubleAddOneBound hJ4
  have h1 : (1 : ℝ) ≤ s.lam := by linarith
  have hLamPowMono : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ h1 h
  have := anti (by omega : c + 1 ≤ c + 4)
  have t1 : s.invLambdaPow (c + 4) ≤ 1 := by simpa [Sc.invLambdaPow] using anti (Nat.zero_le (c + 4))
  have := pos (c + 4)
  have p2 := pow_nonneg (by linarith : (0 : ℝ) ≤ s.lam) C₂
  have hRExpressionLeLamPow : 3 * R + 2 * s.lam * s.t ^ 2 + 18 ≤ s.lam ^ (c + 4) := by
    rw [pow_succ s.lam (c + 3)]
    have := one_le_pow₀ (n := c + 3) h1
    have := mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ s.lam ^ (c + 3))
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hLower31 2)
      (by linarith : 0 ≤ s.lam)
    nlinarith [hLamPowMono (by omega : c ≤ c + 3), hLamPowMono (by omega : 3 ≤ c + 3)]
  have hLamPowLiftLe := hLamPowMono (by omega : C₁ ≤ C₁ + C₂)
  have hLamPowProjLe := hLamPowMono (by omega : C₂ ≤ C₁ + C₂)
  have hDSumLeTwoJSq : 3 * D + s.lam ^ C₁ + s.lam ^ C₂ + s.lam ^ C₂ ≤ 2 * s.J ^ 2 := by nlinarith
  obtain ⟨w₀, r₀, n₀, m₀⟩ := hLift (fun v => B.g (interpolationNodes v) • z) R D B.I (cutScale s.etaOfScale s.lam)
    (fun v => hz.g hA _)
    (hR.trans (hLamPowMono (by omega))) hD (by rwa [Lift.entropy_restrict_eq_log_add_log B hq hq']) (Lift.upper_level_le_two_mul_lam (by linarith))
  obtain ⟨w₂, r₂, d₂, m₂⟩ := proj 𝒮 (restrictTo B.I) w₀ _ _ (fun p => hDataZ (p.1 : ℕ) (fun v => (interpolationNodes v : ℤ))
    (fun v => B.g (interpolationNodes v) • basePoints p) 6 ⊞₂ cutScale s.etaOfScale s.lam • indexElement (𝒮 p).W B.I) (coordinate_restriction_nondegenerate B.I).1 r₀
    (by linarith) (by linarith)
  obtain ⟨w, r, d, m₃⟩ := proj 𝒮 B.X ((B.g 6)⁻¹ • w₂) _ _
    (fun p => (B.g 6)⁻¹ • cutOutBoxInterpolation (cutScale s.etaOfScale s.lam) B (basePoints p))
    ⟨_, coord_dependsOn_singleton _ _⟩ (r₂.g hA _) (by linarith) (by linarith)
  have m₄ := co 𝒮 w₂ _ _ (fun p => cutOutBoxInterpolation (cutScale s.etaOfScale s.lam) B (basePoints p)) r₂ (by linarith) (by linarith)
  have hCoSmul := co 𝒮 (B.g 6 • w) _ _ (fun p => stabilizerProj B.shiftedCoordinate (cutOutBoxInterpolation (cutScale s.etaOfScale s.lam) B (basePoints p))) (r.g hA _)
    (by linarith) (by linarith)
  have hNormSmulInvariant : ∀ (g : RenamingGroup) (u : A.M.F), norm2 (g • u) = norm2 u := fun g u => by
    rw [norm2, norm2, ← _root_.dist_smul g u 0, action_zero]
  have hThreeLamPowLeSucc : 3 * s.lam ^ (C₁ + C₂) ≤ s.lam ^ (C₁ + C₂ + 1) := by rw [pow_succ]; nlinarith
  refine ⟨w, r.mono (by nlinarith [pow_le_pow_left₀ (by norm_num) hSqAddLe 2]) (by linarith), ?_, ?_, ?_⟩
  · exact (CompleteCATZeroSpace.dist_proj_le ((stabilizer_fixed_closed_subcone B.X).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone B.X).2) w
      (EquivariantPartitions.fixed_proj B.X ((B.g 6)⁻¹ • w₂))).trans (d.trans (by linarith))
  · have := Lift.norm_stabilizer_proj_le (restrictTo B.I) w₀
    have := Lift.norm_stabilizer_proj_le B.X ((B.g 6)⁻¹ • w₂)
    simp only [Fin.sum_univ_three, hNormSmulInvariant, Lift.entropy_restrict_eq_log_add_log B hq hq'] at n₀ this
    unfold norm2 at *
    linarith [dist_triangle w (stabilizerProj B.X ((B.g 6)⁻¹ • w₂)) 0, dist_triangle w₂ (stabilizerProj (restrictTo B.I) w₀) 0]
  · refine ((((m₀.conj2 m₂).conj2 m₃).conj2 m₄).conj2 hCoSmul).mono (by linarith)
      fun p ⟨⟨⟨⟨h₀', h₂⟩, h₃⟩, h₄⟩, h₅⟩ => ?_
    rw [← Lift.cut_box_at_six_eq_stabilizer_proj B hq hq' (prime p) _ (hfix p), DenseTowerRealization.shift_increment_box, DenseTowerRealization.shift_increment_smul,
      DenseTowerRealization.shift_increment_fibre_interp_int _ (injective_cast_interpolation_nodes (prime p)), DenseTowerRealization.shift_increment_index_element] at h₂
    have := h₀' fun v => (𝒮 p).shiftIncrement (B.g (interpolationNodes v) • basePoints p)
    simp only [reduce_smul_action, DenseTowerRealization.shift_increment_renaming_smul, _root_.dist_smul, Fin.sum_univ_three] at this h₂ h₃ h₅
    rw [← _root_.dist_smul (B.g 6) (A.restrictValue p.1 w), ← DenseTowerRealization.shift_increment_renaming_smul, smul_stabilizer_proj, smul_inv_smul] at h₃
    dsimp only [Box.shiftedCoordinate] at h₅ ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
