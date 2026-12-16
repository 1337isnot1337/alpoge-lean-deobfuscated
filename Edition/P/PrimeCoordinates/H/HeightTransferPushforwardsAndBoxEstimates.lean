/- Reading edition
Shows height transfer preserves filtration operations and fixed-point projections,
proves GoodApprox small-change and truncation stability, and under DegreeEstimates
and 10 ≤ C₀ derives rational stabilizerProj, fixedProj and cutBoxAtSix bounds.
-/

module

public import P.PrimeCoordinates.B.BoxWitnessConstruction
import P.PrimeCoordinates.F.FiniteStabilizerProjectionLifts
import P.PrimeCoordinates.I.IndexedCutBoxLiftsAtSix
import P.PrimeCoordinates.I.IndependentShiftsAndUniformCouplings
import P.Auxiliary.D.DimensionPreservingMapsAndGenerators
import P.Auxiliary.F.FiltrationApproximationAndMerging

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {n C₀ : ℕ}

abbrev StructuralData (A : ArithmeticModel) (n C₀ : ℕ) (s : Sc) := ∀ p : PrimeInDyadicInterval C₀ s.J, TowerTransport (p := p.1) (A.res p.1) n s.lam s.etaOfScale
def GoodApprox {s : Sc} (𝒮 : StructuralData A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : PrimeInDyadicInterval C₀ s.J, (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : SampleDomain → ℤ) : Prop :=
  ForMostGoodPrimes ς fun p => ∀ E, PrimePowerApproximation s E V → dist (A.reduceFiltration p.1 y) ((𝒮 p).pushforward (x p E)) ≤ e

section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {target3 : ResidueClosureModel p} {lam η : ℝ} (S : TowerTransport target3 n lam η)
theorem TowerTransport.dist_pushforward (x y : S.W.M.F) : dist (S.pushforward x) (S.pushforward y) = dist x y :=
  (FiniteRankModel.mapFiltration_isometry S.φ S.size2).dist_eq x y
theorem TowerTransport.pushforward_add (x y : S.W.M.F) : S.pushforward (x ⊞₂ y) = S.pushforward x ⊞₂ S.pushforward y := FiniteRankModel.mapFiltration_add S.φ S.size2 x y
theorem TowerTransport.pushforward_smul (c : ℝ≥0) (x : S.W.M.F) : S.pushforward (c • x) = c • S.pushforward x :=
  Filtration2.map_smul2 _ S.size2 (S.φ.app Unit).map_top' c x
theorem TowerTransport.pushforward_group_smul (g : RenamingGroup) (x : S.W.M.F) : S.pushforward (g • x) = g • S.pushforward x := S.pushforward_action g x
theorem TowerTransport.pushforward_truncate (a : ℝ≥0) (x : S.W.M.F) : S.pushforward (x.truncate2 a) = (S.pushforward x).truncate2 a :=
  Filtration2.map_truncate _ S.size2 (S.φ.app Unit).map_top' a x
theorem TowerTransport.pushforward_firstMoment_and_norm (x : S.W.M.F) : (S.pushforward x).firstMoment = x.firstMoment ∧ norm2 (S.pushforward x) = norm2 x :=
  ⟨FiniteRankModel.firstMoment_mapFiltration S.φ S.size2 x, (Filtration2.inner_le_map_and_norm_map _ S.size2 (S.φ.app Unit).map_top' x x).2⟩
theorem TowerTransport.pushforward_zero : S.pushforward 0 = 0 := FiniteRankModel.mapFiltration_zero S.φ S.size2
theorem TowerTransport.pushforward_partitionElement {Γ : Type} {Z : SampleDomain → Γ} (h : Loc Z) : S.pushforward (partitionValue S.W Z) = partitionValue target3 Z := S.pushforward_path _ (partitionPath_isAdapted h)
theorem TowerTransport.pushforward_indexElement (I : Finset CoordSlot) : S.pushforward (indexElement S.W I) = indexElement target3 I := S.pushforward_path _ ⟨I, PartitionPath.supported_negative_step le_top⟩
theorem TowerTransport.pushforward_fixed_point_proj (Γ : Subgroup RenamingGroup) [Finite Γ] (x : S.W.M.F) :
    S.pushforward (CompleteCATZeroSpace.proj {y | ∀ g ∈ Γ, g • y = y} x) = CompleteCATZeroSpace.proj {y | ∀ g ∈ Γ, g • y = y} (S.pushforward x) := by
  have := Fintype.ofFinite Γ
  have fixed : ∀ {X : Type} [MulAction RenamingGroup X], {y : X | ∀ g ∈ Γ, g • y = y} = MulAction.fixedPoints Γ X :=
    Set.ext fun _ => ⟨fun h g => h g g.2, fun h g hg => h ⟨g, hg⟩⟩
  have : IsIsometricSMul Γ S.W.M.F := ⟨fun g => isometry_smul _ g.1⟩
  have : IsIsometricSMul Γ target3.M.F := ⟨fun g => isometry_smul _ g.1⟩
  rw [fixed, fixed, ← CompleteCATZeroSpace.orbit_barycenter_eq_proj_fixedPoints, ← CompleteCATZeroSpace.orbit_barycenter_eq_proj_fixedPoints]
  refine (CompleteCATZeroSpace.isometry_barycenter _ _ _ (fun _ _ => by positivity) (by simp) (FiniteRankModel.mapFiltration_isometry S.φ S.size2)).trans ?_
  congr 1
  exact funext fun g : Γ => S.pushforward_action g.1 x
theorem TowerTransport.pushforward_integer_family_operation {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (z : Fin k → S.W.M.F) (s : ℤ) : S.pushforward (fiberInterpInt p c z s) = fiberInterpInt p c (fun v => S.pushforward (z v)) s :=
  (eval_int_map p hc S.φ S.size2 z s).symm
end Inc

namespace GoodApprox
variable {s : Sc} {𝒮 : StructuralData A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : PrimeInDyadicInterval C₀ s.J, (SampleDomain → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : SampleDomain → ℤ}
theorem mono (h : GoodApprox 𝒮 ς e y x V) {largerSigma e' : ℝ} (hSigmaLe : ς ≤ largerSigma) (he : e ≤ e') : GoodApprox 𝒮 largerSigma e' y x V :=
  ForMostGoodPrimes.mono h hSigmaLe fun _ H E hE => (H E hE).trans he
theorem g (h : GoodApprox 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : RenamingGroup) :
    GoodApprox 𝒮 ς e (g • y) x (rename2 g V) := ForMostGoodPrimes.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : SampleDomain → Γ), rename2 g⁻¹ (rename2 g Z) = Z ∧ rename2 g (rename2 g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.rename2 (hV.rename2 g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, TowerTransport.pushforward_group_smul, reduce_smul_action, _root_.dist_smul]
  exact H _ hat
end GoodApprox
private theorem eventually_log_card_le (n C₀ : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ p : PrimeInDyadicInterval C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [eventually_mul_log_pow_le_lambda (n * (C₀ + 1)) 1, eventually_scale_pos, eventually_le_J 2] with s hl ⟨ht, _, hIndexJ⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * s.t) := by gcongr; exact this
    _ = n * (C₀ + 1) * s.t ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans hIndexJ
set_option linter.unusedVariables false in
theorem eventually_approx_of_small_change (h₀ : 10 ≤ C₀) (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : SampleDomain → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (partitionValue (𝒮 p).W)) → HasUniformPrimePowerApproximations s n C₀ V' →
    prob (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → GoodApprox 𝒮 ς e y x V → GoodApprox 𝒮 ς (e + s.invLambdaPow c) y x V' := by
  filter_upwards [eventually_entropy_error_le (c + 1), eventually_log_card_le n C₀, eventually_le_J 4, eventually_le_lambda 4, eventually_invPowers_pos_antitone]
    with s conditionalEntropy_le_error_bound card hIndexJ hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx hUniformApprox hVPrime2 h
  refine ForMostGoodPrimes.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, hBaseEvent, hApproxE0⟩ := hUniformApprox.2 p
  have hInvJNonneg : 0 ≤ s.J⁻¹ := by positivity
  have hInvJLeQuarter : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : PrimePowerApproximation s E₀ V := by
    refine ⟨hBaseEvent, (TowerApproximation.event_measure_le_add_of_imp_or hApproxE0 hVPrime2 fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, project2, project2, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hInvJLeQuarter (pow_nonneg hInvJNonneg 4)]
  have hMismatchLe : prob (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (TowerApproximation.event_measure_le_add_of_imp_or hApproxE0 hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hInvJLeQuarter (pow_nonneg hInvJNonneg 4), mul_le_mul_of_nonneg_left hInvJLeQuarter (pow_nonneg hInvJNonneg 3),
        pow_nonneg hInvJNonneg 3]
  have hInvJCubeLeHalf : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ hInvJNonneg hInvJLeQuarter 3).trans (by norm_num)
  have le : ApproxLe 0 (x p) fun E => (1 : ℝ≥0) • partitionValue (𝒮 p).W E := by simpa only [one_smul] using app_le_app_iff.1 (hx p).2
  have move := dist_le_of_close_partitions (hx p).1 le hBaseEvent hE.1 hMismatchLe hInvJCubeLeHalf
  have hSuccBound := (conditionalEntropy_le_error_bound _ _ (pow_nonneg hInvJNonneg 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [TowerTransport.dist_pushforward]
  refine move.trans (le_trans ?_ hSuccBound)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr

variable (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem eventually_approx_bounded_radius (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : SampleDomain → ℤ),
    (∀ p E, Uniform2 E → HasGaussianEvenMomentBounds (x p E) ∧ norm2 (x p E) ≤ 1 ∧ (x p E).firstMoment = 0) → HasUniformPrimePowerApproximations s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → GoodApprox 𝒮 ς e y x V →
    ∃ y', IsRat d y' (s.t + 1) B ∧ GoodApprox 𝒮 ς (e + s.invLambdaPow c) y' x V := by
  filter_upwards [eventually_dist_truncate_le_rate (c + 1), HasUniformPrimePowerApproximations.hat, eventually_goodPrimeCount_pos h₀, eventually_le_log 100, eventually_scale_pos, eventually_lambda_power_absorption 2 0 0, eventually_invPowers_pos_antitone]
    with s clip hat hn ht ⟨_, hTLeL, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx hUniformApprox hSigmaLtOne he hy h
  set a := s.t.toNNReal
  have ha : (a : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √s.t ≤ s.t := by
    have : 10 ≤ √s.t := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ s.t by linarith)]
  have hTruncCenter : ∀ p E, Uniform2 E → dist (A.reduceFiltration p.1 y) ((𝒮 p).pushforward (x p E)) ≤ e →
      dist (A.reduceFiltration p.1 (y.truncate2 a)).centerByFirstMoment ((𝒮 p).pushforward (x p E)) ≤ e + s.invLambdaPow (c + 1) ∧
        |(y.truncate2 a).firstMoment| ≤ e + s.invLambdaPow (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (hTLeL.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (Filtration2.lipschitz_truncate a).dist_le_mul (A.reduceFiltration p.1 y) ((𝒮 p).pushforward (x p E))
    rw [← TowerTransport.dist_pushforward, TowerTransport.pushforward_truncate, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← ArithmeticModel.reduce_truncate] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := dist_center_le (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.reduceFiltration p.1 (y.truncate2 a))
      (((𝒮 p).pushforward_firstMoment_and_norm _).1.trans mean)
    rw [ArithmeticModel.degree_reduce] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := ForMostGoodPrimes.exists_of_lt_one h hSigmaLtOne hn
  obtain ⟨E, hE⟩ := hat hUniformApprox p
  have mean := (hTruncCenter p E hE.1 (hp E hE)).2
  have hInvLamLeHalf : s.invLambdaPow (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.invLambdaPow, Sc.invLambdaPow, pow_zero] at small
    rw [Sc.invLambdaPow, Sc.invLambdaPow] at this
    rw [Sc.invLambdaPow]
    linarith
  refine ⟨_, (hy.truncate2 hA a).mono (by linarith) le_rfl, ForMostGoodPrimes.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.reduce_centered]
  exact (hTruncCenter p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem exists_rational_projection_approx (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) {Γ : Type} (Z : SampleDomain → Γ) (v : A.M.F)
    (R B : ℝ) (localFamily : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (stabilizerProj Z v) ≤ s.invLambdaPow c ∧ ForMostGoodPrimes (s.invLambdaPow c) fun p =>
      dist (A.reduceFiltration p.1 w) ((𝒮 p).pushforward (stabilizerProj Z (localFamily p))) ≤ dist (A.reduceFiltration p.1 v) ((𝒮 p).pushforward (localFamily p)) + s.invLambdaPow c := by
  obtain ⟨C', hC'⟩ := Lift.exists_rat_subgroupProj_approx hA h₀ (c + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_lambda_power_absorption 3 0 c, eventually_le_lambda 1, eventually_invPowers_pos_antitone]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B localFamily hLocZ hWitness hR hB
  rw [pow_zero, mul_one, add_zero] at small
  have hSuccPos := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.eventually_dist_stabilizerProj_le hLocZ v hSuccPos).and
    (eventually_all.2 fun p => Lift.eventually_dist_stabilizerProj_le hLocZ (localFamily p) hSuccPos)).exists
  have := Lift.finite_finiteStabilizer Z I
  obtain ⟨w, hw, hDistProj, hMostPrimes⟩ := mean (Lift.finiteStabilizer Z I) v R B hWitness (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add hDistProj hI).trans (by linarith)),
    hMostPrimes.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.dist_subgroupProj_le (Lift.finiteStabilizer Z I) (A.reduceFiltration p.1 v) ((𝒮 p).pushforward (localFamily p))
  have h₃ := hIP p
  rw [← TowerTransport.dist_pushforward, TowerTransport.pushforward_fixed_point_proj] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem eventually_norm_fixedProj_le (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) (v : A.M.F) (R B : ℝ) (localFamily : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → ForMostGoodPrimes (s.invLambdaPow c) fun p =>
      norm2 (fixedProj (localFamily p)) ≤ dist (A.reduceFiltration p.1 v) ((𝒮 p).pushforward (localFamily p)) + s.invLambdaPow c := by
  obtain ⟨C', hC'⟩ := exists_rational_projection_approx (n := n) hA h₀ (c + 1)
  filter_upwards [hC', eventually_lambda_power_absorption 2 0 c, eventually_le_lambda 1, eventually_invPowers_pos_antitone]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B localFamily hWitness hR hB
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, hDistProj, hMostPrimes⟩ := proj 𝒮 (fun _ => ()) v R B localFamily ⟨∅, fun _ _ _ => rfl⟩ hWitness
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [stabilizer_proj_const, (fixed_polar_iff_fixed_proj_eq_zero v).1 (polar_of_firstMoment_eq_zero hWitness.mean)] at hDistProj
  refine hMostPrimes.mono (anti c.le_succ) fun p h => ?_
  rw [stabilizer_proj_const] at h
  have := dist_triangle_left ((𝒮 p).pushforward (fixedProj (localFamily p))) 0 (A.reduceFiltration p.1 w)
  rw [← norm2, ← norm2, ((𝒮 p).pushforward_firstMoment_and_norm _).2, (reduce_firstMoment_and_norm p.1 w).2, norm2.eq_1 w] at this
  linarith
theorem exists_rational_box_approx (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (𝒮 : StructuralData A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (localLift : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ s.t ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, Invariant2 (pair2 B.X B.Y) (localLift p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * s.t ^ 2) (3 * D + s.lam ^ C') ∧ dist w (stabilizerProj B.X w) ≤ s.invLambdaPow c ∧
      norm2 w ≤ 3 * norm2 z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ ForMostGoodPrimes (s.invLambdaPow c) fun p =>
        let e := 3 * dist (A.reduceFiltration p.1 z) ((𝒮 p).pushforward (localLift p)) + 20
        let u := cutBoxAtSix (upperLevel s.etaOfScale s.lam) B (localLift p)
        dist (B.g 6 • A.reduceFiltration p.1 w) ((𝒮 p).pushforward (stabilizerProj B.pointAtSix u)) ≤ e ∧ norm2 (fixedProj u) ≤ e ∧ norm2 (fixedProj (stabilizerProj B.pointAtSix u)) ≤ e := by
  obtain ⟨C₁, pre⟩ := Lift.exists_rat_indexed_cut_approx hA h₀ (c + 3)
  obtain ⟨C₂, proj⟩ := exists_rational_projection_approx (n := n) hA h₀ (c + 3)
  set m := C₁ + C₂
  refine ⟨m + 1, ?_⟩
  filter_upwards [pre, proj, eventually_norm_fixedProj_le (n := n) hA h₀ (c + 3), Lift.eventually_goodPrime_ge_seven h₀, eventually_le_lambda 18, eventually_mul_log_pow_le_lambda 1 2, eventually_le_log 1,
    eventually_mul_lambda_pow_le_J 3 m, eventually_le_J 2, eventually_lambda_power_absorption 5 0 c, eventually_invPowers_pos_antitone]
    with s pre proj hProjectionBound seven_le_p hl hTLeL ht hm hIndexJ small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D localLift hq hq' partitionEntropy hz hR hD fix
  have h1 : 1 ≤ s.lam := by linarith
  have hLamPowMono : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hInvLambdaPowLeOne : s.invLambdaPow (c + 3) ≤ 1 := by simpa [Sc.invLambdaPow] using anti (Nat.zero_le (c + 3))
  have hFiveInvLambdaPowLe : 5 * s.invLambdaPow (c + 3) ≤ s.invLambdaPow c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨hLamPowMono (by omega), hLamPowMono (by omega), by positivity⟩
  have low : 18 ≤ s.lam * s.t ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * s.t ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), hLamPowMono (show c + 1 ≤ c + 2 by omega), hLamPowMono (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left hTLeL (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.entropy_restriction_eq_log_sum B hq hq'] at partitionEntropy ⊢
  obtain ⟨v, hvSpec, hvApprox, hvComparison⟩ := pre (fun i => B.g (sampleDegrees i) • z) R D B.I (upperLevel s.etaOfScale s.lam) (fun _ => hz.g hA _)
    (hR.trans (hLamPowMono (by omega))) hD partitionEntropy (Lift.upperLevel_le_two_mul (by linarith))
  obtain ⟨u, hFamilyBound, huProjection, huComparison⟩ := proj 𝒮 (restrictTo B.I) v _ _ (fun p => fiberInterpInt p.1 (fun i => (sampleDegrees i : ℤ))
    (fun i => B.g (sampleDegrees i) • localLift p) 6 ⊞₂ upperLevel s.etaOfScale s.lam • indexElement (𝒮 p).W B.I) (coordinate_restriction_uniform _).1 hvSpec (by linarith)
    (by linarith)
  have hLocAtSix : Loc B.pointAtSix := Loc.rename2 ⟨_, coord_dependsOn_singleton q B.firstIndex⟩ _
  obtain ⟨w, hwSpec, hwProjection, hwComparison⟩ := proj 𝒮 B.pointAtSix u _ _ (fun p => cutBoxAtSix (upperLevel s.etaOfScale s.lam) B (localLift p)) hLocAtSix hFamilyBound
    (by linarith) (by linarith)
  have huCutBound := hProjectionBound 𝒮 u _ _ (fun p => cutBoxAtSix (upperLevel s.etaOfScale s.lam) B (localLift p)) hFamilyBound (by linarith) (by linarith)
  have hwProjectedCutBound := hProjectionBound 𝒮 w _ _ (fun p => stabilizerProj B.pointAtSix (cutBoxAtSix (upperLevel s.etaOfScale s.lam) B (localLift p))) hwSpec (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (hwSpec.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((hvComparison.conj2 huComparison).conj2 hwComparison).conj2 huCutBound).conj2 hwProjectedCutBound).mono (by linarith) ?_⟩
  ·
    have cc := (stabilizer_fixed_closed_subcone (X := A.M.F) B.pointAtSix).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone B.pointAtSix).2
    rw [← _root_.dist_smul (B.g 6), smul_stabilizer_proj, smul_inv_smul]
    exact ((CompleteCATZeroSpace.dist_proj_le cc w (CompleteCATZeroSpace.proj_mem cc u)).trans hwProjection).trans (by linarith [pos (c + 3)])
  · have hNormSmulEq : ∀ (g : RenamingGroup) (y : A.M.F), norm2 (g • y) = norm2 y := fun g y => by
      rw [norm2, norm2, ← _root_.dist_smul g y, action_zero]
    have h₁ := Lift.norm_stabilizerProj_le B.pointAtSix u
    have h₂ := Lift.norm_stabilizerProj_le (restrictTo B.I) v
    simp only [hNormSmulEq, Fin.sum_univ_three] at hvApprox ⊢
    unfold norm2 at h₁ h₂ hvApprox ⊢
    linarith [dist_triangle w (stabilizerProj B.pointAtSix u) 0, dist_triangle u (stabilizerProj (restrictTo B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).pushforward (B.g (sampleDegrees i) • localLift p)
    rw [← Lift.cutBoxAtSix_eq_stabilizerProj B hq hq' (seven_le_p p) _ (fix p), TowerTransport.pushforward_add, TowerTransport.pushforward_smul, TowerTransport.pushforward_indexElement,
      TowerTransport.pushforward_integer_family_operation _ (injective_cast_zero_two_three (seven_le_p p))] at h₂
    have hDistInvariant : ∀ g : RenamingGroup, dist (A.reduceFiltration p.1 (g • z)) ((𝒮 p).pushforward (g • localLift p)) = dist (A.reduceFiltration p.1 z) ((𝒮 p).pushforward (localLift p)) :=
      fun g => by rw [reduce_smul_action, TowerTransport.pushforward_group_smul, _root_.dist_smul]
    simp only [hDistInvariant, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [reduce_smul_action, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩

end AuxiliaryTheory.PrimeCoordinates
