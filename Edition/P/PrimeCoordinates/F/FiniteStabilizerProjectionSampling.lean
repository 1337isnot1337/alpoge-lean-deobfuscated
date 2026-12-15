/- Reading edition
Uses mean squared error bounds for finite orbit samples to approximate fixed-point
projections by rational filtrations both globally and after reduction at most good primes.
-/

module

public import P.PrimeCoordinates.R.RationalApproximationAcrossGoodPrimes

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Lift
open MetricCone CompleteCATZeroSpace

def finiteStabilizer {Γ : Type} (Z : SampleDomain → Γ) (I : Finset CoordSlot) : Subgroup RenamingGroup where
  carrier := {g | rename2 g Z = Z ∧ Renaming g.1 I}
  mul_mem' hg hh := ⟨rename_eq_self_iff.2 (mul_mem (rename_eq_self_iff.1 hg.1) (rename_eq_self_iff.1 hh.1)), hg.2.mul hh.2⟩
  one_mem' := ⟨rfl, Renaming.one2 I⟩
  inv_mem' hg := ⟨rename_eq_self_iff.2 (inv_mem (rename_eq_self_iff.1 hg.1)), hg.2.inv2⟩

theorem finite_finiteStabilizer {Γ : Type} (Z : SampleDomain → Γ) (I : Finset CoordSlot) : Finite (finiteStabilizer Z I) :=
  have := finite_renamingSubgroup I
  Finite.of_injective (fun g : finiteStabilizer Z I => (⟨g.1.1, g.2.2⟩ : renamingSubgroup I))
    fun _ _ e => Subtype.ext (Subtype.ext (congrArg Subtype.val e :))

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X]
  [SMulCommClass RenamingGroup ℝ≥0 X]

abbrev subgroupProj (S : Subgroup RenamingGroup) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem closed_convex_set_fixed_points2 (S : Subgroup RenamingGroup) : ClosedConvexSet {y : X | ∀ g ∈ S, g • y = y} :=
  (fixed_set_closed_subcone (S : Set RenamingGroup)).1.closed_convex_nonempty (fixed_set_closed_subcone _).2

theorem dist_subgroupProj_le (S : Subgroup RenamingGroup) (u u' : X) : dist (subgroupProj S u) (subgroupProj S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (lipschitz_proj (closed_convex_set_fixed_points2 (X := X) S)).dist_le_mul u u'

theorem eventually_dist_stabilizerProj_le {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (subgroupProj (finiteStabilizer Z I) u) (stabilizerProj Z u) ≤ ε := by
  obtain ⟨I, -, h⟩ := finite_stabilizer_proj_approx hDataZ u hε ∅
  refine eventually_atTop.2 ⟨I, fun I' hI' => ?_⟩
  have e : {y : X | ∀ g ∈ finiteStabilizer Z I', g • y = y} =
      {y | ∀ g : RenamingGroup, rename2 g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun y => ⟨fun h g hg hr => h g ⟨hg, hr⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [subgroupProj, e]
  exact h I' hI'

def orbitSample {S : Subgroup RenamingGroup} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem expected_sq_dist_orbit_average_le (S : Subgroup RenamingGroup) [Fintype S] {u : X} {R : ℝ} (hu : norm2 u ≤ R) {N : ℕ}
    (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (boxAverage (orbitSample θ u) N) (subgroupProj S u) ^ 2) ≤ R ^ 2 / N := by
  have h0 : 0 ≤ norm2 u := dist_nonneg
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow]
  exact (mean_sq_subgroup_average_error_le S u hN).trans (by gcongr)

end Cone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {C₀ : ℕ}

theorem reduce_orbitSample (P) {S : Subgroup RenamingGroup} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.restrictValue P (orbitSample θ v i) = orbitSample θ (A.restrictValue P v) i := by
  unfold orbitSample
  split_ifs
  exacts [reduce_smul_action P _ v, rfl]

private theorem scaled_sampling_error_le {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have x0 : 0 < l ^ c := pow_pos (by linarith) c
  have e : l ^ (5 * c + 1) = (l ^ c) ^ 5 * l := by rw [← pow_mul, pow_succ, mul_comm c]
  have hPos13 : 0 < N := by nlinarith [pow_pos x0 5]
  have key : 3 * (R ^ 2 / N) * (l ^ c) ^ 3 ≤ 1 := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_one hPos13]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hR 2) (pow_pos x0 3).le,
      pow_pos x0 5]
  rw [inv_pow, div_le_iff₀ (inv_pos.2 x0), show (l ^ c)⁻¹ ^ 2 * (l ^ c)⁻¹ = 1 / (l ^ c) ^ 3 by ring,
    le_div_iff₀ (by positivity)]
  exact key

theorem exists_rat_subgroupProj_approx (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (c : ℕ) :
    ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (S : Subgroup RenamingGroup) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (subgroupProj S v) ≤ 2 * s.invLambdaPow c ∧
      ForMostGoodPrimes (2 * s.invLambdaPow c) fun p : PowerOfTwoConstraints C₀ s.J =>
        dist (A.restrictValue p.1 w) (subgroupProj S (A.restrictValue p.1 v)) ≤ 2 * s.invLambdaPow c := by
  obtain ⟨C', ops⟩ := exists_rat_approx_boxAverage hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [ops, eventually_le_lambda 3, eventually_invPowers_pos_antitone] with s ops hl ⟨_, _, pos, anti⟩ S _ v R B hWitness hR hB
  have := Fintype.ofFinite S
  have hRangeCondition := (hWitness.range.norm_le_of_boundedBy (mass_sub_eq_one A)).1
  obtain ⟨N, hN, hN'⟩ : ∃ N : ℕ, s.lam ^ (5 * c + 1) ≤ N ∧ (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have := Nat.ceil_lt_add_one (pow_pos (by linarith : (0 : ℝ) < s.lam) (5 * c + 1)).le
    have := one_le_pow₀ (n := 5 * c + 1) (by linarith : (1 : ℝ) ≤ s.lam)
    exact ⟨_, Nat.le_ceil _, by nlinarith [pow_succ s.lam (5 * c + 1)]⟩
  have hPos13 : 0 < N := Nat.cast_pos.1 ((pow_pos (by linarith) _).trans_le hN)
  have hRatioLeInvLambdaSq : 3 * (R ^ 2 / N) / s.invLambdaPow c ≤ s.invLambdaPow c ^ 2 :=
    scaled_sampling_error_le hl (dist_nonneg.trans hRangeCondition) hR hN
  have t1 : s.invLambdaPow c ≤ 1 := by simpa [Sc.invLambdaPow] using anti (Nat.zero_le c)
  have hInvLambdaPowLe : s.invLambdaPow (5 * c + 2) ≤ s.invLambdaPow c := anti (by omega)
  have sq : ∀ x : ℝ, x ^ 2 ≤ 3 * (R ^ 2 / N) / s.invLambdaPow c → 0 ≤ x → x ≤ s.invLambdaPow c := fun x hx h =>
    (pow_le_pow_iff_left₀ h (pos c).le two_ne_zero).1 (hx.trans hRatioLeInvLambdaSq)
  obtain ⟨θ, hThetaGood, hθ⟩ := ForMostGoodPrimes.choice
    (fun θ : Fin N → S => dist (boxAverage (orbitSample θ v) N) (subgroupProj S v) ^ 2)
    (fun θ p => dist (boxAverage (orbitSample θ (A.restrictValue p.1 v)) N) (subgroupProj S (A.restrictValue p.1 v)) ^ 2)
    (fun _ => by positivity) (fun _ _ => by positivity) (expected_sq_dist_orbit_average_le S hRangeCondition hPos13) (pos c)
    (ForMostGoodPrimes.of_forall2 (le_refl 0) fun p => expected_sq_dist_orbit_average_le S ((degree_reduce p.1 v).2.trans_le hRangeCondition) hPos13)
  obtain ⟨w, rat, hOrbitApprox, hOrbitBound⟩ := ops (orbitSample θ v) N R B hPos13
    (fun i hi => by rw [orbitSample, dif_pos hi]; exact hWitness.g hA _) hN'
    (hR.trans (pow_le_pow_right₀ (by linarith) (by omega))) hB
  have hDistSqBound := sq _ (hThetaGood.trans (le_div_self (by positivity) (pos c) t1)) dist_nonneg
  refine ⟨w, rat, (dist_triangle _ _ _).trans (by linarith),
    (hOrbitBound.conj2 hθ).mono (by linarith) fun p hp => ?_⟩
  rw [congrArg (boxAverage · N) (funext (reduce_orbitSample p.1 θ v))] at hp
  linarith [sq _ hp.2 dist_nonneg,
    dist_triangle (A.restrictValue p.1 w) (boxAverage (orbitSample θ (A.restrictValue p.1 v)) N) (subgroupProj S (A.restrictValue p.1 v))]

end AuxiliaryTheory.PrimeCoordinates.Lift
