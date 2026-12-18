/- Reading edition
Finite subgroupProj approximates local stabilizerProj. For IsRat v, DegreeEstimates,
10 ≤ C₀, orbit averages give IsRat w near subgroupProj S v and for most good primes.
-/

module

public import P.PrimeCoordinates.R.RationalApproxUnderPrimeReduction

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
  haveI := finite_renamingSubgroup I
  Finite.of_injective (fun g : finiteStabilizer Z I => (⟨g.1.1, g.2.2⟩ : renamingSubgroup I)) fun _ _ h =>
    Subtype.ext (Subtype.ext (Subtype.mk.inj h))

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X]
  [SMulCommClass RenamingGroup ℝ≥0 X]

abbrev subgroupProj (S : Subgroup RenamingGroup) (u : X) : X := proj {y | ∀ g ∈ S, g • y = y} u

theorem closedConvex_fixedPoints (S : Subgroup RenamingGroup) : NonemptyClosedConvexSet {y : X | ∀ g ∈ S, g • y = y} :=
  (fixed_set_closed_subcone (S : Set RenamingGroup)).1.closed_convex_nonempty (fixed_set_closed_subcone (S : Set RenamingGroup)).2
theorem dist_subgroupProj_le (S : Subgroup RenamingGroup) (u u' : X) : dist (subgroupProj S u) (subgroupProj S u') ≤ dist u u' := by
  simpa only [NNReal.coe_one, one_mul] using (lipschitz_proj (closedConvex_fixedPoints S)).dist_le_mul u u'

theorem eventually_dist_stabilizerProj_le {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ I in atTop, dist (subgroupProj (finiteStabilizer Z I) u) (stabilizerProj Z u) ≤ ε := by
  obtain ⟨I, -, hI⟩ := finite_stabilizer_proj_approx hDataZ u hε ∅
  filter_upwards [eventually_ge_atTop I] with I' hI'
  have e : {y : X | ∀ g ∈ finiteStabilizer Z I', g • y = y} = {y | ∀ g : RenamingGroup, rename2 g Z = Z → Renaming g.1 I' → g • y = y} :=
    Set.ext fun _ => ⟨fun h g h₁ h₂ => h g ⟨h₁, h₂⟩, fun h g hg => h g hg.1 hg.2⟩
  rw [subgroupProj, e]
  exact hI I' hI'

def orbitSample {S : Subgroup RenamingGroup} {N : ℕ} (θ : Fin N → S) (u : X) (i : ℕ) : X :=
  if h : i < N then (θ ⟨i, h⟩).1 • u else u

theorem expected_sq_dist_orbit_average_le (S : Subgroup RenamingGroup) [Fintype S] {u : X} {R : ℝ} (hu : norm2 u ≤ R) {N : ℕ} (hN : 0 < N) :
    (𝔼 θ : Fin N → S, dist (boxAverage (orbitSample θ u) N) (subgroupProj S u) ^ 2) ≤ R ^ 2 / N := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  refine (mean_sq_subgroup_average_error_le S u hN).trans ?_
  gcongr
  exact normOf_nonneg u
end Cone

variable {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} {C₀ : ℕ}

theorem reduce_orbitSample (P) {S : Subgroup RenamingGroup} {N : ℕ} (θ : Fin N → S) (v : A.M.F) (i : ℕ) :
    A.reduceFiltration P (orbitSample θ v i) = orbitSample θ (A.reduceFiltration P v) i := by
  unfold orbitSample
  split_ifs
  exacts [reduce_smul_action P _ v, rfl]

private theorem scaled_sampling_error_le {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have hLPos : 0 < l := by linarith
  have hNPos : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring

theorem exists_rat_subgroupProj_approx (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in scaleFilter, ∀ (S : Subgroup RenamingGroup) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (subgroupProj S v) ≤ 2 * s.invLambdaPow c ∧
      ForMostGoodPrimes (2 * s.invLambdaPow c) fun p : PrimeInDyadicInterval C₀ s.J => dist (A.reduceFiltration p.1 w) (subgroupProj S (A.reduceFiltration p.1 v)) ≤ 2 * s.invLambdaPow c := by
  obtain ⟨C', hC'⟩ := exists_rat_approx_boxAverage hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', eventually_le_lambda 3, eventually_invPowers_pos_antitone] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B hWitness hR hB
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have hNormVLeR : norm2 v ≤ R := (hWitness.range.norm_le_of_boundedBy A.mass).1
  have small := scaled_sampling_error_le hl ((normOf_nonneg v).trans hNormVLeR) hR low
  have hInvLambdaPowLeOne : s.invLambdaPow c ≤ 1 := by simpa [Sc.invLambdaPow] using anti (Nat.zero_le c)
  have hInvLambdaPowLe : s.invLambdaPow (5 * c + 2) ≤ s.invLambdaPow c := anti (by omega)
  obtain ⟨θ, hθ, hThetaCondition⟩ := ForMostGoodPrimes.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (boxAverage (orbitSample θ v) N) (subgroupProj S v) ^ 2)
    (fun θ p => dist (boxAverage (orbitSample θ (A.reduceFiltration p.1 v)) N) (subgroupProj S (A.reduceFiltration p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (expected_sq_dist_orbit_average_le S hNormVLeR hN) (pos c)
    (ForMostGoodPrimes.of_forall2 le_rfl fun p => expected_sq_dist_orbit_average_le S ((reduce_firstMoment_and_norm p.1 v).2.trans_le hNormVLeR) hN)
  have rat : ∀ i < N, IsRat d (orbitSample θ v i) R B := fun i hi => by
    rw [orbitSample, dite_eq_left hi]
    exact hWitness.g hA _
  obtain ⟨w, hw, hMeanApprox, hMeanBound⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (hMeanBound.conj2 hThetaCondition).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (boxAverage (orbitSample θ v) N) (subgroupProj S v) ≤ s.invLambdaPow c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) hInvLambdaPowLeOne).trans small))
    linarith [dist_triangle w (boxAverage (orbitSample θ v) N) (subgroupProj S v)]
  · simp only [reduce_orbitSample] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.reduceFiltration p.1 w) (boxAverage (orbitSample θ (A.reduceFiltration p.1 v)) N) (subgroupProj S (A.reduceFiltration p.1 v))]

end AuxiliaryTheory.PrimeCoordinates.Lift
