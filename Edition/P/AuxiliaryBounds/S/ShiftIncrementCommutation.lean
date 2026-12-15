/- Reading edition
Shows the shift increment map commutes with box sums, folded sums, box averages, orbit
samples, subgroup projections, stabilizer projections, and the fixed-point projection.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.PrimeCoordinates.F.FiniteStabilizerProjectionSampling
public import P.AuxiliaryBounds.T.TowerConstantsAndTransferSites
import P.AuxiliaryBounds.I.IntegerFibreInterpolationEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

section Field
variable {K : Type} [Field K] {W : EquivariantModel K} (c : Core W)

theorem shiftIncrement_boxSum (u : ℕ → c.W'.M.F) (N : ℕ) :
    c.shiftIncrement (PrimeCoordinates.boxSum u N) = PrimeCoordinates.boxSum (fun i => c.shiftIncrement (u i)) N := by
  induction N with
  | zero => exact c.shift_increment_zero2
  | succ n ih =>
    show c.shiftIncrement (PrimeCoordinates.boxSum u n ⊞₂ u n) = PrimeCoordinates.boxSum (fun i => c.shiftIncrement (u i)) n ⊞₂ c.shiftIncrement (u n)
    rw [c.shift_increment_box, ih]

theorem shiftIncrement_foldr {σ : Type} (l : List σ) (u : σ → c.W'.M.F) :
    c.shiftIncrement ((l.map u).foldr (· ⊞₂ ·) 0) = (l.map fun i => c.shiftIncrement (u i)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => exact c.shift_increment_zero2
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [c.shift_increment_box, ih]

theorem shiftIncrement_boxAverage (u : ℕ → c.W'.M.F) (N : ℕ) : c.shiftIncrement (PrimeCoordinates.boxAverage u N) = boxAverage (fun i => c.shiftIncrement (u i)) N := by
  unfold PrimeCoordinates.boxAverage
  rw [c.shift_increment_smul, shiftIncrement_boxSum]

theorem shift_increment_finset_box_sum {σ : Type} (s : Finset σ) (u : σ → c.W'.M.F) : c.shiftIncrement (coneSum s u) = coneSum s fun i => c.shiftIncrement (u i) := shiftIncrement_foldr c s.toList u

theorem shiftIncrement_orbitSample {S : Subgroup RenamingGroup} {N : ℕ} (θ : Fin N → S) (u : c.W'.M.F) (i : ℕ) :
    c.shiftIncrement (Lift.orbitSample θ u i) = Lift.orbitSample θ (c.shiftIncrement u) i := by
  unfold Lift.orbitSample
  by_cases h : i < N <;> simp [h, c.shift_increment_renaming_smul2]

theorem shiftIncrement_subgroupProj (S : Subgroup RenamingGroup) [Finite S] (u : c.W'.M.F) : c.shiftIncrement (Lift.subgroupProj S u) = Lift.subgroupProj S (c.shiftIncrement u) := by
  haveI : Fintype S := Fintype.ofFinite S
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * norm2 u ^ 2 / ε ^ 2)
  have hNPos2 : 0 < N := by
    have : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    exact_mod_cast this
  have h1 := Lift.expected_sq_dist_orbit_average_le S (u := u) (R := norm2 u) le_rfl hNPos2
  have h2 := Lift.expected_sq_dist_orbit_average_le S (u := c.shiftIncrement u) (R := norm2 u) (le_of_eq (c.pushforward_gram_and_norm_from_zero u u).2) hNPos2
  have h3 := add_le_add h1 h2
  rw [← Finset.expect_add_distrib] at h3
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h3
  have hm : c.shiftIncrement (PrimeCoordinates.boxAverage (Lift.orbitSample θ u) N) = PrimeCoordinates.boxAverage (Lift.orbitSample θ (c.shiftIncrement u)) N := by
    rw [shiftIncrement_boxAverage]
    congr 1
    funext i
    exact shiftIncrement_orbitSample c θ u i
  have hd : dist (c.shiftIncrement (Lift.subgroupProj S u)) (Lift.subgroupProj S (c.shiftIncrement u)) ≤
      dist (PrimeCoordinates.boxAverage (Lift.orbitSample θ u) N) (Lift.subgroupProj S u) +
        dist (PrimeCoordinates.boxAverage (Lift.orbitSample θ (c.shiftIncrement u)) N) (Lift.subgroupProj S (c.shiftIncrement u)) := by
    calc _ ≤ dist (c.shiftIncrement (Lift.subgroupProj S u)) (c.shiftIncrement (PrimeCoordinates.boxAverage (Lift.orbitSample θ u) N)) +
          dist (c.shiftIncrement (PrimeCoordinates.boxAverage (Lift.orbitSample θ u) N)) (Lift.subgroupProj S (c.shiftIncrement u)) := dist_triangle _ _ _
      _ = _ := by rw [c.isometry_shift_increment.dist_eq, dist_comm, hm]
  have hNPosReal : (0 : ℝ) < N := by exact_mod_cast hNPos2
  have hb : 4 * norm2 u ^ 2 / N < ε ^ 2 := by
    rw [div_lt_iff₀ hNPosReal]
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  have e : 4 * norm2 u ^ 2 / N = 2 * (norm2 u ^ 2 / N + norm2 u ^ 2 / N) := by ring
  set a := dist (PrimeCoordinates.boxAverage (Lift.orbitSample θ u) N) (Lift.subgroupProj S u)
  set b := dist (PrimeCoordinates.boxAverage (Lift.orbitSample θ (c.shiftIncrement u)) N) (Lift.subgroupProj S (c.shiftIncrement u))
  have ha : 0 ≤ a := dist_nonneg
  have hb' : 0 ≤ b := dist_nonneg
  have hab : a ^ 2 + b ^ 2 ≤ norm2 u ^ 2 / N + norm2 u ^ 2 / N := hθ
  have hsq : (a + b) ^ 2 < ε ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hle : a + b ≤ ε := by nlinarith
  linarith

theorem shiftIncrement_stabilizerProj {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) (u : c.W'.M.F) : c.shiftIncrement (stabilizerProj Z u) = stabilizerProj Z (c.shiftIncrement u) := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨I, h1, h2⟩ :=
    ((Lift.eventually_dist_stabilizerProj_le hDataZ u (half_pos hε)).and (Lift.eventually_dist_stabilizerProj_le hDataZ (c.shiftIncrement u) (half_pos hε))).exists
  haveI := Lift.finite_finiteStabilizer Z I
  calc dist (c.shiftIncrement (stabilizerProj Z u)) (stabilizerProj Z (c.shiftIncrement u))
      ≤ dist (c.shiftIncrement (stabilizerProj Z u)) (c.shiftIncrement (Lift.subgroupProj (Lift.finiteStabilizer Z I) u)) +
          dist (c.shiftIncrement (Lift.subgroupProj (Lift.finiteStabilizer Z I) u)) (stabilizerProj Z (c.shiftIncrement u)) := dist_triangle _ _ _
    _ = dist (Lift.subgroupProj (Lift.finiteStabilizer Z I) u) (stabilizerProj Z u) +
          dist (Lift.subgroupProj (Lift.finiteStabilizer Z I) (c.shiftIncrement u)) (stabilizerProj Z (c.shiftIncrement u)) := by
        rw [c.isometry_shift_increment.dist_eq, dist_comm, shiftIncrement_subgroupProj]
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring

theorem shiftIncrement_fixedProj (u : c.W'.M.F) : c.shiftIncrement (fixedProj u) = fixedProj (c.shiftIncrement u) := by
  have hDataZ : Loc (fun _ : SampleDomain => ()) := ⟨∅, fun _ _ _ => rfl⟩
  rw [← stabilizer_proj_const () u, ← stabilizer_proj_const () (c.shiftIncrement u)]
  exact shiftIncrement_stabilizerProj c hDataZ u

theorem shift_increment_index_element2 (I : Finset CoordSlot) : c.shiftIncrement (indexElement c.W' I) = indexElement W I := by
  show FiniteRankModel.mapFiltration c.φ (c.size2 Unit) (c.W'.F (PartitionPath.negStep ⊤ I)) = W.F (PartitionPath.negStep ⊤ I)
  exact c.F _ (negStep_top_adapted I)

end Field

section Char
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} (c : Core W)

theorem shift_increment_fibre_interp_int {k : ℕ} (e : Fin k → ℤ) (he : Function.Injective fun i => (e i : AlgebraicClosure (ZMod p)))
    (z : Fin k → c.W'.M.F) (s : ℤ) : c.shiftIncrement (hDataZ p e z s) = hDataZ p e (fun v => c.shiftIncrement (z v)) s := (map_filtration_of_dim_preserving p he c.φ (c.size2 Unit) z s).symm

end Char

end ZeroEstimates
