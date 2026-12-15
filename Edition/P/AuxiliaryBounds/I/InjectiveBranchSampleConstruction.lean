/- Reading edition
Replaces colliding branch samples with a fixed injective tuple, constructs the associated
matrix data, and bounds the proportion of samples failing the projective injectivity
condition.
-/

module
public import P.AuxiliaryBounds.C.ChebyshevGeneralPositionSetup
public import P.AuxiliaryBounds.P.PartitionNormBounds
public import P.AuxiliaryBounds.S.ShiftedDigitPartitionEncoding

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {Y N' H' k : ℕ} {G : Subgroup RenamingGroup} [Fintype G]

def defaultBranchSample (hk : k ≤ H') : Fin k → (Bool × Fin H') × G :=
  fun j => ((false, ⟨j, lt_of_lt_of_le j.2 hk⟩), 1)

open Classical in
def ensureInjectiveSample (Y H' : ℕ) (hk : k ≤ H') (x : Fin k → (Bool × Fin H') × G) : Fin k → (Bool × Fin H') × G :=
  if Function.Injective (fun j => Branching.branchSpace Y H' (x j).1) then x else defaultBranchSample hk

namespace BranchSampleConstruction

theorem sqrt_log_product_bound_weaken (Y N' : ℕ) {r : ℝ} (h : r ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) :
    r ≤ Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2) :=
  h.trans (Real.sqrt_le_sqrt (by push_cast; linarith))

theorem one_le_branch_value (Y H' : ℕ) (y : Bool × Fin H') : 1 ≤ Branching.branchSpace Y H' y := by
  unfold Branching.branchSpace; split_ifs <;> omega

theorem branch_value_le_upper_bound (Y H' : ℕ) (y : Bool × Fin H') : Branching.branchSpace Y H' y ≤ Y + H' := by
  have := y.2.2
  unfold Branching.branchSpace; split_ifs <;> omega

omit [Fintype G] in
theorem corrected_branch_values_injective (Y H' : ℕ) (hk : k ≤ H') (x : Fin k → (Bool × Fin H') × G) :
    Function.Injective (fun j => Branching.branchSpace Y H' (ensureInjectiveSample Y H' hk x j).1) := by
  unfold ensureInjectiveSample
  split_ifs with h
  · exact h
  · intro i j hij
    simp only [defaultBranchSample, Branching.branchSpace, Bool.false_eq_true, ite_false] at hij
    exact Fin.ext (by omega)

theorem moved_scaled_neg_step_adapted (Y N' : ℕ) {θ : ℝ≥0} (hθ : 0 < θ) (g : RenamingGroup) :
    (((PartitionPath.negStep ⊤ (sourceDigitIndices Y N')).scale_transfer_props θ).move g.1).IsAdapted2 :=
  chainClosure_reachable.move (chainClosure_reachable.scale (negStep_top_adapted _) (by exact_mod_cast hθ)) g.2

end BranchSampleConstruction

open BranchSampleConstruction in
def branchMatrixData (A : ArithmeticModel) (Y N' H' : ℕ) (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hHPos3 : H' ≤ Y)
    (hk : k ≤ H') (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (x : Fin k → (Bool × Fin H') × G) :
    ModularBranchData A (2 * Y) t (k * t) (Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  mappedLift j := !![1, -Branching.branchSpace Y H' (ensureInjectiveSample Y H' hk x j).1; 0, 1]
  det_eq j := by simp [Matrix.det_fin_two]
  pairwise_first_rows_independent i j hij := by
    intro h
    apply hij
    apply corrected_branch_values_injective Y H' hk x
    simp at h
    show Branching.branchSpace Y H' (ensureInjectiveSample Y H' hk x i).1 = Branching.branchSpace Y H' (ensureInjectiveSample Y H' hk x j).1
    omega
  sup_le j := by
    have h1 := one_le_branch_value Y H' (ensureInjectiveSample Y H' hk x j).1
    have h2 := BranchSampleConstruction.branch_value_le_upper_bound Y H' (ensureInjectiveSample Y H' hk x j).1
    have h3 : ((Branching.branchSpace Y H' (ensureInjectiveSample Y H' hk x j).1).natAbs : ℤ) = Branching.branchSpace Y H' (ensureInjectiveSample Y H' hk x j).1 :=
      Int.natAbs_of_nonneg (by omega)
    unfold matrixHeight
    refine Finset.sup_le fun q _ => ?_
    rcases q with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp <;> omega
  pathIdentity := rfl
  scaledPartitionFamily j := PartitionPath.F (Setoid.ker (shiftedDigitCombination Y N' (Branching.branchSpace Y H' (ensureInjectiveSample Y H' hk x j).1)))
  secondPath j := ((PartitionPath.negStep ⊤ (sourceDigitIndices Y N')).scale_transfer_props θ).move ((ensureInjectiveSample Y H' hk x j).2 : RenamingGroup).1
  plus j := ⟨partitionPath_isAdapted (loc_shiftedDigitCombination _ _ _), moved_scaled_neg_step_adapted Y N' hθ _⟩
  norm_le_of_boundedBy j := by
    have hR := partition_norms_le_sqrt_two_log A.toEquivariantModel hY hN
    refine ⟨sqrt_log_product_bound_weaken Y N' (hR.2.1 _), ?_⟩
    have hs : ((PartitionPath.negStep ⊤ (sourceDigitIndices Y N')).scale_transfer_props θ).IsAdapted2 :=
      chainClosure_reachable.scale (negStep_top_adapted _) (by exact_mod_cast hθ)
    have g2 := ((ensureInjectiveSample Y H' hk x j).2 : RenamingGroup).2
    show norm2 (A.F (((PartitionPath.negStep ⊤ (sourceDigitIndices Y N')).scale_transfer_props θ).move ((ensureInjectiveSample Y H' hk x j).2 : RenamingGroup).1)) ≤ _
    rw [(EquivariantModel.degree_norm_embed _ (moved_scaled_neg_step_adapted Y N' hθ _)).2, hs.norm_move g2,
      (negStep_top_adapted _).norm_scale (by exact_mod_cast hθ), ← (EquivariantModel.degree_norm_embed A.toEquivariantModel (negStep_top_adapted _)).2]
    have h0 : 0 ≤ norm2 (A.F (PartitionPath.negStep ⊤ (sourceDigitIndices Y N'))) := dist_nonneg
    refine sqrt_log_product_bound_weaken Y N' ?_
    calc (θ : ℝ) * norm2 (A.F (PartitionPath.negStep ⊤ (sourceDigitIndices Y N')))
        ≤ 1 * norm2 (A.F (PartitionPath.negStep ⊤ (sourceDigitIndices Y N'))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hθ₁) h0
      _ = norm2 (indexElement A.toEquivariantModel (sourceDigitIndices Y N')) := one_mul _
      _ ≤ _ := hR.2.2
  read j := by
    have := one_le_branch_value Y H' (ensureInjectiveSample Y H' hk x j).1
    simp
    omega

private theorem branch_matrix_point_eq_residue (A : ArithmeticModel) {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y) (hN : 2 ≤ N') (hHPos3 : H' ≤ Y)
    (hk : k ≤ H') (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (x : Fin k → (Bool × Fin H') × G) (P : Nat.Primes)
    (j : Fin k) :
    (branchMatrixData A Y N' H' t θ hY hN hHPos3 hk ht hθ hθ₁ x).branchSpace P j =
      ((algebraMap (ZMod (P : ℕ)) (algClosureZMod P) ((Branching.branchSpace Y H' (ensureInjectiveSample Y H' hk x j).1 : ℤ) : ZMod (P : ℕ)) :
        algClosureZMod P) : OnePoint (algClosureZMod P)) := by
  rw [map_intCast]
  simp [branchMatrixData, ModularBranchData.branchSpace]

private theorem orbit_injective_iff_distinct_nonzero {P : Nat.Primes} (hCompatible6 : Y ≤ (P : ℕ)) (hPLeYAddH : (P : ℕ) ≤ Y + H')
    (hFourHAddKLeP : 4 * H' + k ≤ (P : ℕ)) (y : Fin k → (Bool × Fin H') × G) :
    IsInjectiveInSet (orbitPoint5 (P : ℕ) Y H' G) (excludedProjectivePoints (P : ℕ) H' k) y ↔
      Function.Injective (fun j => ((Branching.branchSpace Y H' (y j).1 : ℤ) : ZMod (P : ℕ))) ∧
        ∀ j, ((Branching.branchSpace Y H' (y j).1 : ℤ) : ZMod (P : ℕ)) ≠ 0 := by
  have hinj : Function.Injective (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (PrimeFieldClosure (P : ℕ)) c : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ)))) :=
    OnePoint.coe_injective.comp (algebraMap (ZMod (P : ℕ)) (PrimeFieldClosure (P : ℕ))).injective
  unfold IsInjectiveInSet
  refine and_congr ⟨fun h i j hij => h (by simp only [Function.comp, orbitPoint5, hij]), fun h => hinj.comp h⟩
    (forall_congr' fun j => ⟨?_, fun h0 => ⟨_, rfl, Branching.sample_residue_not_mem_reserved_block hCompatible6 hPLeYAddH hFourHAddKLeP _, h0⟩⟩)
  rintro ⟨c, hcs, -, hc0⟩ h0
  exact hc0 ((hinj hcs).symm.trans h0)

theorem good_prime_iff_corrected_injective (A : ArithmeticModel) {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y) (hN : 2 ≤ N') (hHPos3 : H' ≤ Y) (hk : k ≤ H')
    (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) {P : Nat.Primes} (hCompatible6 : Y ≤ (P : ℕ)) (hPLeYAddH : (P : ℕ) ≤ Y + H')
    (hFourHAddKLeP : 4 * H' + k ≤ (P : ℕ)) (x : Fin k → (Bool × Fin H') × G) :
    (branchMatrixData A Y N' H' t θ hY hN hHPos3 hk ht hθ hθ₁ x).Good P ↔
      IsInjectiveInSet (orbitPoint5 (P : ℕ) Y H' G) (excludedProjectivePoints (P : ℕ) H' k) (ensureInjectiveSample Y H' hk x) := by
  rw [orbit_injective_iff_distinct_nonzero hCompatible6 hPLeYAddH hFourHAddKLeP]
  have hinj : Function.Injective (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (algClosureZMod P) c : algClosureZMod P) : OnePoint (algClosureZMod P))) :=
    OnePoint.coe_injective.comp (algebraMap (ZMod (P : ℕ)) (algClosureZMod P)).injective
  have hf : (branchMatrixData A Y N' H' t θ hY hN hHPos3 hk ht hθ hθ₁ x).branchSpace P = fun j => (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (algClosureZMod P) c : algClosureZMod P) : OnePoint (algClosureZMod P)))
        ((Branching.branchSpace Y H' (ensureInjectiveSample Y H' hk x j).1 : ℤ) : ZMod (P : ℕ)) :=
    funext fun j => branch_matrix_point_eq_residue A hY hN hHPos3 hk ht hθ hθ₁ x P j
  unfold ModularBranchData.Good
  rw [hf]
  refine and_congr (hinj.of_comp_iff _) (forall_congr' fun j => ?_)
  have h0 : ((0 : algClosureZMod P) : OnePoint (algClosureZMod P)) = (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (algClosureZMod P) c : algClosureZMod P) : OnePoint (algClosureZMod P))) 0 := by simp
  rw [h0]
  exact hinj.ne_iff

theorem ensure_injective_eq_self {P : Nat.Primes} (hk : k ≤ H') {x : Fin k → (Bool × Fin H') × G}
    (hx : IsInjectiveInSet (orbitPoint5 (P : ℕ) Y H' G) (excludedProjectivePoints (P : ℕ) H' k) x) : ensureInjectiveSample Y H' hk x = x := by
  unfold ensureInjectiveSample
  rw [if_pos]
  intro i j hij
  apply hx.1
  dsimp only at hij
  simp only [Function.comp, orbitPoint5, hij]

open Classical in
theorem bad_tuple_fraction_le [NeZero H'] {P : Nat.Primes} (hHPos3 : H' ≤ Y) (hk : k ≤ H') (hCompatible6 : Y ≤ (P : ℕ))
    (hPLeYAddH : (P : ℕ) ≤ Y + H') (hFourHAddKLeP : 4 * H' + k ≤ (P : ℕ)) :
    ((Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G =>
        ¬ IsInjectiveInSet (orbitPoint5 (P : ℕ) Y H' G) (excludedProjectivePoints (P : ℕ) H' k) x).card : ℝ) /
      Fintype.card (Fin k → (Bool × Fin H') × G) ≤ (k : ℝ) * (k + 1) / H' := by
  set badAssignment : (Fin k → Bool × Fin H') → Prop := fun a =>
    ¬ (Function.Injective (fun i => ((Branching.branchSpace Y H' (a i) : ℤ) : ZMod (P : ℕ))) ∧
      ∀ i, ((Branching.branchSpace Y H' (a i) : ℤ) : ZMod (P : ℕ)) ≠ 0) with hCountable
  have hFilteredCard : (Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G =>
      ¬ IsInjectiveInSet (orbitPoint5 (P : ℕ) Y H' G) (excludedProjectivePoints (P : ℕ) H' k) x) =
      Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G => badAssignment (fun i => (x i).1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, orbit_injective_iff_distinct_nonzero hCompatible6 hPLeYAddH hFourHAddKLeP, hCountable]
  have hcard : (Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G => badAssignment (fun i => (x i).1)).card =
      (Finset.univ.filter badAssignment).card * Fintype.card (Fin k → G) := by
    rw [← Finset.card_univ (α := Fin k → G), ← Finset.card_product]
    refine Finset.card_nbij' (fun x => (fun i => (x i).1, fun i => (x i).2))
      (fun selectedCoordinates i => (selectedCoordinates.1 i, selectedCoordinates.2 i)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
        Finset.coe_univ, Set.mem_prod, Set.mem_univ, and_true] at hx ⊢
      exact hx
    · intro selectedCoordinates hab
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
        Finset.coe_univ, Set.mem_prod, Set.mem_univ, and_true] at hab ⊢
      exact hab
    · intro x _
      rfl
    · intro selectedCoordinates _
      rfl
  have hFunctionCardEq : Fintype.card (Fin k → (Bool × Fin H') × G) =
      Fintype.card (Fin k → Bool × Fin H') * Fintype.card (Fin k → G) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, mul_pow]
  have hG : 0 < Fintype.card (Fin k → G) := Fintype.card_pos
  rw [hFilteredCard, hcard, hFunctionCardEq]
  push_cast
  rw [mul_div_mul_right _ _ (by exact_mod_cast hG.ne')]
  convert Branching.collision_or_zero_probability_le (H := Y) (p := (P : ℕ)) (by omega) (by omega) (by omega) k using 3

end ZeroEstimates
