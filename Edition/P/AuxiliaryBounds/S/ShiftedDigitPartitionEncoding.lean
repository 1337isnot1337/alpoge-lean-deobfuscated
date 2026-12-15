/- Reading edition
Bounds shifted digit combinations, counts source digit assignments, and uses an injective
integer encoding to control partition distance by the probability of disagreement.
-/

module
public import P.AuxiliaryBounds.S.ShiftedDigitResidueDecomposition
public import P.AuxiliaryBounds.E.EntropyFanoApproximationBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

theorem integer_lift_nonneg_lt {q : ℕ} [NeZero q] (X : SampleDomain → ZMod q) (o : SampleDomain) : 0 ≤ lift2 X o ∧ lift2 X o < q := by
  unfold lift2
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast ZMod.val_lt _⟩

theorem shiftedDigitCombination_mem_Icc {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') {v : ℤ} (hWitness : |v| ≤ 3 * H) (o : SampleDomain) :
    shiftedDigitCombination H N' v o ∈ Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ)) := by
  haveI : NeZero H := ⟨by omega⟩
  haveI : NeZero N' := ⟨by omega⟩
  obtain ⟨hLiftRNonneg, r1⟩ := integer_lift_nonneg_lt (coord2 H 0) o
  obtain ⟨a0, a1⟩ := integer_lift_nonneg_lt (coord2 N' 1) o
  obtain ⟨hLiftBNonneg, hLiftBLtN⟩ := integer_lift_nonneg_lt (coord2 N' 2) o
  have hHNonneg : (0 : ℤ) ≤ H := by positivity
  have hY : |lift2 (coord2 N' 2) o - lift2 (coord2 N' 1) o| ≤ (N' : ℤ) := by
    rw [abs_le]; constructor <;> linarith
  have hAbsVMulDiffLe : |v * (lift2 (coord2 N' 2) o - lift2 (coord2 N' 1) o)| ≤ 3 * H * N' := by
    rw [abs_mul]
    exact mul_le_mul hWitness hY (abs_nonneg _) (by positivity)
  have hHMulLiftLe : (H : ℤ) * lift2 (coord2 N' 1) o ≤ H * N' := mul_le_mul_of_nonneg_left a1.le hHNonneg
  have hHMulLiftNonneg : 0 ≤ (H : ℤ) * lift2 (coord2 N' 1) o := mul_nonneg hHNonneg a0
  obtain ⟨l1, hUpper⟩ := abs_le.mp hAbsVMulDiffLe
  rw [Finset.mem_Icc]
  unfold shiftedDigitCombination packedDigitValue digitDifference
  push_cast
  constructor <;> nlinarith

theorem card_shifted_interval_le {M : ℕ} (hM : 4 ≤ M) :
    (Finset.Icc (-(3 * M : ℤ)) (4 * M)).card ≤ 3 * M * M := by
  rw [Int.card_Icc]
  have : (4 * (M : ℤ) + 1 - -(3 * M)) ≤ 3 * M * M := by
    have : (4 : ℤ) ≤ M := by exact_mod_cast hM
    nlinarith
  have h2 : ((3 * M * M : ℕ) : ℤ) = 3 * M * M := by push_cast; ring
  omega

def encodeResidueDigit (p n c : ℕ) (q : ZMod (p ^ (n + 1)) × Fin c) : ℤ :=
  ((q.1.val : ℕ) : ℤ) + (p : ℤ) ^ (n + 1) * ((q.2 : ℕ) : ℤ)

theorem encodeResidueDigit_injective {p n c : ℕ} [NeZero p] : Function.Injective (encodeResidueDigit p n c) := by
  intro q q' h
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hQ : (0 : ℤ) < (p : ℤ) ^ (n + 1) := by positivity
  have hWitness : ∀ x : ZMod (p ^ (n + 1)), ((x.val : ℕ) : ℤ) < (p : ℤ) ^ (n + 1) := by
    intro x
    have := ZMod.val_lt x
    exact_mod_cast this
  have h1 : ((q.1.val : ℕ) : ℤ) = ((q'.1.val : ℕ) : ℤ) := by
    have := congrArg (· % (p : ℤ) ^ (n + 1)) h
    simp only [encodeResidueDigit] at this
    rwa [Int.add_mul_emod_self_left, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _) (hWitness _),
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (hWitness _)] at this
  have e1 : q.1 = q'.1 := ZMod.val_injective _ (by exact_mod_cast h1)
  have h2 : (p : ℤ) ^ (n + 1) * ((q.2 : ℕ) : ℤ) = (p : ℤ) ^ (n + 1) * ((q'.2 : ℕ) : ℤ) := by
    simp only [encodeResidueDigit] at h
    linarith
  have e2 : q.2 = q'.2 := Fin.ext (by exact_mod_cast mul_left_cancel₀ hQ.ne' h2)
  exact Prod.ext e1 e2

theorem card_source_digit_assignments {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    Fintype.card ((m : sourceDigitIndices H N') → Fin (SizedIndex.size (m : CoordSlot))) = H * (N' * N') := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [Finset.prod_coe_sort (sourceDigitIndices H N') fun m => SizedIndex.size m]
  unfold sourceDigitIndices
  rw [Finset.prod_insert (by
      rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h <;> simp [digitIndex] at this),
    Finset.prod_insert (by
      rw [Finset.mem_singleton]
      intro h
      have := congrArg (Prod.snd : ℕ × ℕ → ℕ) h
      simp [digitIndex] at this), Finset.prod_singleton]
  have e0 : SizedIndex.size (digitIndex H 0) = H := by show H - 2 + 2 = H; omega
  have e1 : SizedIndex.size (digitIndex N' 1) = N' := by show N' - 2 + 2 = N'; omega
  have e2 : SizedIndex.size (digitIndex N' 2) = N' := by show N' - 2 + 2 = N'; omega
  rw [e0, e1, e2]

theorem loc_shiftedDigitCombination (H N' : ℕ) (v : ℤ) : Loc (shiftedDigitCombination H N' v) := by
  have h0 : Loc (coord2 H 0) := ⟨_, coord_dependsOn_singleton H 0⟩
  have h1 : Loc (coord2 N' 1) := ⟨_, coord_dependsOn_singleton N' 1⟩
  have h2 : Loc (coord2 N' 2) := ⟨_, coord_dependsOn_singleton N' 2⟩
  exact FiniteProbability.loc_comp_binary h0 (FiniteProbability.loc_comp_binary h1 h2 Prod.mk)
    (fun r coordPair => (((r.val : ℕ) : ℤ) + (H : ℤ) * ((coordPair.1.val : ℕ) : ℤ)) + v * (((coordPair.2.val : ℕ) : ℤ) - ((coordPair.1.val : ℕ) : ℤ)))

theorem dist_partition_le_of_encoding_error {K : Type} [Field K] (W : EquivariantModel K) {p n c H N' : ℕ} [NeZero p] (hH : 2 ≤ H)
    (hN : 2 ≤ N') {Z : SampleDomain → ℤ} (hDataZ : Loc Z)
    (hZRange2 : ∀ o, Z o ∈ Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ)))
    {E : SampleDomain → ZMod (p ^ (n + 1))} {R : SampleDomain → Fin c} (hLocPair7 : Loc (pair2 E R)) (hc : p ^ (n + 1) * c ≤ H * N')
    {τ : ℝ} (hTauBound7 : 0 ≤ τ) (hErrLe9 : (prob fun o => Z o ≠ encodeResidueDigit p n c (E o, R o)) ≤ τ) :
    dist (partitionValue W Z) (partitionValue W (pair2 E R)) ≤ 2 * hKBound6 τ (2 * Real.log (H * N') + 2) := by
  have zeroInput : SampleDomain := fun _ => 0
  haveI : Nonempty (ZMod (p ^ (n + 1)) × Fin c) := ⟨(E zeroInput, R zeroInput)⟩
  have hM : 4 ≤ H * N' := by nlinarith
  have hLogKLe : ∀ k : ℕ, k ≤ 3 * (H * N') * (H * N') → Real.log k ≤ 2 * Real.log (H * N') + 2 := by
    intro k hk
    have := log_le_two_log_add_two (by omega : 1 ≤ H * N') hk
    push_cast at this
    exact this
  refine dist_partition_le_of_mutual_approx W hDataZ hLocPair7 (encodeResidueDigit p n c) (Function.invFun (encodeResidueDigit p n c))
    (Finset.Icc (-(3 * (H * N' : ℕ) : ℤ)) (4 * (H * N' : ℕ))) Finset.univ hZRange2 (fun _ => Finset.mem_univ _) hTauBound7
    hErrLe9 ?_ (hLogKLe _ (card_shifted_interval_le hM)) (hLogKLe _ ?_)
  · refine (FiniteProbability.prob_mono fun o h1 h2 => h1 ?_).trans hErrLe9
    rw [h2]
    exact (Function.leftInverse_invFun encodeResidueDigit_injective (E o, R o)).symm
  · rw [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    nlinarith

end ZeroEstimates
