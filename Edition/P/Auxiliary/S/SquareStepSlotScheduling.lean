/- Reading edition
Defines coordinates, slot labels, rotated points and row schedules for the square step,
and proves equivalences between pairing constraints and scheduled constraints plus bounds
on loads and squared potentials.
-/

module

public import P.Auxiliary.C.ChainSegmentAuxiliaryExpansion
public import P.Auxiliary.S.SquareStepRowProfileOptimization

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable {D depth4 X Λ W : Type} [Fintype D] [Fintype depth4] [Fintype X] {z : ℕ} [Fact (2 ≤ z)]

abbrev squareCoords (D depth4 : Type) := D × ExtendedLabel D depth4 × ExtendedLabel D depth4

section cells
variable (cl : squareCoords D depth4 → Bool → Fin z → Λ) (g : TaggedIndex D depth4)
def slotLabels : Fin 4 → Fin z → Λ := ![cl (falseTaggedIndex g) false, cl (taggedIndexImage g) false, cl (falseTaggedIndex g) true, cl (taggedIndexImage g) true]
def widthFactor (s : ℕ × ℕ) (v : Fin 4) (p : ℕ) : Λ :=
  slotLabels cl g v (.ofNat z (p + (![s.1, s.2, s.1, s.2] v - quarterMin s * 4)))
def rowSlot (b : Bool) (p : Fin 5) (s : Bool) : Fin 4 :=
  cond s (![sideVertex (!b) false false, sideVertex (!b) true false, 2, 2, 3] p) (![0, 2, 0, 0, 1] p)
abbrev squareSlot (D depth4 Λ : Type) (z : ℕ) := Λ ⊕ (TaggedIndex D depth4 × Fin 4) × Bool × Fin z
def slotOf (b : Bool) (s : ℕ × ℕ) (p : Fin 5) (t : Bool) (j : Fin z) : squareSlot D depth4 Λ z :=
  let v := rowSlot b p t
  let u := cond t (.inl (widthFactor cl g s v j)) (.inr ((g, v), false, j))
  ![u, u, .inr ((g, v), true, j), .inl (slotLabels cl g v j), .inl (slotLabels cl g v j)] p
end cells

variable (π : D → Equiv.Perm X) (cl : squareCoords D depth4 → Bool → Fin z → Λ) (n : squareCoords D depth4 → X → ℕ)
def rotatedPoint (g : TaggedIndex D depth4) (v : Fin 4) (o : X) : X × ExtendedLabel D depth4 := (fourPermutations π g v o, extendedLabelTuple g v)
lemma rotatedPoint_injective (g : TaggedIndex D depth4) (v) : (rotatedPoint π g v).Injective := by
  exact fun x y h => (fourPermutations π g v).injective (congrArg Prod.fst h)
def pairCounts (o : X) (g : TaggedIndex D depth4) : ℕ × ℕ := (n (falseTaggedIndex g) o, n (taggedIndexImage g) o)
def combined_hypotheses (a : X × ExtendedLabel D depth4 → Λ → W) : Prop :=
  (∀ (k : ComplementaryIndex D depth4) o (j : Fin z), j < n k o →
    a (o, k.1.2.1) (cl k false j) = a (π k.1.1 o, k.1.2.2) (cl k true j)) ∧
  ∀ g o, (∀ j : Fin z, j < n (falseTaggedIndex g) o - quarterMin (pairCounts n o g) * 4 →
      a (rotatedPoint π g 0 o) (slotLabels cl g 0 j) = a (rotatedPoint π g 2 o) (slotLabels cl g 2 j)) ∧
    ∀ j : Fin z, j < n (taggedIndexImage g) o - quarterMin (pairCounts n o g) * 4 →
      a (rotatedPoint π g 1 o) (slotLabels cl g 1 j) = a (rotatedPoint π g 3 o) (slotLabels cl g 3 j)
def cmFieldPropertiesProof (a : X × ExtendedLabel D depth4 → Λ → W) (g : TaggedIndex D depth4) (o : X) (j : ℕ) : Fin 4 → Fin 4 → W :=
  blockEntry (widthFactor cl g (pairCounts n o g)) j fun v => a (rotatedPoint π g v o)

variable {π cl n}
lemma forall_lt_split {a m : ℕ} (h : m ≤ a) (h' : a ≤ z) (P : Fin z → Prop) : (∀ j : Fin z, j < a → P j) ↔
    (∀ j : Fin z, j < a - m → P j) ∧ ∀ p < m, P (.ofNat z (p + (a - m))) := by
  refine ⟨fun H => ⟨fun j hj => H j (by omega),
    fun p hp => H _ ((Nat.mod_le _ _).trans_lt (by omega))⟩,
    fun ⟨H1, H2⟩ j hj => if h : (j : ℕ) < a - m then H1 j h else ?_⟩
  convert H2 (j - (a - m)) (by omega)
  ext; rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
lemma forall_lt_mul_four {c : ℕ} (hc : c ≤ z) (P : ℕ → Prop) :
    (∀ p < c * 4, P p) ↔ ∀ j : Fin z, j < c → ∀ r : Fin 4, P (r + 4 * j) := by
  refine ⟨fun H j hj r => H _ (by omega), fun H p hp => ?_⟩
  have := H ⟨p / 4, by omega⟩ (show p / 4 < c by omega) ⟨p % 4, by omega⟩
  simpa [Nat.mod_add_div] using this
lemma quarter_le_counts (o : X) (g : TaggedIndex D depth4) :
    quarterMin (pairCounts n o g) * 4 ≤ n (falseTaggedIndex g) o ∧ quarterMin (pairCounts n o g) * 4 ≤ n (taggedIndexImage g) o := by
  exact le_min_iff.mp (quarterMin_mul_le _)

lemma constraints_iff_split (hn : ∀ k o, n k o ≤ z) (a : X × ExtendedLabel D depth4 → Λ → W) :
    (∀ k o (j : Fin z), j < n k o → a (normalize_permutation_endpoints π k.1 false o, cond false k.2.2 k.2.1) (cl k false j) =
      a (normalize_permutation_endpoints π k.1 true o, cond true k.2.2 k.2.1) (cl k true j)) ↔
    combined_hypotheses π cl n a ∧ ∀ u : (TaggedIndex D depth4 × X) × Fin z, u.2 < quarterMin (pairCounts n u.1.2 u.1.1) →
      cmFieldPropertiesProof π cl n a u.1.1 u.1.2 u.2 0 = cmFieldPropertiesProof π cl n a u.1.1 u.1.2 u.2 2 ∧
      cmFieldPropertiesProof π cl n a u.1.1 u.1.2 u.2 1 = cmFieldPropertiesProof π cl n a u.1.1 u.1.2 u.2 3 := by
  simp only [index_partition_bijective.surjective.forall, Sum.forall, Sum.elim_inl, Sum.elim_inr, combined_hypotheses, and_assoc,
    Prod.forall (β := Fin z), Prod.forall (β := X)]
  refine and_congr Iff.rfl (forall_and.symm.trans (Iff.trans (forall_congr' fun g =>
    forall_and.symm.trans (Iff.trans (forall_congr' fun o => ?_) forall_and)) forall_and))
  obtain ⟨h0, h1⟩ := quarter_le_counts (n := n) o g
  have hc : quarterMin (pairCounts n o g) ≤ z := by have := hn (falseTaggedIndex g) o; omega
  rw [forall_lt_split h0 (hn _ _), forall_lt_split h1 (hn _ _), and_and_and_comm]
  simp only [forall_lt_mul_four hc, funext_iff, imp_and, forall_and]
  rfl

abbrev squareSite (D depth4 Λ : Type) (z : ℕ) := (ExtendedLabel D depth4 × ExtendedLabel D depth4) × squareSlot D depth4 Λ z
variable (cl) in
def plainRow (m : ComplementaryIndex D depth4 → ℕ) (b b' : Bool) (k : ComplementaryIndex D depth4) (p : Fin 5) : Control z (squareSite D depth4 Λ z) :=
  (if p = 0 then m (swapResidualIndex b b' k) else 0, (false, true), fun t j =>
    (cond t (swapLabel b' k.1.2.2, k.1.2.2) (swapLabel b k.1.2.1, k.1.2.1), .inl (cl (swapResidualIndex b b' k) t j)))
variable (cl) in
def gadgetRow (μ : TaggedIndex D depth4 → rowProfile) (b : Bool) (g : TaggedIndex D depth4) (p : Fin 5) : Control z (squareSite D depth4 Λ z) :=
  (routedValue b (μ (permuteTaggedIndex b p g)) p, sd b p, fun t j =>
    ((extendedLabelTuple (permuteTaggedIndex b p g) (rowSlot b p t), swapLabel b (extendedLabelTuple (permuteTaggedIndex b p g) (rowSlot b p t))),
      slotOf cl (permuteTaggedIndex b p g) b (μ (permuteTaggedIndex b p g)).1 p t j))
variable (π cl n) in
def rowSchedule (μ : X → TaggedIndex D depth4 → rowProfile) (op : X → Bool) (q : ComplementaryIndex D depth4 ⊕ TaggedIndex D depth4) (p : Fin 5) (o : X) :
    Control z (squareSite D depth4 Λ z) :=
  q.elim (fun k => plainRow cl (n · o) (op o) (op (π k.1.1 o)) k p) fun g => gadgetRow cl (μ o) (op o) g p
variable (π) in
def squarePoint (b : Bool) (x : X × ExtendedLabel D depth4) : X × ExtendedLabel D depth4 × ExtendedLabel D depth4 :=
  (extendedKey π (swapLabel b x.2) x.1, x.2, swapLabel b x.2)
variable (π cl n) in
def scheduleConstraints (μ : X → TaggedIndex D depth4 → rowProfile) (op : X → Bool) (a : X × ExtendedLabel D depth4 → squareSlot D depth4 Λ z → W) : Prop :=
  combined_hypotheses π cl n (fun x l => a x (.inl l)) ∧
    ∀ g o, auxConsistent (!op o) (quarterMin (μ o g).1) ((μ o g).2 !op o) (widthFactor cl g (μ o g).1)
    fun v l => a (rotatedPoint π g v o) (l.map id ((g, v), ·))

variable {μ : X → TaggedIndex D depth4 → rowProfile} {op : X → Bool}
lemma schedule_iff (hμ : ∀ o g, (μ o g).1 = pairCounts n o g) (a : X → squareSite D depth4 Λ z → W) :
    (∀ q o p (j : Fin z), j < (rowSchedule π cl n μ op q p o).1 →
      a (endpointPermutation π q (rowSchedule π cl n μ op q p o).2.1.1 o) ((rowSchedule π cl n μ op q p o).2.2 false j) =
        a (endpointPermutation π q (rowSchedule π cl n μ op q p o).2.1.2 o) ((rowSchedule π cl n μ op q p o).2.2 true j)) ↔
    scheduleConstraints π cl n μ op fun x l => a (squarePoint π (op x.1) x).1 ((squarePoint π (op x.1) x).2, l) := by
  rw [Sum.forall, scheduleConstraints, combined_hypotheses, and_assoc]
  refine and_congr ?_ ?_
  · refine forall_swap.trans (Iff.trans (forall_congr' fun o => ?_) forall_swap)
    refine Iff.trans ?_ (swapResidualIndex_involutive (op o) fun d => op (π d o)).surjective.forall.symm
    simp [Fin.forall_fin_succ, swapResidualIndex, endpointPermutation, rowSchedule, plainRow, squarePoint]
  · refine Iff.trans ?_ ((forall_congr' fun g => forall_and).trans forall_and)
    refine forall_swap.trans (Iff.trans (forall_congr' fun o => ?_) forall_swap)
    rw [forall_swap, forall_congr' fun p => (reorient_involutive (op o) p).surjective.forall, forall_swap]
    refine forall_congr' fun g => ?_
    simp only [rowSchedule, gadgetRow, Sum.elim_inr, reorient_involutive _ _ g, auxConsistent]
    cases hb : op o <;>
      simp [hb, hμ, Fin.forall_fin_succ, permuteTaggedIndex, sd, rowSlot, extendedLabelTuple, fourPermutations, endpointPermutation, extendedKey, falseTaggedIndex, taggedIndexImage, slotOf, sideVertex, routedValue, squarePoint,
        rotatedPoint, pairCounts] <;> simp [swapLabel] <;> tauto

lemma sum_squareCoords_split {M : Type} [AddCommMonoid M] (f : squareCoords D depth4 → M) :
    ∑ k, f k = ∑ k : ComplementaryIndex D depth4, f k + (∑ g, f (falseTaggedIndex g) + ∑ g, f (taggedIndexImage g)) := by
  simp [← index_partition_bijective.sum_comp f]

lemma rowCount_le {K : ℕ} (hμ : ∀ o g, (μ o g).1 = pairCounts n o g)
    (hr : ∀ o g row, (μ o g).2 row ≤ 8 * quarterMin (μ o g).1)
    (hn : ∀ k o, n k o ≤ K) (q p o) : (rowSchedule π cl n μ op q p o).1 ≤ 2 * K := by
  rcases q with k | g
  · simp only [rowSchedule, Sum.elim_inl, plainRow]
    split_ifs
    exacts [(hn _ o).trans (by omega), Nat.zero_le _]
  · simp only [rowSchedule, Sum.elim_inr, gadgetRow]
    generalize permuteTaggedIndex (op o) p g = g'
    have h1 := hr o g' (!op o); have h2 := quarterMin_mul_le (μ o g').1
    have := hn (falseTaggedIndex g') o; have := hn (taggedIndexImage g') o
    fin_cases p <;> simp [routedValue, hμ, pairCounts] at h1 h2 ⊢ <;> omega

lemma sum_rowCount_le (hμ : ∀ o g, (μ o g).1 = pairCounts n o g)
    (hr : ∀ o g row, (μ o g).2 row ≤ 8 * quarterMin (μ o g).1) :
    ∑ q, ∑ o, ∑ p, (rowSchedule π cl n μ op q p o).1 ≤ 3 * ∑ k, ∑ o, n k o := by
  rw [sum_comm, sum_comm (f := n), mul_sum]
  refine sum_le_sum fun o _ => ?_
  have := sum_le_sum fun g (_ : g ∈ univ) =>
    show ∑ p, routedValue (op o) (μ o g) p ≤ 3 * (n (falseTaggedIndex g) o + n (taggedIndexImage g) o) by
      have h1 := hr o g (!op o); have h2 := quarterMin_mul_le (μ o g).1
      simp [Fin.sum_univ_five, routedValue, hμ, pairCounts] at h1 h2 ⊢; omega
  rw [sum_comm, ← sum_congr rfl fun p _ =>
    (reorient_involutive (op o) p).bijective.sum_comp _, sum_comm,
    ← mul_sum, sum_add_distrib] at this
  rw [Fintype.sum_sum_type, sum_squareCoords_split,
    ← (swapResidualIndex_involutive (op o) fun d => op (π d o)).bijective.sum_comp fun k : ComplementaryIndex D depth4 => n k o]
  simp [rowSchedule, plainRow, gadgetRow]; omega

abbrev convolveMatrix (q : ComplementaryIndex D depth4 ⊕ TaggedIndex D depth4) : ℕ := q.elim (fun _ => 640) fun _ => 1279

lemma sum_rowPotential_eq (o : X) : ∑ q, (∑ p, ((rowSchedule π cl n μ op q p o).effectiveLength : ℝ)) ^ 2 / convolveMatrix q =
    (∑ k : ComplementaryIndex D depth4, (n k o : ℝ) ^ 2) / 640 + endpointCutWeight (μ o) (op o) / 1279 := by
  rw [Fintype.sum_sum_type, endpointCutWeight, sum_div, sum_div]
  congr 1
  simp [rowSchedule, plainRow, Control.effectiveLength]
  exact (swapResidualIndex_involutive (op o) fun d => op (π d o)).bijective.sum_comp
    fun k : ComplementaryIndex D depth4 => (n k o : ℝ) ^ 2 / 640

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget.SquareStep
