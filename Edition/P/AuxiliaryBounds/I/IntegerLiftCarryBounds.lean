/- Reading edition
Proves a union bound for probabilities, coordinate nondegeneracy, and a carry-free
addition identity, yielding a bound on how often integer lifts of shifted reductions fail
to add.
-/

module

public import P.ZeroEstimates.F.FiniteEventUnionMeasureBound
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.AuxiliaryBounds.M.ModularDigitApproximationBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field.LiftCarry
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ShiftRepacking

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

theorem prob_or_le_add4 (P Q : SampleDomain → Prop) : prob (fun ω => P ω ∨ Q ω) ≤ prob P + prob Q := by
  have h := measure_exists_le_sum (fun (i : Bool) ω => if i then P ω else Q ω)
  have e : (fun ω => ∃ i : Bool, (if i then P ω else Q ω)) = fun ω => P ω ∨ Q ω := by
    funext ω
    apply propext
    constructor
    · rintro ⟨i, hi⟩
      cases i
      · exact Or.inr (by simpa using hi)
      · exact Or.inl (by simpa using hi)
    · rintro (h | h)
      · exact ⟨true, by simpa using h⟩
      · exact ⟨false, by simpa using h⟩
  rw [e] at h
  simpa [Fintype.sum_bool, add_comm] using h

theorem nondegenerate_coord8 {n : ℕ} [NeZero n] {E : SampleDomain → ResidueVector D n} (hE : Uniform2 E) (j : D) :
    Uniform2 (fun ω => E ω j) :=
  Uniform2.comp hE (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : D => ZMod n) j) fun z => ⟨fun _ => z, rfl⟩)

theorem val_add_sub_eq_of_no_wrap (b : Module.Basis D ℤ O) {q hU2 : ℕ} [NeZero q] [NeZero hU2] {z : ZMod q}
    {u : ZMod hU2} {s : ℤ} {B : ℕ} (hs : s.natAbs ≤ B) (h1 : B ≤ u.val) (h2 : u.val + B < hU2)
    (h3 : z.val + hU2 < q) :
    ((z + ((u.val : ℤ) : ZMod q) - (s : ZMod q)).val : ℤ) = (z.val : ℤ) + ((u - (s : ZMod hU2)).val : ℤ) := by
  have hs1 : -(B : ℤ) ≤ s := by omega
  have hsLeB : s ≤ (B : ℤ) := by omega
  have hSubCast : u - (s : ZMod hU2) = (((u.val : ℤ) - s : ℤ) : ZMod hU2) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hAddSubCast : z + ((u.val : ℤ) : ZMod q) - (s : ZMod q) = (((z.val : ℤ) + ((u.val : ℤ) - s) : ℤ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    ring
  have hModulusPos : ((hU2 : ℕ) : ℤ) > 0 := by exact_mod_cast NeZero.pos hU2
  rw [hSubCast, hAddSubCast, ZMod.val_intCast, ZMod.val_intCast]
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]

theorem lift_mismatch_prob_le (b : Module.Basis D ℤ O) {q hU2 : ℕ} [NeZero q] [NeZero hU2]
    {Z X : SampleDomain → ResidueVector D q} {U : SampleDomain → ResidueVector D hU2} {t : SampleDomain → O} (hDataZ : Uniform2 Z) (hU : Uniform2 U)
    (hX : ∀ ω, X ω = Z ω + coordReduce b q (lift2 b (U ω)) - coordReduce b q (t ω)) {B : ℕ}
    (hB : ∀ ω, maxCoordAbs b (t ω) ≤ B) :
    prob (fun ω => lift2 b (X ω) ≠ lift2 b (Z ω) + lift2 b (U ω - coordReduce b hU2 (t ω))) ≤
      (Fintype.card D : ℝ) * (2 * (B : ℝ) / hU2 + (hU2 : ℝ) / q) := by
  classical
  set A : D → SampleDomain → Prop := fun j ω =>
    (U ω j).val < B ∨ (hU2 ≤ (U ω j).val + B ∨ q ≤ (Z ω j).val + hU2) with hA
  have hsub : ∀ ω, lift2 b (X ω) ≠ lift2 b (Z ω) + lift2 b (U ω - coordReduce b hU2 (t ω)) → ∃ j, A j ω := by
    intro ω hMem
    by_contra hc
    push_neg at hc
    apply hMem
    apply b.repr.injective
    ext j
    obtain ⟨g1, g2, hZAddLt⟩ : B ≤ (U ω j).val ∧ (U ω j).val + B < hU2 ∧ (Z ω j).val + hU2 < q := by
      have := hc j
      simp only [hA, not_or, not_lt, not_le] at this
      exact ⟨this.1, this.2.1, this.2.2⟩
    have hs : (b.repr (t ω) j).natAbs ≤ B :=
      le_trans (Finset.le_sup (f := fun j => (b.repr (t ω) j).natAbs) (Finset.mem_univ j)) (hB ω)
    rw [map_add, Finsupp.add_apply, repr_integerLift b, repr_integerLift b, repr_integerLift b, hX ω]
    have key := val_add_sub_eq_of_no_wrap b (z := Z ω j) hs g1 g2 hZAddLt
    simpa [coordReduce, repr_integerLift b, Pi.sub_apply, Pi.add_apply] using key
  have hMeasureBound : ∀ j, prob (A j) ≤ 2 * (B : ℝ) / hU2 + (hU2 : ℝ) / q := by
    intro j
    have a1 := ZeroEstimates.DigitApproximation.prob_val_lt_le (nondegenerate_coord8 hU j) B
    have a2 := ZeroEstimates.DigitApproximation.prob_le_val_add_le (nondegenerate_coord8 hU j) B
    have a3 := ZeroEstimates.DigitApproximation.prob_le_val_add_le (nondegenerate_coord8 hDataZ j) hU2
    have hUnionBound := prob_or_le_add4 (fun ω => (U ω j).val < B) (fun ω => hU2 ≤ (U ω j).val + B ∨ q ≤ (Z ω j).val + hU2)
    have hUpperUnionBound := prob_or_le_add4 (fun ω => hU2 ≤ (U ω j).val + B) (fun ω => q ≤ (Z ω j).val + hU2)
    have e : (2 * (B : ℝ) / hU2) = (B : ℝ) / hU2 + (B : ℝ) / hU2 := by ring
    rw [e]
    exact hUnionBound.trans (by linarith)
  calc prob (fun ω => lift2 b (X ω) ≠ lift2 b (Z ω) + lift2 b (U ω - coordReduce b hU2 (t ω)))
      ≤ prob (fun ω => ∃ j, A j ω) := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono hsub
    _ ≤ ∑ j, prob (A j) := measure_exists_le_sum A
    _ ≤ ∑ _j : D, (2 * (B : ℝ) / hU2 + (hU2 : ℝ) / q) := Finset.sum_le_sum fun j _ => hMeasureBound j
    _ = (Fintype.card D : ℝ) * (2 * (B : ℝ) / hU2 + (hU2 : ℝ) / q) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end ZeroEstimates.Field.LiftCarry
