/- Reading edition
Combines coordinate nondegeneracy and a finite union bound to control the probability that
integer lifting fails to commute with an independent bounded shift.
-/

module
public import P.ZeroEstimates.C.CoordinateReductionMod
public import P.PrimeCoordinates.M.ModularDigitCouplingsAndShears

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection3
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace LatticeBasis

theorem measure_exists_mem_finset_le_sum {ι : Type} (s : Finset ι) (A : ι → SampleDomain → Prop) :
    prob (fun ω => ∃ j ∈ s, A j ω) ≤ ∑ j ∈ s, prob (A j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty]
    exact (FiniteProbability.prob_eq_zero_of_impossible fun ω ⟨j, hj, _⟩ => by simp at hj).le
  · intro a s ha ih
    rw [Finset.sum_insert ha]
    refine (FiniteProbability.event_measure_le_add_of_imp_or (A := fun ω => ∃ j ∈ insert a s, A j ω) (B := A a)
      (C := fun ω => ∃ j ∈ s, A j ω) ?_).trans (add_le_add le_rfl ih)
    intro ω h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

theorem nondegenerate_coordinate2 {q : ℕ} [NeZero q] {X : SampleDomain → ResidueVector D q} (hX : Uniform2 X) (j : D) :
    Uniform2 (fun ω => X ω j) :=
  ((nondegenerate_family_iff (E := fun (j : D) (ω : SampleDomain) => X ω j)).1 hX).1 j

theorem integerLift_shift_eq_of_no_wrap (b : Module.Basis D ℤ O) {q : ℕ} (x : ResidueVector D q) (t : O)
    (h : ∀ j, (((x j + ((b.repr t j : ℤ) : ZMod q)).val : ℕ) : ℤ) = (x j).val + b.repr t j) :
    lift2 b (shiftByElement b x t) = lift2 b x + t := by
  have ht : t = ∑ j, b.repr t j • b j := (b.sum_repr t).symm
  conv_rhs => rw [ht]
  simp only [lift2, shiftByElement, coordReduce, Pi.add_apply, h, add_smul, Finset.sum_add_distrib]

end LatticeBasis

open LatticeBasis in
theorem prob_integerLift_shift_ne_le (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] {X : SampleDomain → ResidueVector D q} (hX : Uniform2 X)
    {t : SampleDomain → O} (hi : Indep X t) {B : ℝ} (hB : ∀ ω j, |((b.repr (t ω) j : ℤ) : ℝ)| ≤ B) :
    prob (fun ω => lift2 b (shiftByElement b (X ω) (t ω)) ≠ lift2 b (X ω) + t ω) ≤ Fintype.card D * B / q := by
  have hCoordNeBound : ∀ j, prob (fun ω => (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠
      (X ω j).val + b.repr (t ω) j) ≤ B / q := fun j =>
    FiniteProbability.shift_wraparound_prob_le (X := fun ω => X ω j) (V := fun ω => b.repr (t ω) j) (nondegenerate_coordinate2 hX j)
      (hi.mono (fun ω ω' h => congrFun h j) (fun ω ω' h => by rw [h]))
      (fun ω => hB ω j)
  calc prob _ ≤ prob (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) := by
        refine FiniteProbability.prob_mono fun ω hω => ?_
        by_contra hc
        push_neg at hc
        exact hω (integerLift_shift_eq_of_no_wrap b (X ω) (t ω) fun j => hc j (Finset.mem_univ j))
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), prob (fun ω =>
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) :=
      measure_exists_mem_finset_le_sum _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), (B / q) := Finset.sum_le_sum fun j _ => hCoordNeBound j
    _ = Fintype.card D * B / q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end ZeroEstimates.Field.Quantitative2.LowerBound.ModulusSelection3
