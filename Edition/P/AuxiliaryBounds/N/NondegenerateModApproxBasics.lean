/- Reading edition
Shows nondegenerate modular approximations are monotone in tolerance, imply nondegeneracy,
nearly agree when approximating the same integers, and exist by reducing residues from a
larger modulus.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality

variable {m : ℕ} [NeZero m]

theorem IsApproximateReduction.mono {τ τ' : ℝ} {E : SampleDomain → ZMod m} {V : SampleDomain → ℤ} (h : IsApproximateReduction τ E V) (hτ : τ ≤ τ') : IsApproximateReduction τ' E V :=
  ⟨h.1, h.2.trans hτ⟩

theorem IsApproximateReduction.exists_uniform_multiplier_of_lifts {τ : ℝ} {E : SampleDomain → ZMod m} {V : SampleDomain → ℤ} (h : IsApproximateReduction τ E V) : Uniform2 E :=
  h.1

theorem IsApproximateReduction.disagreement_le_add2 {τ τ' : ℝ} {E E' : SampleDomain → ZMod m} {V : SampleDomain → ℤ} (h : IsApproximateReduction τ E V) (h' : IsApproximateReduction τ' E' V) :
    prob (fun ω => E ω ≠ E' ω) ≤ τ + τ' := by
  have hsub : {ω | E ω ≠ E' ω} ⊆ {ω | E ω ≠ project2 m V ω} ∪ {ω | E' ω ≠ project2 m V ω} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hω (hc.1.trans hc.2.symm)
  calc prob (fun ω => E ω ≠ E' ω) = pairConsistencyIndicator.real {ω | E ω ≠ E' ω} := rfl
    _ ≤ pairConsistencyIndicator.real ({ω | E ω ≠ project2 m V ω} ∪ {ω | E' ω ≠ project2 m V ω}) := measureReal_mono hsub
    _ ≤ pairConsistencyIndicator.real {ω | E ω ≠ project2 m V ω} + pairConsistencyIndicator.real {ω | E' ω ≠ project2 m V ω} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h.2 h'.2

theorem exists_nondegenerate_mod_approx2 {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} (hX : Uniform2 X) :
    ∃ E : SampleDomain → ZMod m, IsApproximateReduction ((m : ℝ) / q) E (lift2 X) := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Z, hZNondeg, hIndepZX⟩ := exists_nondegenerate_indep (ZMod m) hX.1
  have hXZ : Indep X Z := hIndepZX.symm
  set k := q / m with hk
  have hKMLeQ : k * m ≤ q := Nat.div_mul_le_self q m
  have hrm : q - k * m < m := by
    have h1 : m * k + q % m = q := Nat.div_add_mod q m
    have h2 : q % m < m := Nat.mod_lt _ hm
    rw [mul_comm] at h1
    generalize k * m = t at *
    omega
  let B : ZMod q → Prop := fun x => k * m ≤ x.val
  let E : SampleDomain → ZMod m := fun ω => if B (X ω) then Z ω else ((X ω).val : ZMod m)
  have hCardB : (Finset.univ.filter B).card = q - k * m := by
    rw [← Nat.card_Ico (k * m) q]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hx
      exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hn.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, ZMod.val_cast_of_lt hn.2]
      exact hn.1
  have hCardResidueOffB : ∀ c : ZMod m, (Finset.univ.filter fun x : ZMod q => ¬ B x ∧ ((x.val : ZMod m) = c)).card = k := by
    intro c
    have hc : ((Finset.range (k * m)).filter fun n => n ≡ c.val [MOD m]).card = k := by
      have h0 := Nat.count_modEq_card (k * m) hm c.val
      rw [Nat.count_eq_card_filter_range] at h0
      rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
      simp
    refine Eq.trans ?_ hc
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      have hnq : n < q := lt_of_lt_of_le hn.1 hKMLeQ
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hnq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le, ZMod.val_cast_of_lt hnq]
      exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩
  have hProbB : prob (fun ω => B (X ω)) = ((q - k * m : ℕ) : ℝ) / q := by
    rw [prob_uniform_pred hX B, FiniteEntropy.prob, ZMod.card]
    congr 2
    convert hCardB
  have hProbResidueOffB : ∀ c : ZMod m, prob (fun ω => ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c) = (k : ℝ) / q := by
    intro c
    rw [prob_uniform_pred hX (fun x => ¬ B x ∧ ((x.val : ZMod m) = c)), FiniteEntropy.prob, ZMod.card]
    congr 2
    convert hCardResidueOffB c
  have hloc : Loc E := (hX.1.pair2 hZNondeg.1).of_determined fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [E, h.1, h.2]
  refine ⟨E, ⟨hloc, fun c => ?_⟩, ?_⟩
  · have hsplit : {ω | E ω = c} = {ω | B (X ω) ∧ Z ω = c} ∪ {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
      ext ω
      simp only [E, Set.mem_setOf_eq, Set.mem_union]
      by_cases hb : B (X ω) <;> simp [hb]
    have hdisj : Disjoint {ω | B (X ω) ∧ Z ω = c} {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact h2.1 h1.1
    have hmeas : MeasurableSet {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} :=
      measurableSet_of_loc (hX.1.of_determined (determined_comp X fun x => ¬ B x ∧ ((x.val : ZMod m) = c)))
    have hind := prob_and_eq_mul_of_indep hXZ B (fun z => z = c)
    have hZc := hZNondeg.2 c
    calc prob (fun ω => E ω = c) = pairConsistencyIndicator.real {ω | E ω = c} := rfl
      _ = pairConsistencyIndicator.real {ω | B (X ω) ∧ Z ω = c} + pairConsistencyIndicator.real {ω | ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c} := by
        rw [hsplit, measureReal_union hdisj hmeas]
      _ = prob (fun ω => B (X ω)) * prob (fun ω => Z ω = c) +
          prob (fun ω => ¬ B (X ω) ∧ ((X ω).val : ZMod m) = c) := by
        rw [← hind]; rfl
      _ = 1 / Fintype.card (ZMod m) := by
        rw [hProbB, hZc, hProbResidueOffB c, ZMod.card, Nat.cast_sub hKMLeQ, Nat.cast_mul]
        have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        ring
  · have hsub : {ω | E ω ≠ project2 m (lift2 X) ω} ⊆ {ω | B (X ω)} := by
      intro ω hω
      by_contra hb
      apply hω
      have hb' : ¬ B (X ω) := hb
      simp only [E, if_neg hb', project2, lift2, Int.cast_natCast]
    calc prob (fun ω => E ω ≠ project2 m (lift2 X) ω) = pairConsistencyIndicator.real {ω | E ω ≠ project2 m (lift2 X) ω} := rfl
      _ ≤ pairConsistencyIndicator.real {ω | B (X ω)} := measureReal_mono hsub
      _ = ((q - k * m : ℕ) : ℝ) / q := hProbB
      _ ≤ (m : ℝ) / q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
        exact_mod_cast hrm.le

end ZeroEstimates
