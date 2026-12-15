/- Reading edition
Shows filtration data passes to subsets and nonempty sets avoid constant relations, then
iterates a refinement step over subsets of coordinates to bound point counts by κᵐ·B and
derive a counting input.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations

open MvPolynomial PfaffianCounting

namespace D

theorem gaussianFiltrationData_subset {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ} {K : SchemeClass c} {S : ℕ} {L : List (hasGraphSizeBound ι)}
    {g : hasGraphSizeBound ι} {Λ : Finset ι} {T : ℝ} {P P' : Finset (ι → ℝ)} (h : GaussianFiltrationData K S L g Λ T P) (h' : P' ⊆ P) :
    GaussianFiltrationData K S L g Λ T P' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun p hp => ⟨(h.2.2.2.2 p (h' hp)).1, (h.2.2.2.2 p (h' hp)).2.1,
    fun p' hp' => (h.2.2.2.2 p (h' hp)).2.2 p' (h' hp')⟩⟩

theorem not_vanishing_empty_of_nonempty {ι : Type} {d : ℕ} {P : Finset (ι → ℝ)} (hP : P.Nonempty) : ¬ vanishingRelations d ∅ P := by
  rintro ⟨G, h0, -, h1, h2⟩
  obtain ⟨p, hp⟩ := hP
  have h3 : G = C (G.coeff 0) :=
    vars_eq_empty_iff_eq_C.1 (Finset.eq_empty_of_forall_notMem fun i hi => Finset.notMem_empty _ (h1 i hi))
  have h4 := h2 p hp
  rw [h3, eval_C] at h4
  exact h0 (by rw [h3, h4, C_0])

open Classical in
theorem card_le_pow_mul_of_step {ι : Type} [DecidableEq ι] (Λ : Finset ι) (d : ℕ) (κ B : ℝ) (hκ : 1 ≤ κ) (hB : 0 ≤ B)
    (Q : Finset (ι → ℝ) → Prop) (hQ : ∀ P P', Q P → P' ⊆ P → Q P')
    (step : ∀ P J, Q P → J ⊆ Λ → (∀ j ∈ Λ, j ∉ J → vanishingRelations d (insert j J) P) → P.Nonempty →
      ∃ P', IsLargeSubset κ P P' ∧ (vanishingRelations d J P' ∨ (P'.card : ℝ) ≤ B)) (m : ℕ) :
    ∀ P, Q P → (Λ.powerset.filter fun J => ¬ vanishingRelations d J P).card ≤ m → (P.card : ℝ) ≤ κ ^ m * B := by
  induction m with
  | zero =>
    intro P _ hm
    rcases P.eq_empty_or_nonempty with rfl | hP
    · simpa using hB
    · have h0 : 0 < (Λ.powerset.filter fun J => ¬ vanishingRelations d J P).card :=
        Finset.card_pos.2 ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset Λ, not_vanishing_empty_of_nonempty (d := d) hP⟩⟩
      omega
  | succ m ih =>
    intro P hP hm
    have hKappaNonneg : 0 ≤ κ := by linarith
    rcases P.eq_empty_or_nonempty with rfl | hNonzero
    · simpa using mul_nonneg (pow_nonneg hKappaNonneg _) hB
    obtain ⟨J, hJMem, hmax⟩ := Finset.exists_max_image (Λ.powerset.filter fun J => ¬ vanishingRelations d J P)
      Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset Λ, not_vanishing_empty_of_nonempty hNonzero⟩⟩
    have hSubset13 := Finset.mem_powerset.1 (Finset.mem_filter.1 hJMem).1
    obtain ⟨P', ⟨h1, h2⟩, h3⟩ := step P J hP hSubset13 (fun j hj hj' => by
      by_contra hno
      have h4 := hmax _ (Finset.mem_filter.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset hj hSubset13), hno⟩)
      rw [Finset.card_insert_of_notMem hj'] at h4
      omega) hNonzero
    refine h2.trans ?_
    rw [pow_succ', mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hKappaNonneg
    rcases h3 with h3 | h3
    · refine ih P' (hQ P P' hP h1) (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ⟨?_, ?_⟩) hm))
      · intro J' hJ'
        refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hJ').1, ?_⟩
        rintro ⟨G, a, b, c, e⟩
        exact (Finset.mem_filter.1 hJ').2 ⟨G, a, b, c, fun p hp => e p (h1 hp)⟩
      · exact fun h => (Finset.mem_filter.1 (h hJMem)).2 h3
    · exact h3.trans (le_mul_of_one_le_left hB (one_le_pow₀ hκ))

end D

theorem left_independent_input_proof2 (al : PfaffianCounting.ThetaAlgebraicityFromTorsion) (constantLift : PfaffianCountingBound) (low : DuplicationModelHeightLowerBound) : existsCountingInput := by
  classical
  intro c K ι _ _ S L g Λ T P hD
  obtain ⟨outWitness, hι, -⟩ := K.out hD.1
  have hT := hD.2.2.1
  have hSlotPos := (al.2.2 0 0 S S).2.2 outWitness
  have p0 : 0 < 2 ^ S := by positivity
  have e1 : S ≤ 8 * S ^ 3 * 2 ^ S :=
    le_trans (le_trans (Nat.le_self_pow (by norm_num) S) (Nat.le_mul_of_pos_left _ (by norm_num)))
      (Nat.le_mul_of_pos_right _ p0)
  have e2 : 8 * S ^ 3 * 2 ^ S ≤ 2 ^ (2 * S) := by
    rw [two_mul S, pow_add]
    refine Nat.mul_le_mul_right _ (le_trans ?_ hSlotPos)
    rw [pow_succ' S 3]
    exact Nat.mul_le_mul_right _ (by omega)
  have hPowLeSlot : 2 ^ S ≤ slotDegree (Λ.card + c + 8) S := (al.2.2 1 _ S S).2.1 (by omega) le_rfl
  have y2 : slotDegree (c + 1) S ≤ slotDegree (Λ.card + c + 8) S := (al.2.2 _ _ S S).2.1 (by omega) le_rfl
  have hDoublePowLe : 2 ^ 2 ^ slotDegree (Λ.card + c + 8) S ≤ slotDegree (Λ.card + c + 11) S :=
    (al.2.2 (Λ.card + c + 8 + 1 + 1) _ S S).2.1 (by omega) le_rfl
  have hSixteenLe : 16 ≤ slotDegree (Λ.card + c + 8) S := (al.2.2 0 _ 16 S).2.1 (by omega) outWitness
  have hSlotBound := (al.2.2 0 0 _ S).2.2 hSixteenLe
  have h := D.card_le_pow_mul_of_step Λ ((2 * (8 * S ^ 3 * 2 ^ S)) ^ S)
    (slotDegree (Λ.card + c + 8) S * T ^ (8 * (S : ℝ) ^ 2 / (8 * S ^ 3 * 2 ^ S : ℕ))) (slotDegree (c + 1) S)
    (one_le_mul_of_one_le_of_one_le (by exact_mod_cast le_trans p0 hPowLeSlot)
      (Real.one_le_rpow hT (by positivity))) (by positivity) (GaussianFiltrationData K S L g Λ T)
    (fun _ _ a b => D.gaussianFiltrationData_subset a b) (fun P J a b e f => by
      obtain ⟨P', h1, h2⟩ := low c K ι S _ L g Λ J T P a e1 e2 b e f
      refine ⟨P', h1, h2.imp_right ?_⟩
      rintro ⟨p', h3, h4⟩
      exact_mod_cast constantLift c K ι S L g Λ T P' (D.gaussianFiltrationData_subset a h1.1) p' h3 h4) (2 ^ S) P hD
    ((Finset.card_filter_le _ _).trans (by
      rw [Finset.card_powerset]
      exact Nat.pow_le_pow_right (by norm_num) ((Finset.card_le_univ Λ).trans hι)))
  refine h.trans ?_
  have S0 : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
  have hRootPow : (T ^ (8 * (S : ℝ) ^ 2 / (8 * S ^ 3 * 2 ^ S : ℕ))) ^ 2 ^ S = T ^ (1 / (S : ℝ)) := by
    rw [← Real.rpow_mul_natCast (by linarith)]
    congr 1
    push_cast
    field_simp
  rw [mul_pow, hRootPow, mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
  generalize slotDegree (Λ.card + c + 8) S = Y at hPowLeSlot y2 hDoublePowLe hSixteenLe hSlotBound
  have h5 : Y ^ 2 ^ S * slotDegree (c + 1) S ≤ 2 ^ 2 ^ Y :=
    calc Y ^ 2 ^ S * slotDegree (c + 1) S ≤ Y ^ Y * Y :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hPowLeSlot) y2
      _ = Y ^ (Y + 1) := (pow_succ _ _).symm
      _ ≤ (2 ^ Y) ^ (Y + 1) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (Y * (Y + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ 2 ^ Y := Nat.pow_le_pow_right (by norm_num) (le_trans (by
          have hSuccLeCube : Y + 1 ≤ Y ^ 3 := by
            have : 16 * 16 ≤ Y * Y := Nat.mul_le_mul hSixteenLe hSixteenLe
            nlinarith
          rw [pow_succ' Y 3]
          exact Nat.mul_le_mul_left _ hSuccLeCube) hSlotBound)
  exact_mod_cast h5.trans hDoublePowLe

end EffectiveModularRelations
