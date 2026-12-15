/- Reading edition
Combines column decomposition and separation with uniqueness of column assignments,
propagation of closure and positivity of cycle counts to establish the family edge
property.
-/

import P.GeometricBounds.M.MonodromyStepInterface

noncomputable section

open Filter Topology

namespace ArithmeticCore.MilnorWood2.RootMonodromy
open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy

variable {k d : ℕ}

private lemma column_assignment_unique {R : RootTrackingData d} {u : Good k d} {L : ℕ} {a : ℕ → ℝ} {col col' : Fin d → ℕ}
    (ha : StrictMono a) (h : IsMonotoneRootStripAssignment R u L a col) (h' : IsMonotoneRootStripAssignment R u L a col') : col = col' := by
  have key : ∀ {c c' : Fin d → ℕ}, IsMonotoneRootStripAssignment R u L a c → IsMonotoneRootStripAssignment R u L a c' → ∀ i, ¬c i < c' i := by
    intro c c' hc hc' i hlt
    have h1 := (hc.2 i).2.2
    have h2 := (hc'.2 i).2.1
    have h3 := ha.monotone (Nat.succ_le_of_lt hlt)
    linarith
  funext i
  exact le_antisymm (not_lt.1 (key h' h i)) (not_lt.1 (key h h' i))

private lemma closed_empty {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V} (hw : wordActionLaws)
    (v : V) : IsPeriodic2 ε ∅ v := by
  refine ⟨1, one_pos, ?_⟩
  rw [show subsetWord (∅ : Finset (Fin (d + 2))) = 1 by simp [subsetWord, wordProduct2], one_pow]
  exact (hw d V ε v).2.2.1

private lemma closed_univ_of_transitive {V : Type} [DecidableEq V] [Fintype V] {ε : Fin (d + 2) → Sym2 V}
    (hw : wordActionLaws) (hε : isTransitiveLoopless ε) {v : V} (hWitness : IsPeriodic2 ε .univ v) (x : V) : IsPeriodic2 ε .univ x := by
  obtain ⟨n, hn, h1⟩ := hWitness
  obtain ⟨m, rfl⟩ := hε.2 v x
  have W := hw d V ε v
  refine ⟨n, hn, ?_⟩
  set c := subsetWord (Finset.univ : Finset (Fin (d + 2)))
  have hActionFix : walkEndpoint ε v (c ^ n) = v := by
    rw [← (W.2.2.2.2 (c ^ n)).2.1, h1, W.2.1]
  have ha := ((W.2.2.2.2 (c ^ m)).1 (c ^ n)).2
  have hb := ((W.2.2.2.2 (c ^ n)).1 (c ^ m)).2
  rw [h1, hActionFix, one_mul] at hb
  rw [(Commute.pow_pow_self c m n).eq, hb] at ha
  exact mul_left_cancel (ha.symm.trans (mul_one _).symm)

private lemma coxeter_cycle_count_pos {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] (ε : Fin d → Sym2 V)
    (S : Finset (Fin d)) : 0 < coxeterCycleCount ε S := by
  have : Finite (Quot fun v w => walkEndpoint ε v (subsetWord S) = w) := Finite.of_surjective _ Quot.mk_surjective
  have : Nonempty (Quot fun v w => walkEndpoint ε v (subsetWord S) = w) := ⟨Quot.mk _ (Classical.arbitrary V)⟩
  exact Nat.card_pos

private lemma not_closed_univ (monodromy_package_assembled : MonodromyConclusions) (Q : GaloisBasis k (d + 2)) (w : Good k (d + 2)) (v : Fin k) :
    ¬IsPeriodic2 (Q.ε w) .univ v := by
  intro hWitness
  have hEdges := (Q.edges w).1
  have hNotB2 := closed_univ_of_transitive monodromy_package_assembled.walkTrace hEdges hWitness
  have hf := (monodromy_package_assembled.boundaryData d (Fin k) (Q.ε w) .univ hEdges.1).2 hNotB2
  have : Nonempty (Fin k) := ⟨⟨0, Q.pos⟩⟩
  have hpos := coxeter_cycle_count_pos (Q.ε w) .univ
  have hk := Q.genus2
  simp only [Finset.card_univ, Fintype.card_fin] at hf
  omega

theorem family_edges_of_separated_columns : FamilyEdgeStep := by
  intro monodromy_package_assembled hCellReduction separated k d Q u L a β v hu hEstimate hcusp
  let B : ℂ → ℕ → Prop := fun s t => ∃ (w : Good k (d + 2)) (col : Fin (d + 2) → ℕ), w.1 = u s ∧
    IsMonotoneRootStripAssignment Q.R w L a col ∧ (∀ j, col j ≠ t → ∀ x, IsPeriodic2 (Q.ε w) {i | col i = col j} x) ∧
    ({i | col i = t} : Finset (Fin (d + 2))).card + coxeterCycleCount (Q.ε w) {i | col i = t} = d + 3 ∧
    ∀ x, ∀ g ∈ sub2 {i | col i = t}, ∃ n : ℕ, walkEndpoint (Q.ε w) x g = walkEndpoint (Q.ε w) x (subsetWord {i | col i = t} ^ n)
  by_contra hBadCard
  rw [Filter.not_eventually] at hBadCard
  have h1 : ∃ᶠ s in 𝓝 (0 : ℂ), ∃ t < L, B s t := by
    refine hBadCard.mono fun s hs => ?_
    push Not at hs
    obtain ⟨w, col, hw, hcol, hoff⟩ := hs
    rcases monodromy_package_assembled.fix d (Fin k) (Q.ε w) col v (Q.edges w).1 hcol.1 (not_closed_univ monodromy_package_assembled Q w v) with
      ⟨n, t, h⟩ | ⟨i, hColProp, hcard, hsub⟩
    · exact absurd h (hoff n t)
    · exact ⟨col i, (hcol.2 i).1, w, col, hw, hcol, hColProp, hcard, hsub⟩
  have h2 : ∃ t < L, ∃ᶠ s in 𝓝 (0 : ℂ), B s t := by
    by_contra hno
    have hNotB2 : ∀ t ∈ {t | t < L}, ∀ᶠ s in 𝓝 (0 : ℂ), ¬B s t :=
      fun t ht => Filter.not_frequently.1 fun hf => hno ⟨t, ht, hf⟩
    obtain ⟨s, ⟨t, ht, hB⟩, hs⟩ := (h1.and_eventually ((Set.finite_lt_nat L).eventually_all.2 hNotB2)).exists
    exact hs t ht hB
  obtain ⟨t, htMem, hZeros⟩ := h2
  obtain ⟨hnorm, O, hO, hOSpec3⟩ := hCellReduction k d Q (u 0) L a β hEstimate
  obtain ⟨s, ⟨w, col, hw, hcol, hColProp, hcard, -⟩, hsMem⟩ := (hZeros.and_eventually (hu hO)).exists
  obtain ⟨col', hColProp2, hSpec⟩ := hOSpec3 w (by rw [hw]; exact hsMem)
  obtain rfl := column_assignment_unique hEstimate.1 hcol hColProp2
  refine hcusp ⟨β t, coxeterCycleCount (Q.ε w) {i | col i = t}, fun β' hβ' => ?_, (hSpec t htMem).2.1, ?_,
    fun b hb => separated k d Q u L a β t b hu hEstimate htMem hb
      (hZeros.mono fun s ⟨w, col, hw, hcol, _, _, hsub⟩ => ⟨w, col, hw, hcol, hsub⟩)⟩
  · by_cases hβ : ∃ t' < L, β' = β t'
    · obtain ⟨t', ht', rfl⟩ := hβ
      have htNe : t' ≠ t := fun h => hβ' (h ▸ rfl)
      refine ((hSpec t' ht').2.2).2 fun x => ?_
      by_cases hj : ∃ j, col j = t'
      · obtain ⟨j, rfl⟩ := hj
        exact hColProp j htNe x
      · push Not at hj
        rw [show ({i | col i = t'} : Finset (Fin (d + 2))) = ∅ from
          Finset.filter_eq_empty_iff.2 fun j _ => hj j]
        exact closed_empty monodromy_package_assembled.walkTrace x
    · push Not at hβ
      exact hnorm β' hβ
  · rw [← (hSpec t htMem).1]
    omega

end ArithmeticCore.MilnorWood2.RootMonodromy
