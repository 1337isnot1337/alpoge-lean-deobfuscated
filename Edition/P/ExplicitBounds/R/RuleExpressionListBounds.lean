/- Reading edition
Proves ruleSizeBounds for valid rules. Given lifted count, validity and rule bounds,
verifies certificateList T s members, atom bounds and atom sum at most 35m^3.
-/

import P.ExplicitBounds.L.LatticeRealizationCertificates

noncomputable section

namespace ArithBounds.LatticeRealization
open AuxiliaryTheory ArithmeticCore
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem withinBounds_mono {ι V : Type} {k k' : ℕ} (h : k ≤ k') :
    ∀ a : ArithmeticCore.Constraint ι V, a.withinBounds k → a.withinBounds k'
  | .t _ _ _, ⟨hT, h0, hθ⟩ => ⟨hT, h0, hθ.trans (by exact_mod_cast h)⟩
  | .c _ _, ⟨hω, hOmega, h0, hγ⟩ => ⟨hω, hOmega, h0, hγ.trans (by exact_mod_cast h)⟩

private theorem atomCount_inf {α : Type} (x y : LatticeExpression α) : atomCount (x ⊓ y) = atomCount x + atomCount y := rfl

private theorem atomCount_joinExpressions {α : Type} (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    atomCount (LatticeExpression.joinExpressions x₀ l) = (l.map atomCount).sum + atomCount x₀ := by
  induction l with
  | nil => simp [LatticeExpression.joinExpressions]
  | cons y l ih =>
    change atomCount y + atomCount (LatticeExpression.joinExpressions x₀ l) = _
    rw [ih, List.map_cons, List.sum_cons, Nat.add_assoc]

private theorem sum_map_flatMap {α β : Type} (g : α → List β) (c : β → ℕ) (l : List α) :
    ((l.flatMap g).map c).sum = (l.map fun a => ((g a).map c).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem rule_bounds_of_valid : ruleSizeBounds := by
  intro T hT k' hk r hr
  have hKCastLe : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hsize : atomCount (r.K T.o) ≤ T.k :=
    (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans hT.size
  have hEveryAtom : (r.K T.o).everyAtom (Constraint.withinBounds T.k) := hK.mono fun _ ha => ha.1
  rw [SelectionRule.K, LatticeExpression.everyAtom_supList] at hEveryAtom
  obtain ⟨⟨-, -, hAtomSpec, hγ⟩, hListSpec⟩ := hEveryAtom
  have hSizeBound := hsize
  rw [SelectionRule.K, atomCount_joinExpressions] at hSizeBound
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  refine ⟨hS.mono (withinBounds_mono hk), hK.mono fun a ha => withinBounds_mono hk a ha.1, hsize, hAtomSpec,
    hγ, ?_, fun f hf => ?_⟩
  · have hlen := List.length_le_sum_of_one_le
      ((r.pl.map
          fun f => f.P ⊓ LatticeExpression.atom (Constraint.t T.o {f.ϖ} (f.g + r.θ))).map atomCount)
      (by simp [CoordinateModels.AuxiliaryEstimate.one_le_atomCount])
    simp only [List.length_map] at hlen
    omega
  · have hmem := List.mem_map_of_mem (f := fun f : ArithmeticCore.RulePiece T.ι T.V =>
      f.P ⊓ LatticeExpression.atom (Constraint.t T.o {f.ϖ} (f.g + r.θ))) hf
    obtain ⟨hP, -, -, hMemberBound⟩ := hListSpec _ hmem
    have hAtomCountLeSum := List.le_sum_of_mem (List.mem_map_of_mem (f := atomCount) hmem)
    rw [atomCount_inf] at hAtomCountLeSum
    exact ⟨(hg f hf).2, by linarith, hP.mono (withinBounds_mono hk), by omega,
      ⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans hKCastLe⟩⟩

theorem assemble_rule_expression_bounds : certificateListBounds_of_components := by
  intro hW hFalseLiftValid hTrueLiftValid hR hQ T s m h
  have hCertAtomsBounded : ∀ x ∈ certificateList T s, x.everyAtom (StageAtom.IsBounded2 T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    have hS : (scaleTagged T s true r.S).everyAtom (StageAtom.IsBounded2 T m) :=
      (hTrueLiftValid T s m h r.z r.T r.θ (h.valid2.rule r hr).1).mono
          fun _ ha => ha.1
    simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | ⟨f, hf, rfl | rfl⟩
    · exact hS
    · exact ⟨hS, (hFalseLiftValid T s m h _ (h.valid2.rule r hr).2.1).mono fun _ ha => ha.1⟩
    · exact ⟨hS, (hFalseLiftValid T s m h _ ((hR T h.valid2 r hr).2 f hf).1).mono fun _ ha => ha.1⟩
    · have ht := ((hQ T h.valid2 T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
      exact ⟨hS, (hTrueLiftValid T s m h r.z {f.ϖ} r.θ ht).mono fun _ ha => ha.1⟩
  set c := 7 * m ^ 2
  have hAtomCountMulLe : ∀ b x, atomCount (scaleTagged T s b x) ≤ c * atomCount x := hW T s m h
  have hAtomCount : ∀ b a, atomCount (scaleTagged T s b (.atom a)) ≤ c := fun b a => by
    simpa [atomCount] using hAtomCountMulLe b (.atom a)
  have hAtomCountSumLe : ((certificateList T s).map atomCount).sum ≤ 35 * m ^ 3 := calc
    ((certificateList T s).map atomCount).sum ≤ (T.rules.map fun r => c * 3 * atomCount (r.K T.o)).sum := by
      rw [certificateList, sum_map_flatMap]
      refine List.sum_le_sum fun r hr => ?_
      have hS : atomCount (scaleTagged T s true r.S) ≤ c := hAtomCount true _
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, atomCount_inf, sum_map_flatMap]
      calc _ ≤ c + (c + c * atomCount (r.K T.o) + (r.pl.map
          fun f => 2 * c * (atomCount f.P + 1)).sum) := by
            refine add_le_add hS (add_le_add (add_le_add hS (hAtomCountMulLe _ _)) (List.sum_le_sum ?_))
            intro f _
            rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
              List.sum_nil, atomCount_inf, atomCount_inf]
            have := hAtomCountMulLe false f.P
            have := hAtomCount true (.t r.z {f.ϖ} r.θ)
            have := Nat.mul_le_mul_left c (CoordinateModels.AuxiliaryEstimate.one_le_atomCount f.P)
            linarith
        _ = c * 3 * atomCount (r.K T.o) := by
            rw [List.sum_map_mul_left, (hR T h.valid2 r hr).1]
            ring
    _ = c * 3 * (T.rules.map fun r => atomCount (r.K T.o)).sum := List.sum_map_mul_left ..
    _ ≤ c * 3 * m := Nat.mul_le_mul_left _ (h.valid2.size.trans h.k_le_m)
    _ = 21 * m ^ 3 := by simp only [c]; ring
    _ ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  refine ⟨fun x hx => ⟨hCertAtomsBounded x hx, (List.le_sum_of_mem (List.mem_map_of_mem hx)).trans hAtomCountSumLe⟩,
    hAtomCountSumLe, fun r hr => ?_⟩
  have hmem : ∀ x, x ∈ _ → x ∈ certificateList T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨hmem _ List.mem_cons_self, hmem _ (List.mem_cons_of_mem _ List.mem_cons_self),
    fun f hf => ⟨hmem _ ?_, hmem _ ?_⟩⟩ <;>
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩))

end ArithBounds.LatticeRealization
