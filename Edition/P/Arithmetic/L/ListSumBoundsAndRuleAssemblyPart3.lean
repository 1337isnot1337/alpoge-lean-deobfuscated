/- Reading edition
Proves elementary bounds on natural-number list sums, including monotonicity under
termwise comparison and flatMap estimates, then assembles five hypotheses into a
rule-system bound.
-/

import P.Arithmetic.L.LiftedRuleRealizationCriteriaPart2

namespace ArithmeticCore.E.LiftedConstraints.isWindowWeight
open AuxiliaryTheory
open AuxiliaryTheory.CoordinateModels (LatticeExpression InfiniteDepthScaling)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

theorem le_list_sum_of_mem2 : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (le_list_sum_of_mem2 l x hx).trans (Nat.le_add_left _ _)

theorem sum_map_le_sum_map_of_mem {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sum_map_le_sum_map_of_mem c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem sum_map_flat_map_le_sum_map {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (sum_map_flat_map_le_sum_map g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

theorem rule_system_bound_assembly : deriveRuleExpressionListBounds := by
  intro hW hS hM hR hQ T s m h
  have hk : T.k ≤ m := h.k
  have hRuleSAtoms : ∀ r ∈ T.rules, (up T s true r.S).everyAtom (FieldInequalityAt.withinBounds T m) := fun r hr =>
    (hM T s m h r.z r.T r.θ (h.wf.rule r hr).1).mono fun _ ha => ha.1
  have hRuleKAtoms : ∀ r ∈ T.rules, (up T s false (r.K T.o)).everyAtom (FieldInequalityAt.withinBounds T m) := fun r hr =>
    (hS T s m h _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have hPremiseAtoms : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).everyAtom (FieldInequalityAt.withinBounds T m) := fun r hr f hf =>
    (hS T s m h _ ((hR T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have hTagAtoms : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (up T s true (.atom (.t r.z {f.ϖ} r.θ))).everyAtom (FieldInequalityAt.withinBounds T m) := fun r hr f hf =>
    (hM T s m h r.z {f.ϖ} r.θ ((hQ T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have hAllAtoms : ∀ x ∈ cmFieldPropertiesProof T s, x.everyAtom (FieldInequalityAt.withinBounds T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hRuleSAtoms r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hRuleSAtoms r hr, hRuleKAtoms r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hRuleSAtoms r hr, hPremiseAtoms r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hRuleSAtoms r hr, hTagAtoms r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have hCountScale : ∀ (b : Bool) x, atomCount (up T s b x) ≤ c * atomCount x := fun b x => hW T s m h b x
  have hRuleCount : ∀ r ∈ T.rules,
      ((up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          atomCount).sum ≤ c * (3 * atomCount (r.K T.o)) := by
    intro r hr
    have hS1 : atomCount (up T s true r.S) ≤ c := by simpa [Rule2.S, atomCount] using hCountScale true r.S
    have hK := hCountScale false (r.K T.o)
    have hPremiseCount : ((r.pl.flatMap fun f =>
        [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          atomCount).sum ≤ (r.pl.map fun f => c * (atomCount f.P + 1 + 1 + 1)).sum := by
      refine sum_map_flat_map_le_sum_map _ _ _ r.pl fun f _ => ?_
      have h1 := hCountScale false f.P
      have h2 : atomCount (up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [atomCount] using hCountScale true (.atom (.t r.z {f.ϖ} r.θ))
      show atomCount (up T s true r.S) + atomCount (up T s false f.P) +
        (atomCount (up T s true r.S) + atomCount (up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have hRuleWf := (hR T h.wf r hr).1
    have htwo : (r.pl.map fun f => atomCount f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (atomCount f.P + 1)).sum :=
      sum_map_le_sum_map_of_mem _ _ r.pl fun f _ => by
        have := AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.one_le_atomCount f.P
        omega
    rw [List.sum_map_mul_left] at hPremiseCount htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * atomCount (r.K T.o) = c + c * (r.pl.map fun f => atomCount f.P + 1).sum := by rw [hRuleWf]; ring
    have e0 : atomCount (up T s true r.S ⊓ up T s false (r.K T.o)) =
        atomCount (up T s true r.S) + atomCount (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have hTotalCountLe : ((cmFieldPropertiesProof T s).map atomCount).sum ≤ 35 * m ^ 3 := by
    have h1 := sum_map_flat_map_le_sum_map _ atomCount (fun r => c * (3 * atomCount (r.K T.o))) T.rules hRuleCount
    have h2 : (T.rules.map fun r => c * (3 * atomCount (r.K T.o))).sum = c * 3 * (T.rules.map fun r => atomCount (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((cmFieldPropertiesProof T s).map atomCount).sum ≤ c * 3 * (T.rules.map fun r => atomCount (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨hAllAtoms x hx, (le_list_sum_of_mem2 _ _ (List.mem_map_of_mem hx)).trans hTotalCountLe⟩, hTotalCountLe, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ cmFieldPropertiesProof T s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

end ArithmeticCore.E.LiftedConstraints.isWindowWeight
