import RationalAbc.SelectionBounds

/-!
# A finite list of simultaneous rank estimates

For each rule request the source and its meet with the target.
Each factor adds two meets, one with its polynomial condition and
one with the test at its own slot. Repeated expressions still count.
The sum of all leaf counts fits inside 35 m³.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

-- Project 11 · P.M24522 · lines 24–46
private theorem member_le_sum : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.sum
  | [], x, hx => by simp at hx
  | y :: l, x, hx => by
    rw [List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.le_add_right _ _
    · exact (member_le_sum l x hx).trans (Nat.le_add_left _ _)

private theorem map_sum_le {α : Type} (c b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, c a ≤ b a) → (l.map c).sum ≤ (l.map b).sum
  | [], _ => le_rfl
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (map_sum_le c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

private theorem flat_sum_le {α β : Type} (g : α → List β) (c : β → ℕ) (b : α → ℕ) :
    ∀ (l : List α), (∀ a ∈ l, ((g a).map c).sum ≤ b a) → ((l.flatMap g).map c).sum ≤ (l.map b).sum
  | [], _ => by simp
  | a :: l, h => by
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (List.mem_cons_self ..))
      (flat_sum_le g c b l fun a' ha' => h a' (List.mem_cons_of_mem _ ha'))

-- Project 11 · P.M24522 · lines 54–138
def queries (T : RuleSystem) (threshold : T.V → ℝ) (s : LocalParameters) : List (LatticeExpression (RankAtom T)) := T.rules.flatMap fun r =>
  up T s true (sourceTest threshold r) :: (up T s true (sourceTest threshold r) ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true (sourceTest threshold r) ⊓ up T s false f.P, up T s true (sourceTest threshold r) ⊓ up T s true (.atom (.atPoint r.z {f.ϖ} r.θ))]

variable {T : RuleSystem} {threshold : T.V → ℝ} {s : LocalParameters} {m : ℕ}

theorem threshold_ok (h : RuleSize T s m) (hl : ∀ r ∈ T.rules, 0 ≤ threshold r.z ∧ threshold r.z ≤ T.k) {r : Rule T.ι T.V}
    (hr : r ∈ T.rules) : (Constraint.atPoint r.z r.T (threshold r.z) : Constraint T.ι T.V).Bounded T.k :=
  ⟨(show (Constraint.atPoint r.z r.T r.θ : Constraint T.ι T.V).Bounded T.k from (h.wf.rule r hr).1).1, hl r hr⟩

theorem queries_ok (h : RuleSize T s m) (hl : ∀ r ∈ T.rules, 0 ≤ threshold r.z ∧ threshold r.z ≤ T.k) :
    (∀ x ∈ queries T threshold s, x.All (RankAtom.Bounded T m) ∧ leafCount x ≤ 35 * m ^ 3) ∧
    ((queries T threshold s).map leafCount).sum ≤ 35 * m ^ 3 ∧ ∀ r ∈ T.rules, up T s true (sourceTest threshold r) ∈ queries T threshold s ∧
      (up T s true (sourceTest threshold r) ⊓ up T s false (r.K T.o)) ∈ queries T threshold s ∧
      ∀ f ∈ r.pl, (up T s true (sourceTest threshold r) ⊓ up T s false f.P) ∈ queries T threshold s ∧
        (up T s true (sourceTest threshold r) ⊓ up T s true (.atom (.atPoint r.z {f.ϖ} r.θ))) ∈ queries T threshold s := by
  have hk : T.k ≤ m := h.k
  have hsource : ∀ r ∈ T.rules, (up T s true (sourceTest threshold r)).All (RankAtom.Bounded T m) := fun r hr =>
    all_mono (source_ok T s m h r.z r.T _ (threshold_ok h hl hr)) fun _ ha => ha.1
  have htarget : ∀ r ∈ T.rules, (up T s false (r.K T.o)).All (RankAtom.Bounded T m) := fun r hr =>
    all_mono (small_ok T s m h _ (h.wf.rule r hr).2.1) fun _ ha => ha.1
  have hfactor : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).All (RankAtom.Bounded T m) := fun r hr f hf =>
    all_mono (small_ok T s m h _ ((target_structure T h.wf r hr).2 f hf).1) fun _ ha => ha.1
  have hslot : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (up T s true (.atom (.atPoint r.z {f.ϖ} r.θ))).All (RankAtom.Bounded T m) := fun r hr f hf =>
    all_mono (source_ok T s m h r.z {f.ϖ} r.θ ((rule_bounds T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2) fun _ ha => ha.1
  have hbound : ∀ x ∈ queries T threshold s, x.All (RankAtom.Bounded T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hsource r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hsource r hr, htarget r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hsource r hr, hfactor r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hsource r hr, hslot r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have hbudget : ∀ (b : Bool) x, leafCount (up T s b x) ≤ c * leafCount x := fun b x => leaves_up T s m h b x
  have hrule : ∀ r ∈ T.rules,
      ((up T s true (sourceTest threshold r) :: (up T s true (sourceTest threshold r) ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true (sourceTest threshold r) ⊓ up T s false f.P, up T s true (sourceTest threshold r) ⊓ up T s true (.atom (.atPoint r.z {f.ϖ} r.θ))]).map
          leafCount).sum ≤ c * (3 * leafCount (r.K T.o)) := by
    intro r hr
    have hS1 : leafCount (up T s true (sourceTest threshold r)) ≤ c := by simpa [sourceTest, leafCount] using hbudget true (sourceTest threshold r)
    have hK := hbudget false (r.K T.o)
    have hfactors : ((r.pl.flatMap fun f =>
        [up T s true (sourceTest threshold r) ⊓ up T s false f.P, up T s true (sourceTest threshold r) ⊓ up T s true (.atom (.atPoint r.z {f.ϖ} r.θ))]).map
          leafCount).sum ≤ (r.pl.map fun f => c * (leafCount f.P + 1 + 1 + 1)).sum := by
      refine flat_sum_le _ _ _ r.pl fun f _ => ?_
      have h1 := hbudget false f.P
      have h2 : leafCount (up T s true (.atom (.atPoint r.z {f.ϖ} r.θ))) ≤ c := by simpa [leafCount] using hbudget true (.atom (.atPoint r.z {f.ϖ} r.θ))
      show leafCount (up T s true (sourceTest threshold r)) + leafCount (up T s false f.P) +
        (leafCount (up T s true (sourceTest threshold r)) + leafCount (up T s true (.atom (.atPoint r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have hwidth := (target_structure T h.wf r hr).1
    have htwo : (r.pl.map fun f => leafCount f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (leafCount f.P + 1)).sum :=
      map_sum_le _ _ r.pl fun f _ => by
        have := leaves_pos f.P
        omega
    rw [List.sum_map_mul_left] at hfactors htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * leafCount (r.K T.o) = c + c * (r.pl.map fun f => leafCount f.P + 1).sum := by rw [hwidth]; ring
    have e0 : leafCount (up T s true (sourceTest threshold r) ⊓ up T s false (r.K T.o)) =
        leafCount (up T s true (sourceTest threshold r)) + leafCount (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have htotal : ((queries T threshold s).map leafCount).sum ≤ 35 * m ^ 3 := by
    have h1 := flat_sum_le _ leafCount (fun r => c * (3 * leafCount (r.K T.o))) T.rules hrule
    have h2 : (T.rules.map fun r => c * (3 * leafCount (r.K T.o))).sum = c * 3 * (T.rules.map fun r => leafCount (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((queries T threshold s).map leafCount).sum ≤ c * 3 * (T.rules.map fun r => leafCount (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨hbound x hx, (member_le_sum _ _ (List.mem_map_of_mem hx)).trans htotal⟩, htotal, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true (sourceTest threshold r) :: (up T s true (sourceTest threshold r) ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true (sourceTest threshold r) ⊓ up T s false f.P, up T s true (sourceTest threshold r) ⊓ up T s true (.atom (.atPoint r.z {f.ϖ} r.θ))]) →
      x ∈ queries T threshold s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

end Selection

end RationalAbcReading.Preliminary
