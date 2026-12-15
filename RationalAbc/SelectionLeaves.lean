import RationalAbc.SelectionAtoms

/-!
# Counting leaves before and after expansion

At most m slots of depth at most m give at most m² coordinates.
A common box uses two leaves per coordinate, and a margin uses the
box once more. Each expanded atom costs at most 7 m² leaves.
The final bounds recover the coefficients and number of factors from
the target expression of one well-formed rule.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

open RationalAbcReading.WeightedCount.Support

-- Project 11 · P.M01451 · lines 10–91
private theorem all_inf {α : Type} (q : α → Prop) (a b : LatticeExpression α) :
    (a ⊓ b).All q ↔ a.All q ∧ b.All q :=
  Iff.rfl

private theorem leaves_bind {α β : Type} (g : α → LatticeExpression β) (c : ℕ) (hg : ∀ a, leafCount (g a) ≤ c)
    (x : LatticeExpression α) : leafCount (x.bind g) ≤ c * leafCount x := by
  induction x with
  | atom a => simpa [LatticeExpression.bind, leafCount] using hg a
  | sup x y ih ih' =>
    simp only [LatticeExpression.bind, leafCount, Nat.mul_add]
    exact Nat.add_le_add ih ih'
  | inf x y ih ih' =>
    simp only [LatticeExpression.bind, leafCount, Nat.mul_add]
    exact Nat.add_le_add ih ih'

theorem leaves_join {α : Type} (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    leafCount (LatticeExpression.joinList x₀ l) = leafCount x₀ + (l.map leafCount).sum := by
  induction l with
  | nil => simp [LatticeExpression.joinList]
  | cons a l ih =>
    simp only [LatticeExpression.joinList] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, leafCount, ih]
    omega

theorem leaves_meet {α : Type} (x₀ : LatticeExpression α) (l : List (LatticeExpression α)) :
    leafCount (meetList x₀ l) = leafCount x₀ + (l.map leafCount).sum := by
  induction l with
  | nil => simp [meetList]
  | cons a l ih =>
    simp only [meetList] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, leafCount, ih]
    omega

private theorem leaves_atoms {α β : Type} (f : β → α) (l : List β) :
    ((l.map fun b => LatticeExpression.atom (f b)).map leafCount).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, leafCount]
    omega

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (s : LocalParameters) {V : Type} [Zero V]

private theorem leaves_box :
    leafCount (box dep s : LatticeExpression (RankConstraint dep V)) ≤ 2 * max (Fintype.card (WittCoordIdx dep)) 1 := by
  have hlen := Finset.length_toList (Finset.univ : Finset (WittCoordIdx dep))
  rw [Finset.card_univ] at hlen
  unfold box
  split
  · simp only [leafCount]
    omega
  · next β l h =>
    rw [h, List.length_cons] at hlen
    rw [leaves_meet, List.map_map]
    have pair_size : (leafCount ∘ slotPair dep s (V := V) : WittCoordIdx dep → ℕ) = fun _ => 2 :=
      funext fun _ => rfl
    rw [pair_size, List.map_const', List.sum_replicate, smul_eq_mul, ← hlen]
    have h2 : leafCount (slotPair dep s β : LatticeExpression (RankConstraint dep V)) = 2 := rfl
    omega

private theorem leaves_margin : leafCount (margin dep s : LatticeExpression (RankConstraint dep V)) =
    leafCount (box dep s : LatticeExpression (RankConstraint dep V)) + 1 + Fintype.card (WittCoordIdx dep) := by
  have h := leaves_join (LatticeExpression.atom (cutoff dep s 1 1 : RankConstraint dep V))
    ((Finset.univ : Finset (WittCoordIdx dep)).toList.map
      fun β => LatticeExpression.atom (diagonal dep β (s.A + s.ε * s.N)))
  rw [leaves_atoms, Finset.length_toList, Finset.card_univ] at h
  change leafCount (box dep s : LatticeExpression (RankConstraint dep V)) + leafCount (LatticeExpression.joinList _ _) = _
  rw [h]
  simp only [leafCount]
  omega

private theorem leaves_expand (a : Constraint ι V) : leafCount (expand dep s a) =
    leafCount (box dep s : LatticeExpression (RankConstraint dep V)) + 1 + leafCount (margin dep s : LatticeExpression (RankConstraint dep V)) := by
  cases a <;> rfl

private theorem leaves_expand_le (a : Constraint ι V) :
    leafCount (expand dep s a) ≤ 5 * max (Fintype.card (WittCoordIdx dep)) 1 + 2 := by
  have := leaves_box dep s (V := V)
  have := le_max_left (Fintype.card (WittCoordIdx dep)) 1
  rw [leaves_expand, leaves_margin]
  omega

end

-- Project 11 · P.M01451 · lines 95–122
theorem card_le {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (h : ∀ l, dep l ≤ n) : Fintype.card (WittCoordIdx dep) ≤ Fintype.card ι * n := by
  have hc : Fintype.card (WittCoordIdx dep) ≤ Fintype.card (ι × Fin n) :=
    Fintype.card_le_of_injective (fun v => (v.1.1, ⟨v.1.2, v.2.trans_le (h _)⟩)) fun v w hvw => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at hvw
      exact Subtype.ext (Prod.ext hvw.1 hvw.2)
  simpa using hc

theorem leaves_up : ∀ (T : RuleSystem) (s : LocalParameters) (m : ℕ), RuleSize T s m →
  ∀ (b : Bool) (x : LatticeExpression (Constraint T.ι T.V)), leafCount (up T s b x) ≤ 7 * m ^ 2 * leafCount x := by
  intro T s m h b x
  have hk := h.wf.card
  have hm : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ (hk.2.2.trans_le h.k)
  have hcard : Fintype.card (WittCoordIdx T.dep) ≤ m ^ 2 :=
    (card_le T.dep T.n fun l => (h.wf.dep l).2).trans <| sq m ▸
      Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
  refine leaves_bind _ _ (fun a => ?_) x
  have := leaves_expand_le (V := Tagged T) T.dep s (mapPoint (fun v => ((v, b) : Tagged T)) a)
  have := max_le hcard hm
  omega

theorem target_structure : ∀ (T : RuleSystem), T.WellFormed → ∀ r ∈ T.rules,
  leafCount (r.K T.o) = 1 + (r.pl.map fun f => leafCount f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.All (fun a => a.Bounded T.k ∧ a.Supported T.small) ∧
    (Constraint.atPoint T.o {f.ϖ} (f.g + r.θ) : Constraint T.ι
        T.V).Bounded T.k := by
  intro T hT r hr
  have hK := (hT.rule r hr).2.1
  unfold Rule.K at hK ⊢
  rw [all_join] at hK
  refine ⟨by rw [leaves_join, List.map_map]; rfl, fun f hf => ?_⟩
  have hf' := (all_inf _ _ _).1 (hK.2 _ (List.mem_map.2 ⟨f, hf, rfl⟩))
  exact ⟨hf'.1, hf'.2.1⟩

-- Project 11 · P.M43649 · lines 10–15
private theorem bounded_mono {ι V : Type} {k k' : ℕ} (h : k ≤ k') :
    ∀ a : Constraint ι V, a.Bounded k → a.Bounded k'
  | .atPoint _ _ _, ⟨hT, h0, hθ⟩ => ⟨hT, h0, hθ.trans (by exact_mod_cast h)⟩
  | .weightCut _ _, ⟨hω, hω_pos, h0, hγ⟩ => ⟨hω, hω_pos, h0, hγ.trans (by exact_mod_cast h)⟩

private theorem leaves_inf {α : Type} (x y : LatticeExpression α) : leafCount (x ⊓ y) = leafCount x + leafCount y := rfl

-- Project 11 · P.M43649 · lines 31–57
theorem rule_bounds : ∀ (T : RuleSystem), T.WellFormed → ∀ k' : ℕ, T.k ≤ k' →
  ∀ r ∈ T.rules,
  r.S.All (Constraint.Bounded k') ∧ (r.K T.o).All (Constraint.Bounded k') ∧ leafCount (r.K
      T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.All (Constraint.Bounded k') ∧ leafCount f.P ≤
      T.k ∧
    (LatticeExpression.atom (Constraint.atPoint r.z {f.ϖ} r.θ) : LatticeExpression (Constraint T.ι T.V)).All
        (Constraint.Bounded k') := by
  intro T hT k' hk r hr
  have hk' : (T.k : ℝ) ≤ k' := by exact_mod_cast hk
  obtain ⟨hS, hK, hg⟩ := hT.rule r hr
  have hsize : leafCount (r.K T.o) ≤ T.k :=
    (List.le_sum_of_mem (List.mem_map_of_mem hr)).trans hT.size
  have hK' : (r.K T.o).All (Constraint.Bounded T.k) := all_mono hK fun _ ha => ha.1
  rw [Rule.K, all_join] at hK'
  obtain ⟨⟨-, -, hγ_nonneg, hγ⟩, hparts⟩ := hK'
  have hcount := hsize
  rw [Rule.K, leaves_join] at hcount
  have hθ : r.T.Nonempty ∧ 0 ≤ r.θ ∧ r.θ ≤ (T.k : ℝ) := hS
  refine ⟨all_mono hS (bounded_mono hk), all_mono hK fun a ha => bounded_mono hk a ha.1, hsize, hγ_nonneg,
    hγ, ?_, fun f hf => ?_⟩
  · have hlen := List.length_le_sum_of_one_le
      ((r.pl.map
          fun f => f.P ⊓ LatticeExpression.atom (Constraint.atPoint T.o {f.ϖ} (f.g + r.θ))).map leafCount)
      (by intro i hi; obtain ⟨a, -, rfl⟩ := List.mem_map.1 hi; exact leaves_pos a)
    simp only [List.length_map] at hlen
    omega
  · have hmem := List.mem_map_of_mem (f := fun f : Factor T.ι T.V =>
      f.P ⊓ LatticeExpression.atom (Constraint.atPoint T.o {f.ϖ} (f.g + r.θ))) hf
    obtain ⟨hP, -, -, hgθ⟩ := hparts _ hmem
    have hsum := List.le_sum_of_mem (List.mem_map_of_mem (f := leafCount) hmem)
    rw [leaves_inf] at hsum
    exact ⟨(hg f hf).2, by linarith, all_mono hP (bounded_mono hk), by omega,
      ⟨Finset.singleton_nonempty _, hθ.2.1, hθ.2.2.trans hk'⟩⟩

end Selection

end RationalAbcReading.Preliminary
