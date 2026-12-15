import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite
import RationalAbc.PreliminarySelection

/-!
# Checking the stage systems

Each rule contributes a cutoff and one expression per retained factor.
A factor expression contains the accumulated test from all earlier stages,
the current grid test and the base test. Counting these copies gives the
last inequality in LocalBounds. The same recursion checks the atom bounds
and keeps each vanishing threshold at least twice the error.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalEstimate (LatticeExpression Constraint)
noncomputable section

namespace RationalAbcReading.Preliminary

variable [Parameters]

-- Project 11 · P.M65210 · lines 112–115
def StageSystemsWellFormed : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k →
      LocalBounds ι κ φ n s k →
  k < Parameters.sz k ∧ ∀ x : Choices ι φ s k, (stageSystem ι κ φ n s k x).WellFormed

-- Project 11 · P.M65210 · lines 170–172
def SlotWeightBound : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
    (x : Choices ι φ s k), 1 ≤ k →
  ∀ l, (stageSystem ι κ φ n s k x).τ l ≤ 1

-- Project 11 · P.M71072 · line 29
section
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
-- Project 11 · P.M71072 · line 42
variable {ι κ φ s k}
variable (κ)
-- Project 11 · P.M71072 · lines 85–88
def ruleTest (x : Choices ι φ s k) (i : Fin s) : LatticeExpression (Constraint (Slot ι κ φ s)
    (Vertex ι s
    (fullGrid ι n s k))) :=
  (stageRule κ n x i (accumulatedTest κ n x i)).K (.inl ())
end

section
omit [Parameters]
-- Project 11 · P.M83790 · lines 16–419
-- First count leaves and propagate a predicate through the two operations.
private theorem leafCount_inf {α : Type} (a b : LatticeExpression α) : leafCount (a ⊓ b) = leafCount a + leafCount b := rfl
private theorem leafCount_atom {α : Type} (a : α) : leafCount (LatticeExpression.atom a) = 1 := rfl
private theorem all_inf {α : Type} (q : α → Prop) (a b : LatticeExpression α) : (a ⊓ b).All q ↔ a.All q ∧
    b.All q := Iff.rfl

private theorem leafCount_joinList {α : Type} (x₀ : LatticeExpression α) : ∀ l : List (LatticeExpression α), leafCount (LatticeExpression.joinList x₀ l) = leafCount x₀ +
    (l.map leafCount).sum
  | [] => by simp [LatticeExpression.joinList]
  | a :: l => by
    have ih := leafCount_joinList x₀ l
    simp only [LatticeExpression.joinList] at ih ⊢
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, leafCount, ih]
    omega

theorem all_joinList {α : Type} {q : α → Prop} (x₀ : LatticeExpression α) (h₀ : x₀.All q) :
    ∀ l : List (LatticeExpression α), (∀ w ∈ l, w.All q) → (LatticeExpression.joinList x₀ l).All q
  | [], _ => by simpa [LatticeExpression.joinList] using h₀
  | a :: l, h => by
    have ih := all_joinList x₀ h₀ l (fun w hw => h w (List.mem_cons_of_mem _ hw))
    simp only [LatticeExpression.joinList] at ih ⊢
    simp only [List.foldr_cons, LatticeExpression.All]
    exact ⟨h a (by simp), ih⟩

-- Each factor contributes its expression and one additional test.
private theorem leafCount_rule {ι V : Type} (o : V) (r : Rule ι V) (c : ℕ) (h : ∀ f ∈ r.pl, leafCount f.P ≤ c) :
    leafCount (r.K o) ≤ 1 + r.pl.length * (c + 1) := by
  have key : ∀ L : List (Factor ι V), (∀ f ∈ L, leafCount f.P ≤ c) →
      ((L.map fun f => f.P ⊓ LatticeExpression.atom (Constraint.atPoint o {f.ϖ} (f.g + r.θ))).map leafCount).sum ≤ L.length *
          (c + 1) := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons f L ih =>
      intro hL
      have h1 := hL f (by simp)
      have h2 := ih (fun g hg => hL g (by simp [hg]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, leafCount_inf, leafCount_atom]
      nlinarith
  unfold Rule.K
  rw [leafCount_joinList, leafCount_atom]
  exact Nat.add_le_add_left (key r.pl h) 1

private theorem all_rule {ι V : Type} (o : V) (r : Rule ι V) (q : Constraint ι V → Prop) (hc : q
    (Constraint.weightCut r.ω r.γ))
    (hfactors : ∀ f ∈ r.pl, f.P.All q ∧ q (Constraint.atPoint o {f.ϖ} (f.g + r.θ))) : (r.K o).All q := by
  unfold Rule.K
  refine all_joinList (q := q) (LatticeExpression.atom _) hc _ ?_
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  exact (all_inf q _ _).2 ⟨(hfactors f hf).1, (hfactors f hf).2⟩

section ScalarBounds
variable {k s : ℕ}

private theorem lossRate_pos (hk : 1 ≤ k) : 0 < lossRate k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold lossRate; positivity

private theorem lossRate_le_one (hk : 1 ≤ k) : lossRate k ≤ 1 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold lossRate
  rw [div_le_one (by positivity)]
  nlinarith

private theorem stageScale_nonneg (hk : 1 ≤ k) (j : ℕ) : 0 ≤ stageScale k s j := by
  have he := lossRate_pos hk
  unfold stageScale stageCost
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by positivity) (pow_nonneg (div_nonneg he.le (by positivity)) _)

private theorem stageScale_le_one (hk : 1 ≤ k) (j : ℕ) : stageScale k s j ≤ 1 := by
  have he0 := lossRate_pos hk
  have he1 := lossRate_le_one hk
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold stageScale stageCost
  split_ifs
  · norm_num
  · have h1 : 1 / (4 * ((k : ℝ) ^ 2 + k)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have h3 : 0 ≤ lossRate k / (k : ℝ) ^ 2 := div_nonneg he0.le (by positivity)
    have h2 : lossRate k / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    calc 1 / (4 * ((k : ℝ) ^ 2 + k)) * (lossRate k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 * 1 :=
          mul_le_mul h1 (pow_le_one₀ h3 h2) (pow_nonneg h3 _) zero_le_one
      _ = 1 := one_mul 1

theorem slack_nonneg (hk : 1 ≤ k) : 0 ≤ slack k s := by
  unfold slack
  exact div_nonneg (mul_nonneg (stageScale_nonneg hk 1) (lossRate_pos hk).le) (by positivity)

theorem slack_le_one (hk : 1 ≤ k) : slack k s ≤ 1 := by
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold slack
  rw [div_le_one (by positivity)]
  have := mul_le_mul (stageScale_le_one (s := s) hk 1) (lossRate_le_one hk) (lossRate_pos hk).le zero_le_one
  nlinarith

private theorem stageSlack_nonneg (hk : 1 ≤ k) (j : ℕ) : 0 ≤ stageSlack k s j :=
  mul_nonneg (by positivity) (slack_nonneg hk)

private theorem stageSlack_le (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) : stageSlack k s j ≤ 1 + 2 * k := by
  unfold stageSlack
  have h1 : ((s - j : ℕ) : ℝ) ≤ k := by exact_mod_cast (Nat.sub_le s j).trans hs
  have h0 : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 := slack_nonneg (s := s) hk
  have h3 := slack_le_one (s := s) hk
  nlinarith [mul_nonneg
      (by linarith : (0 : ℝ) ≤ 1 + 2 * ((s - j : ℕ) : ℝ))
      (by linarith : (0 : ℝ) ≤ 1 - slack k s)]

private theorem factorExponent_le (hk : 1 ≤ k) (j G : ℕ) (hG : G ≤ k) : factorExponent k s j G ≤ k :=
    by
  unfold factorExponent rawExponent
  have hc := stageScale_le_one (s := s) hk j
  have hc' := stageScale_nonneg (s := s) hk (j - 1)
  have hθ := slack_nonneg (s := s) hk
  have hG_nonneg : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hG_real : (G : ℝ) ≤ k := by exact_mod_cast hG
  apply max_le (by positivity)
  nlinarith
      [mul_nonneg hG_nonneg
          (by linarith : (0 : ℝ) ≤ 2 * stageScale k s
              (j - 1) + 4 * slack k s),
    mul_le_mul_of_nonneg_left hc hG_nonneg]

private theorem stageThreshold_nonneg (hk : 1 ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') : 0 ≤ stageThreshold k s j
    γ' := by
  unfold stageThreshold
  have := mul_nonneg (stageScale_nonneg (s := s) hk j) hγ
  have := stageSlack_nonneg (s := s) hk j
  have := slack_nonneg (s := s) hk
  linarith

private theorem stageThreshold_le (hk : 1 ≤ k) (hs : s ≤ k) (j : ℕ) {γ' : ℝ} (hγ : 0 ≤ γ') (hγ' : γ' ≤
    (k : ℝ) ^ 2) :
    stageThreshold k s j γ' ≤ (k : ℝ) ^ 2 + 2 * k + 2 := by
  unfold stageThreshold
  have := mul_le_mul (stageScale_le_one (s := s) hk j) hγ' hγ zero_le_one
  have := stageSlack_le hk hs j
  have := slack_le_one (s := s) hk
  linarith

private theorem leafCount_step (W K G k : ℕ) (h : K ≤ 1 + k * (W + G + 2)) : W + K + G + 3 ≤ (k + 2) *
    (W + G + 3) := by
  nlinarith

end ScalarBounds

section Atoms
variable {ι V : Type}
private theorem bounded_test (R : ℕ) (z : V) (T : Finset ι) (θ : ℝ) :
    (Constraint.atPoint z T θ : Constraint ι V).Bounded R ↔ T.Nonempty ∧ 0 ≤ θ ∧ θ ≤ R := Iff.rfl
private theorem bounded_cutoff (R : ℕ) (ω : ι → ℝ≥0) (γ : ℝ) :
    (Constraint.weightCut ω γ : Constraint ι V).Bounded R ↔ (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ ∧ γ ≤ R :=
        Iff.rfl
private theorem supported_cutoff (A : Set V) (ω : ι → ℝ≥0) (γ : ℝ) : (Constraint.weightCut ω γ : Constraint ι V).Supported A := trivial
end Atoms

end

section Stages
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

-- Only the origin and the grid vertices may occur as test points in K.
private def smallVertices (ι : Type) (s B : ℕ) : Set (Vertex ι s B) := {v | ∀ i, v ≠ .inr (.inl
    i)}

private def ValidAtom (ι κ φ : Type) (s B k : ℕ) (a : Constraint (Slot ι κ φ s) (Vertex ι
    s B)) : Prop :=
  a.Bounded (Parameters.sz k) ∧ a.Supported (smallVertices ι s B)

omit [Parameters] [Fintype ι] in
private theorem origin_small (B : ℕ) : (Sum.inl () : Vertex ι s B) ∈ smallVertices ι s B :=
    by simp [smallVertices]
omit [Parameters] [Fintype ι] in
private theorem grid_vertex_small (B : ℕ) (i : Fin s) (g : ι → Fin (B + 1)) :
    (Sum.inr (Sum.inr (i, g)) : Vertex ι s B) ∈ smallVertices ι s B := by simp [smallVertices]

omit [Parameters] in
theorem extra_mem_active (i : Fin s) : (Sum.inr (Sum.inr (Sum.inr (Sum.inr
    ()))) : Slot ι κ φ s) ∈ activeSlots κ i := by
  simp [activeSlots]
omit [Parameters] in
theorem extra_mem_base : (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) : Slot ι κ φ s) ∈
    baseSlots κ := by
  simp [baseSlots]

section
omit [Fintype ι] [Fintype κ] [Fintype φ]
-- The recorded integer weight is in [2,R), where R is the system size.
private theorem variable_weight_bounds (hR : 3 ≤ Parameters.sz k) (x : Choices ι φ s k) (l : ι) :
    2 / (Parameters.sz k : ℝ) ≤ (variableWeight x l : ℝ) ∧ (variableWeight x l : ℝ) ≤ 1 - 1 / (Parameters.sz k : ℝ) :=
        by
  have htarget_nat : (x.1 l : ℕ) < Parameters.sz k := (x.1 l).isLt
  have hmax_lower : 2 ≤ max 2 (x.1 l : ℕ) := le_max_left _ _
  have hm : max 2 (x.1 l : ℕ) + 1 ≤ Parameters.sz k := by
    have : max 2 (x.1 l : ℕ) ≤ Parameters.sz k - 1 := max_le (by omega) (by omega)
    omega
  have e : (variableWeight x l : ℝ) = ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) / (Parameters.sz k : ℝ) := by
    rw [variableWeight, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_natCast]
  have hR_pos : (0 : ℝ) < Parameters.sz k := by exact_mod_cast (show 0 < Parameters.sz k by omega)
  have hmax_real : (2 : ℝ) ≤ ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) := by exact_mod_cast hmax_lower
  have hmax_upper : ((max 2 (x.1 l : ℕ) : ℕ) : ℝ) + 1 ≤ Parameters.sz k := by exact_mod_cast hm
  rw [e]
  refine ⟨div_le_div_of_nonneg_right hmax_real hR_pos.le, ?_⟩
  rw [le_sub_iff_add_le, ← add_div, div_le_one hR_pos]
  exact hmax_upper

private theorem slot_weight_cases (x : Choices ι φ s k) (l : Slot ι κ φ s) : (∃ l',
    slotWeight x l = variableWeight x l') ∨ slotWeight x l = 1 := by
  rcases l with l | c | p | ⟨j, l⟩ | u
  exacts [Or.inl ⟨l, rfl⟩, Or.inr rfl, Or.inr rfl, Or.inl ⟨l, rfl⟩, Or.inr rfl]

private theorem slot_weight_bounds (hR : 3 ≤ Parameters.sz k) (x : Choices ι φ s k)
    (l : Slot ι κ φ s) :
    2 / (Parameters.sz k : ℝ) ≤ (slotWeight x l : ℝ) ∧ (slotWeight x l : ℝ) ≤ 1 := by
  have hR_pos : (0 : ℝ) < Parameters.sz k := by exact_mod_cast (show 0 < Parameters.sz k by omega)
  have hthree : (3 : ℝ) ≤ Parameters.sz k := by exact_mod_cast hR
  rcases slot_weight_cases x l with ⟨l', h⟩ | h
  · rw [h]
    have hb := variable_weight_bounds hR x l'
    have hp : 0 ≤ 1 / (Parameters.sz k : ℝ) := by positivity
    exact ⟨hb.1, by linarith [hb.2]⟩
  · rw [h, NNReal.coe_one]
    exact ⟨by rw [div_le_one hR_pos]; linarith, le_rfl⟩

private theorem slot_weight_upper (hR : 3 ≤ Parameters.sz k) (x : Choices ι φ s k)
    (l : Slot ι κ φ s) : slotWeight x l ≤ 1 := by
  have := (slot_weight_bounds hR x l).2
  exact_mod_cast this

private theorem stage_target_bounds (x : Choices ι φ s k)
    (i : Fin s) : 0 ≤ stageTarget x i ∧ stageTarget x i ≤ (k : ℝ) ^ 2 := by
  have hR_pos : (0 : ℝ) < Parameters.sz k :=
      by exact_mod_cast (show 0 < Parameters.sz k by have := Parameters.size_lower k; omega)
  have htarget_nat : (x.2.1 i : ℕ) ≤ k * k * Parameters.sz k := Nat.lt_succ_iff.1 (x.2.1 i).isLt
  have htarget_upper : ((x.2.1 i : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 * Parameters.sz k := by
    rw [sq]; exact_mod_cast htarget_nat
  unfold stageTarget
  exact ⟨by positivity, by rw [div_le_iff₀ hR_pos]; exact htarget_upper⟩

end

-- Count the initial test separately from the grid, even though the
-- zero point also lies in the grid.
private theorem leafCount_gridTest (i : Fin s) :
    leafCount (gridTest κ n i : LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s
            (fullGrid ι n s k)))) = 1 +
            (chosenGrid ι n s k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ {β : Type} (L : List β) (f : β → LatticeExpression (Constraint (Slot ι κ φ s)
      (Vertex ι s (fullGrid ι n s k)))),
      (∀ b, leafCount (f b) = 1) → ((L.map f).map leafCount).sum = L.length := by
    intro β L f hf
    induction L with
    | nil => simp
    | cons b L ih => simp only [List.map_cons, List.sum_cons, hf, ih, List.length_cons]; omega
  unfold gridTest
  rw [leafCount_joinList, leafCount_atom, key _ _ (fun _ => rfl), Finset.length_toList, Finset.card_univ,
    Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_fin]

private theorem factor_of_stageRule (x : Choices ι φ s k) (i : Fin s) (P : LatticeExpression (Constraint (Slot ι κ
    φ s) (Vertex ι s
    (fullGrid ι n s k))))
    {f : Factor (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k))} (hf : f ∈
        (stageRule κ n x i P).pl) :
    f.P = P ⊓ gridTest κ n i ⊓ baseTest κ n ∧
      ∃ f' : φ, f.ϖ = .inr (.inr (.inl (i, f'))) ∧ ∃ j, f.g = factorExponent k s j (x.2.2.1
          i f') := by
  simp only [stageRule, List.mem_map] at hf
  obtain ⟨f', -, rfl⟩ := hf
  exact ⟨rfl, f', rfl, _, rfl⟩

private theorem stageRule_length (hφ : Fintype.card φ ≤ k) (x : Choices ι φ s k) (i : Fin s)
    (P : LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k)))) :
        (stageRule κ n x i P).pl.length ≤ k := by
  simp only [stageRule, List.length_map]
  exact (List.length_filter_le _ _).trans (by rw [Finset.length_toList, Finset.card_univ]; exact hφ)

private theorem leafCount_stageRule (hφ : Fintype.card φ ≤ k) (x : Choices ι φ s k) (i : Fin s)
    (P : LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k)))) :
    leafCount ((stageRule κ n x i P).K (.inl ())) ≤ 1 + k * (leafCount P + (1 +
            (chosenGrid ι n s k + 1) ^ Fintype.card ι) + 2) := by
  have h := leafCount_rule (Sum.inl ()) (stageRule κ n x i P) (leafCount P + (1 +
      (chosenGrid ι n s k + 1) ^ Fintype.card ι) + 1)
    (fun f hf => by rw [(factor_of_stageRule x i P hf).1, leafCount_inf, leafCount_inf, leafCount_gridTest]; exact le_rfl)
  have hl := stageRule_length (κ := κ) (n := n) hφ x i P
  calc _ ≤ _ := h
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) 1

theorem accumulatedTest_succ (x : Choices ι φ s k) (j : ℕ) : accumulatedTest κ n x (j + 1) =
    if h : j < s then accumulatedTest κ n x j ⊓ ruleTest κ n x ⟨j, h⟩ else accumulatedTest κ n x j := rfl

-- Each step multiplies the running bound by at most k + 2.
private theorem leafCount_accumulated_le (hφ : Fintype.card φ ≤ k) (x : Choices ι φ s k) :
    ∀ j : ℕ,
    leafCount (accumulatedTest κ n x j) + (1 + (chosenGrid ι n s k + 1) ^ Fintype.card ι) + 3 ≤
      (k + 2) ^ j * ((1 + (chosenGrid ι n s k + 1) ^ Fintype.card ι) + 4)
  | 0 => by
    simp only [pow_zero, one_mul]
    show 1 + _ + 3 ≤ _
    omega
  | j + 1 => by
    have ih := leafCount_accumulated_le hφ x j
    rw [accumulatedTest_succ]
    split_ifs with h
    · rw [leafCount_inf]
      have hK : leafCount (ruleTest κ n x ⟨j, h⟩) ≤
          1 + k * (leafCount (accumulatedTest κ n x j) + (1 + (chosenGrid ι n s k + 1) ^ Fintype.card ι) + 2) :=
        leafCount_stageRule hφ x ⟨j, h⟩ (accumulatedTest κ n x j)
      calc leafCount (accumulatedTest κ n x j) + leafCount (ruleTest κ n x ⟨j, h⟩) + (1 +
             (chosenGrid ι n s k + 1) ^ Fintype.card ι) + 3
          ≤ (k + 2) * (leafCount (accumulatedTest κ n x j) + (1 +
              (chosenGrid ι n s k + 1) ^ Fintype.card ι) + 3) := leafCount_step _ _ _ _ hK
        _ ≤ (k + 2) * ((k + 2) ^ j * ((1 + (chosenGrid ι n s k + 1) ^ Fintype.card ι) + 4)) :=
            Nat.mul_le_mul_left _ ih
        _ = (k + 2) ^ (j + 1) * ((1 + (chosenGrid ι n s k + 1) ^ Fintype.card ι) + 4) := by ring
    · exact ih.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))

-- The accumulated count equals one plus the sum of the rule counts.
private theorem leafCount_accumulated_eq (x : Choices ι φ s k) : ∀ j : ℕ, leafCount
    (accumulatedTest κ n x j) =
    1 + ∑ i ∈ Finset.range j, (if h : i < s then leafCount (ruleTest κ n x ⟨i, h⟩) else 0)
  | 0 => by rw [Finset.sum_range_zero]; rfl
  | j + 1 => by
    rw [Finset.sum_range_succ, accumulatedTest_succ]
    split_ifs with h
    · rw [leafCount_inf, leafCount_accumulated_eq x j]; omega
    · rw [leafCount_accumulated_eq x j]; omega

-- Convert a sum over Fin s to the initial segment already bounded above.
private theorem leafCount_sum_le (hL : LocalBounds ι κ φ n s k) (hφ : Fintype.card φ ≤ k)
    (x : Choices ι φ s k) : ((List.finRange s).map fun i => leafCount
        (ruleTest κ n x i)).sum ≤ Parameters.sz k := by
  rw [← List.ofFn_eq_map, List.sum_ofFn]
  have e1 : ∑ i : Fin s, leafCount (ruleTest κ n x i) =
      ∑ i ∈ Finset.range s, (if h : i < s then leafCount (ruleTest κ n x ⟨i, h⟩) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < s then leafCount (ruleTest κ n x ⟨i,
        h⟩) else 0) s]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  have e2 := leafCount_accumulated_eq (κ := κ) (n := n) x s
  have h3 := leafCount_accumulated_le (κ := κ) (n := n) hφ x s
  have hB := hL.complexity
  omega

section Validity
variable (hk : 1 ≤ k) (hs : s ≤ k) (hR : (k : ℝ) ^ 2 + 2 * k + 2 ≤ Parameters.sz k) (hthree : 3 ≤ Parameters.sz k)
include hk hR

-- Every leaf has legal parameters and uses only allowed vertices.
private theorem valid_base : (baseTest κ n : LatticeExpression (Constraint (Slot ι κ φ
    s) (Vertex ι s (fullGrid ι n s k)))).All
    (ValidAtom ι κ φ s (fullGrid ι n s k) k) :=
  ⟨(bounded_test _ _ _ _).2 ⟨⟨_, extra_mem_base⟩, slack_nonneg hk,
      by nlinarith [slack_le_one (s := s) hk]⟩, origin_small _⟩

private theorem valid_grid (i : Fin s) :
    (gridTest κ n i : LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι
        n s k)))).All (ValidAtom ι κ φ s
        (fullGrid ι n s k) k) := by
  have h0 := slack_nonneg (s := s) hk
  have h1 := slack_le_one (s := s) hk
  unfold gridTest
  refine all_joinList (q := ValidAtom ι κ φ s (fullGrid ι n s k) k) _ ?_ _ ?_
  · exact ⟨(bounded_test _ _ _ _).2 ⟨⟨_, extra_mem_active i⟩, by linarith, by nlinarith⟩, grid_vertex_small _ i _⟩
  · intro w hw
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact ⟨(bounded_test _ _ _ _).2 ⟨⟨_, extra_mem_active i⟩, by linarith, by nlinarith⟩, grid_vertex_small _ i _⟩

include hs hthree in
private theorem valid_rule (x : Choices ι φ s k) (i : Fin s) (P : LatticeExpression (Constraint
    (Slot ι κ φ s)
    (Vertex ι s (fullGrid ι n s k))))
    (hP : P.All (ValidAtom ι κ φ s (fullGrid ι n s k) k)) :
    ((stageRule κ n x i P).K (.inl ())).All (ValidAtom ι κ φ s (fullGrid ι n s k) k) := by
  have h0 := slack_nonneg (s := s) hk
  have h1 := slack_le_one (s := s) hk
  have hg := stage_target_bounds x i
  apply all_rule
  · refine ⟨(bounded_cutoff _ _ _).2 ⟨fun l => ?_, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩, ?_, ?_⟩,
      supported_cutoff _ _ _⟩
    · show restrictedWeight κ x i l ≤ 1
      unfold restrictedWeight
      split_ifs
      exacts [slot_weight_upper hthree x l, zero_le_one]
    · show 1 / 2 ≤ restrictedWeight κ x i (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      unfold restrictedWeight
      rw [ite_eq_left (extra_mem_active i)]
      show (1 / 2 : ℝ≥0) ≤ 1
      norm_num
    · exact stageThreshold_nonneg hk _ hg.1
    · exact (stageThreshold_le hk hs _ hg.1 hg.2).trans hR
  · intro f hf
    obtain ⟨hfP, f', -, j, hgf⟩ := factor_of_stageRule x i P hf
    refine ⟨?_, ?_⟩
    · rw [hfP]
      exact ⟨⟨hP, valid_grid hk hR i⟩, valid_base hk hR⟩
    · have hG := factorExponent_le (s := s) hk j _ (Nat.lt_succ_iff.1 (x.2.2.1 i f').isLt)
      refine ⟨(bounded_test _ _ _ _).2 ⟨⟨_, Finset.mem_singleton_self _⟩, ?_, ?_⟩, origin_small _⟩
      · show 0 ≤ f.g + slack k s
        rw [hgf]
        exact add_nonneg (le_max_left _ _) h0
      · show f.g + slack k s ≤ _
        rw [hgf]
        nlinarith

include hs hthree in
private theorem valid_accumulated (x : Choices ι φ s k) : ∀ j : ℕ, (accumulatedTest κ n x j).All
    (ValidAtom ι κ φ s (fullGrid ι n s k) k)
  | 0 => valid_base hk hR
  | j + 1 => by
    rw [accumulatedTest_succ]
    split_ifs with h
    · exact (all_inf _ _ _).2 ⟨valid_accumulated x j, valid_rule hk hs hR hthree x ⟨j, h⟩ _
        (valid_accumulated x j)⟩
    · exact valid_accumulated x j
end Validity

end Stages

-- Project 11 · P.M83790 · lines 423–475
-- Assemble the seven fields of RuleSystem.WellFormed.
theorem stage_systems_well_formed : StageSystemsWellFormed := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hL
  have hs := hL.le
  have hk : 1 ≤ k := by omega
  have hE : (4 * k ^ 2 + 2 * k + 1) * k ≤ Parameters.sz k := by
    have := Parameters.size_lower k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hR : k ^ 2 + 2 * k + 2 ≤ Parameters.sz k := by nlinarith
  have hthree : 3 ≤ Parameters.sz k := by nlinarith
  have hsize_real : (k : ℝ) ^ 2 + 2 * k + 2 ≤ Parameters.sz k := by exact_mod_cast hR
  refine ⟨by nlinarith, fun x => ?_⟩
  refine ⟨⟨?_, (show n ≤ Parameters.sz k
      by omega), (show 0 < Parameters.sz k
      by omega)⟩, ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))⟩, ?_, ?_, ?_, ?_, ?_⟩
  · show Fintype.card (Slot ι κ φ s) ≤ Parameters.sz k
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    have h1 := Nat.mul_le_mul hs hφ
    have h2 := Nat.mul_le_mul hs hι
    nlinarith
  · intro l
    show 0 < slotDepth ι κ φ n s l ∧ slotDepth ι κ φ n s l ≤ n
    rcases l with l | c | p | q | u
    exacts [⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩, ⟨Nat.one_pos, hn⟩, ⟨hn, le_rfl⟩, ⟨hn, le_rfl⟩]
  · intro l
    show 2 / ((Parameters.sz k : ℕ) : ℝ) ≤ (slotWeight x l : ℝ) ∧ (slotWeight x l : ℝ) ≤ 2 - 1 /
        ((Parameters.sz k : ℕ) : ℝ)
    have h := slot_weight_bounds hthree x l
    have hsize_one : (1 : ℝ) ≤ Parameters.sz k := by exact_mod_cast (show 1 ≤ Parameters.sz k by omega)
    have : 1 / ((Parameters.sz k : ℕ) : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hsize_one
    exact ⟨h.1, by linarith [h.2]⟩
  · exact origin_small _
  -- The sum of the rule counts is controlled by LocalBounds.complexity.
  · show (((List.finRange s).map fun i => stageRule κ n x i (accumulatedTest κ n x i)).map
      fun r => leafCount (r.K (Sum.inl ()))).sum ≤ Parameters.sz k
    rw [List.map_map]
    exact leafCount_sum_le hL hφ x
  · intro r hr
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, valid_rule hk hs hsize_real hthree x i _
      (valid_accumulated hk hs hsize_real hthree x i),
        ?_⟩
    · show Constraint.Bounded (Parameters.sz k) (Constraint.atPoint (Sum.inr (Sum.inl i) : Vertex ι s
        (fullGrid ι n s k)) (activeSlots κ i)
        (slack k s))
      exact (bounded_test _ _ _ _).2 ⟨⟨_, extra_mem_active i⟩, slack_nonneg hk,
        by nlinarith [slack_le_one (s := s) hk]⟩
    · intro f hf
      obtain ⟨-, f', hϖ, j, hgf⟩ := factor_of_stageRule x i _ hf
      refine ⟨?_, ?_⟩
      · show slotDepth ι κ φ n s f.ϖ = 1
        rw [hϖ]
        rfl
      · rw [hgf]
        exact le_max_left _ _

-- Project 11 · P.M65367 · lines 8–21
theorem slot_weight_le_one : SlotWeightBound := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ Parameters.sz k := by have := Parameters.size_lower k; omega
  have hM : ∀ m : ι, variableWeight x m ≤ 1 := fun m => by
    unfold variableWeight
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show slotWeight x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl

-- Project 11 · P.M67705 · lines 63–69
omit [Parameters] in
theorem vertex_threshold_bounds {ι : Type} {s B : ℕ} {e : ℝ} (he : 0 ≤ e) (i : Fin s) :
    3 * e ≤ vertexThreshold e (.inr (.inl i) : Vertex ι s B) ∧
        vertexThreshold e (.inr (.inl i) : Vertex ι s B) ≤
        (3 + 2 * s) * e := by
  have h₁ : ((i : ℕ) : ℝ) ≤ s := Nat.cast_le.2 i.2.le
  have h₂ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  exact ⟨mul_le_mul_of_nonneg_right (by linarith) he, mul_le_mul_of_nonneg_right (by linarith) he⟩

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {e : ℝ}

-- Project 11 · P.M86123 · lines 27–65
-- Propagate a lower threshold through the right side of each rule.
theorem rule_threshold (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ slack k s) (x : Choices ι φ s k)
    (i : Fin s)
    (P : LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k))))
    (hP : P.All (ThresholdAtLeast a)) : ((stageRule κ n x i P).K (.inl ())).All (ThresholdAtLeast a) := by
  have h0 := slack_nonneg (s := s) hk
  have two : a ≤ 2 * slack k s := by linarith
  refine all_joinList _ ?_ _ ?_
  · exact trivial
  intro w hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f₀, -, rfl⟩ := List.mem_map.1 hf
  refine ⟨⟨⟨hP, ?_⟩, ha⟩, ha.trans (le_add_of_nonneg_left (le_max_left _ _))⟩
  unfold gridTest
  refine all_joinList _ ?_ _ ?_
  · exact two
  intro w hw
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact two

theorem accumulated_threshold (hk : 1 ≤ k) {a : ℝ} (ha : a ≤ slack k s)
    (x : Choices ι φ s k) :
    ∀ j : ℕ, (accumulatedTest κ n x j).All (ThresholdAtLeast a)
  | 0 => ha
  | j + 1 => by
    rw [accumulatedTest_succ]
    split_ifs with h
    · exact ⟨accumulated_threshold hk ha x j, rule_threshold hk ha x ⟨j, h⟩ _
          (accumulated_threshold hk ha x j)⟩
    · exact accumulated_threshold hk ha x j

-- The local error budget forces every test in every rule to have
-- threshold at least 2e.
theorem stage_separated (hk : 1 ≤ k) (he : 0 ≤ e) (herror : (2 * s + 8) * e ≤ slack k s)
    (x : Choices ι φ s k) :
    Separated (stageSystem ι κ φ n s k x) (vertexThreshold e) e := by
  intro r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  have two : 2 * e ≤ slack k s := le_trans (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) s]) he) herror
  obtain ⟨h₁, h₂⟩ := vertex_threshold_bounds (ι := ι) (B := fullGrid ι n s k) he i
  have one : (1 : ℝ) ≤ Parameters.sz k := by
    exact_mod_cast (show 1 ≤ Parameters.sz k by have := Parameters.size_lower k; omega)
  exact ⟨le_trans (by linarith) h₁, h₂.trans (le_trans
      (by linarith [slack_le_one (s := s) hk]) one), two,
    rule_threshold hk two x i _ (accumulated_threshold hk two x i)⟩
end

end RationalAbcReading.Preliminary
