/- Reading edition
Counts lattice points with bounded positive weighted sum, proving finiteness and lower and
upper bounds of simplex-volume type by induction over coordinates with an elementary power
inequality.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.pointConfig

variable {σ : Type} {w : σ → ℝ}

theorem weight_nonneg_of_pos (hw : ∀ v, 0 < w v) (a : σ →₀ ℕ) : 0 ≤ Finsupp.weight w a := by
  rw [Finsupp.weight_apply]; exact Finsupp.sum_nonneg' fun u => nsmul_nonneg (hw u).le _

theorem coord_mul_le_weight (hw : ∀ v, 0 < w v) (a : σ →₀ ℕ) (v : σ) :
    (a v : ℝ) * w v ≤ Finsupp.weight w a := by
  have h := congrArg (Finsupp.weight w) (Finsupp.single_add_erase v a)
  rw [map_add, Finsupp.weight_single, nsmul_eq_mul] at h
  exact h ▸ le_add_of_nonneg_right (weight_nonneg_of_pos hw _)

theorem finite_weight_le [Finite σ] (hw : ∀ v, 0 < w v) (T : ℝ) :
    {a : σ →₀ ℕ | Finsupp.weight w a ≤ T}.Finite := by
  classical
  refine (Set.finite_Iic (Finsupp.equivFunOnFinite.symm fun u => ⌊T / w u⌋₊)).subset fun a h v => ?_
  simpa using Nat.le_floor ((le_div_iff₀ (hw v)).2 ((coord_mul_le_weight hw a v).trans h))

variable (w) in
def supportedPoints (s : Finset σ) (P : ℝ → Prop) : Set (σ →₀ ℕ) := {a | a.support ⊆ s ∧ P (Finsupp.weight w a)}

theorem finite_supportedPoints [Finite σ] (hw : ∀ v, 0 < w v) (s : Finset σ) {P : ℝ → Prop} {T : ℝ}
    (hP : ∀ x, P x → x ≤ T) : (supportedPoints w s P).Finite :=
  Set.Finite.subset (finite_weight_le hw T) fun a h => hP _ h.2

theorem supportedPoints_univ [Fintype σ] (P : ℝ → Prop) : supportedPoints w Finset.univ P = {a | P (Finsupp.weight w a)} :=
  Set.ext fun a => and_iff_right (Finset.subset_univ a.support)

theorem supportedPoints_empty {P : ℝ → Prop} (h : P 0) : supportedPoints w ∅ P = {0} :=
  Set.eq_singleton_iff_unique_mem.2 ⟨⟨by simp, by simpa using h⟩, fun a ha => by simpa using ha.1⟩

theorem supportedPoints_insert [DecidableEq σ] (s : Finset σ) (v : σ) (P : ℝ → Prop) :
    supportedPoints w (insert v s) P =
      supportedPoints w s P ∪ (· + Finsupp.single v 1) '' supportedPoints w (insert v s) fun x => P (x + w v) := by
  ext a
  constructor
  · rintro ⟨hs, hP⟩
    by_cases hWitness : v ∈ a.support
    · have hav := Finsupp.mem_support_iff.1 hWitness
      have hP' : P (Finsupp.weight w (a - Finsupp.single v 1) + w v) := by
        rwa [Finsupp.weight_sub_single_add hav]
      exact Or.inr ⟨_, ⟨Finsupp.support_tsub.trans hs, hP'⟩, Finsupp.sub_add_single_one_cancel hav⟩
    · refine Or.inl ⟨fun u hu => (Finset.mem_insert.1 (hs hu)).resolve_left ?_, hP⟩
      exact fun e => hWitness (e ▸ hu)
  · rintro (⟨hs, hP⟩ | ⟨b, ⟨hs, hP⟩, rfl⟩)
    · exact ⟨hs.trans (Finset.subset_insert v s), hP⟩
    · refine ⟨fun u hu => ?_, by rwa [map_add, Finsupp.weight_single, one_smul]⟩
      rcases Finset.mem_union.1 (Finsupp.support_add hu) with h | h
      exacts [hs h, Finset.mem_insert.2 (Or.inl (by simpa using h))]

theorem ncard_supportedPoints_insert [Finite σ] [DecidableEq σ] (hw : ∀ v, 0 < w v) {s : Finset σ} {v : σ}
    (hWitness : v ∉ s) {P : ℝ → Prop} {T : ℝ} (hP : ∀ x, P x → x ≤ T) :
    (supportedPoints w (insert v s) P).ncard =
      (supportedPoints w s P).ncard + (supportedPoints w (insert v s) fun x => P (x + w v)).ncard := by
  have fin : (supportedPoints w (insert v s) fun x => P (x + w v)).Finite :=
    finite_supportedPoints hw (insert v s) (T := T - w v) fun x hx => le_sub_iff_add_le.2 (hP _ hx)
  have hDisjoint : Disjoint (supportedPoints w s P)
      ((· + Finsupp.single v 1) '' supportedPoints w (insert v s) fun x => P (x + w v)) :=
    Set.disjoint_left.2 fun a ha ⟨b, _, hb⟩ => hWitness (ha.1 (by subst hb; simp))
  rw [supportedPoints_insert s v P, Set.ncard_union_eq hDisjoint (finite_supportedPoints hw s hP) (fin.image _),
    Set.ncard_image_of_injective _ (add_left_injective _)]

theorem induction_on_step {c : ℝ} (hc : 0 < c) {Q : ℝ → Prop} (h : ∀ T, (0 ≤ T - c → Q (T - c)) → Q T)
    (T : ℝ) : Q T := by
  suffices H : ∀ n : ℕ, ∀ T : ℝ, T ≤ n * c → Q T by
    obtain ⟨n, hn⟩ := exists_nat_ge (T / c)
    exact H n T ((div_le_iff₀ hc).1 hn)
  intro n
  induction n with
  | zero => exact fun T hT => h T fun h0 => (by norm_num at hT; linarith : False).elim
  | succ n ih => exact fun T hT => h T fun _ => ih _ (by push_cast at hT; linarith)

private theorem pow_add_linear_le_pow {a b : ℝ} (ha : 0 ≤ a) (h : 0 ≤ 2 * a + b) (k : ℕ) :
    a ^ (k + 1) + (k + 1) * a ^ k * b ≤ (a + b) ^ (k + 1) := by
  simpa using pow_add_mul_le_add_pow ha h (k + 1)

variable [Finite σ]

theorem pow_le_ncard_lt (hw : ∀ v, 0 < w v) (s : Finset σ) : ∀ T : ℝ, 0 < T →
    T ^ s.card ≤ (s.card.factorial * ∏ v ∈ s, w v) * (supportedPoints w s (· < T)).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; rw [supportedPoints_empty (P := (· < T)) hT]; simp
  | insert v s hWitness ih =>
    have hwPos3 := hw v
    have hW : 0 ≤ ∏ u ∈ s, w u := Finset.prod_nonneg fun u _ => (hw u).le
    rw [Finset.card_insert_of_notMem hWitness, Finset.prod_insert hWitness, Nat.factorial_succ]
    refine induction_on_step hwPos3 fun T hrec hT => ?_
    have e : (supportedPoints w (insert v s) fun x => x + w v < T) = supportedPoints w (insert v s) (· < T - w v) := by
      ext; simp [supportedPoints, lt_sub_iff_add_lt]
    rw [ncard_supportedPoints_insert hw hWitness (T := T) fun _ hx => hx.le, e]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (by positivity : (0 : ℝ) ≤ (s.card + 1) * w v)
    have hM : T ^ (s.card + 1) - (s.card + 1) * w v * T ^ s.card ≤ (s.card + 1 : ℝ) *
        s.card.factorial * (w v * ∏ u ∈ s, w u) * (supportedPoints w (insert v s) (· < T - w v)).ncard := by
      rcases lt_or_ge 0 (T - w v) with h | h
      · have h₂ := hrec h.le h
        have h₃ := pow_add_linear_le_pow hT.le (b := -w v) (by linarith) s.card
        rw [← sub_eq_add_neg] at h₃; push_cast at h₂; linarith
      · have hk : T ≤ (s.card + 1) * w v := by
          linarith [mul_nonneg (Nat.cast_nonneg s.card : (0 : ℝ) ≤ s.card) hwPos3.le]
        have h₄ := mul_le_mul_of_nonneg_right hk (pow_nonneg hT.le s.card)
        rw [← pow_succ'] at h₄
        have := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ (s.card + 1) * s.card.factorial)
          (mul_nonneg hwPos3.le hW)) (Nat.cast_nonneg (supportedPoints w (insert v s) (· < T - w v)).ncard)
        linarith
    push_cast; linarith

theorem ncard_le_le_pow (hw : ∀ v, 0 < w v) (s : Finset σ) : ∀ T : ℝ, 0 ≤ T →
    (s.card.factorial * ∏ v ∈ s, w v) * (supportedPoints w s (· ≤ T)).ncard ≤
      (T + ∑ v ∈ s, w v) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => intro T hT; rw [supportedPoints_empty (P := (· ≤ T)) hT]; simp
  | insert v s hWitness ih =>
    have hwPos3 := hw v
    have hS : 0 ≤ ∑ u ∈ s, w u := Finset.sum_nonneg fun u _ => (hw u).le
    rw [Finset.card_insert_of_notMem hWitness, Finset.prod_insert hWitness, Finset.sum_insert hWitness,
      Nat.factorial_succ]
    refine induction_on_step hwPos3 fun T hrec hT => ?_
    have e : (supportedPoints w (insert v s) fun x => x + w v ≤ T) = supportedPoints w (insert v s) (· ≤ T - w v) := by
      ext; simp [supportedPoints, le_sub_iff_add_le]
    rw [ncard_supportedPoints_insert hw hWitness (T := T) fun _ hx => hx, e]
    have h₁ := mul_le_mul_of_nonneg_left (ih T hT) (by positivity : (0 : ℝ) ≤ (s.card + 1) * w v)
    have h₃ := pow_add_linear_le_pow (add_nonneg hT hS) (b := w v) (by linarith) s.card
    rw [add_right_comm, add_assoc] at h₃
    have hM : (s.card + 1 : ℝ) * s.card.factorial * (w v * ∏ u ∈ s, w u) *
        (supportedPoints w (insert v s) (· ≤ T - w v)).ncard ≤ (T + ∑ u ∈ s, w u) ^ (s.card + 1) := by
      rcases le_or_gt 0 (T - w v) with h | h
      · have h₂ := hrec h h
        push_cast at h₂
        rwa [add_comm (w v), sub_add_add_cancel] at h₂
      · rw [show supportedPoints w (insert v s) (· ≤ T - w v) = ∅ from Set.eq_empty_of_forall_notMem
          fun a ha => h.not_ge ((weight_nonneg_of_pos hw a).trans ha.2), Set.ncard_empty]
        simpa using pow_nonneg (add_nonneg hT hS) _
    push_cast; linarith

end AuxiliaryTheory.CoordinateModels.WittPolynomials.pointConfig
