import RationalAbc.SelectionLeaves

/-!
# Which atoms may enter a rank estimate?

A small point has tag false. A source with tag true may use one
specified vertex or a neutral atom. Every atom must have weights
at most one, at least one weight of size 1/2 or more, and a
threshold with absolute value at most 2 m³.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalEstimate RationalAbcReading.UniformTransfer

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Selection

open RationalAbcReading.WeightedCount.Support

-- Project 11 · P.M02721 · lines 10–148
variable {T : RuleSystem} {s : LocalParameters} {m : ℕ}

private theorem one_le_size (h : RuleSize T s m) : (1 : ℝ) ≤ m :=
  Nat.one_le_cast.2 (h.wf.card.2.2.trans_le h.k)

private theorem threshold_abs (h : RuleSize T s m) {x : ℝ} (h₁ : -(m : ℝ) ≤ x)
    (h₂ : x ≤ (m : ℝ) ^ 3 + m) : |x| ≤ 2 * (m : ℝ) ^ 3 := by
  have hm := one_le_size h
  have := le_self_pow₀ hm (n := 3) (by norm_num)
  rw [abs_le]
  constructor <;> linarith

private theorem one_le_cube (h : RuleSize T s m) : 1 ≤ (m : ℝ) ^ 3 :=
  one_le_pow₀ (one_le_size h)

private theorem slot_surjective (h : T.WellFormed) (l : T.ι) : ∃ β : WittCoordIdx T.dep, slotOf β = l :=
  ⟨⟨(l, 0), (h.dep l).1⟩, rfl⟩

private theorem count_bound (h : T.WellFormed) (U : Finset T.ι) : coordinateCount T.dep U ≤ T.k ^ 2 := by
  refine (Finset.card_le_univ _).trans ?_
  calc Fintype.card (WittCoordIdx T.dep) ≤ Fintype.card (T.ι × Fin T.n) :=
        Fintype.card_le_of_injective (fun β => (β.1.1, ⟨β.1.2, β.2.trans_le (h.dep _).2⟩))
          fun a b e => by
            simp only [Prod.mk.injEq, Fin.mk.injEq] at e
            exact Subtype.ext (Prod.ext e.1 e.2)
    _ ≤ T.k ^ 2 := by
        rw [Fintype.card_prod, Fintype.card_fin, sq]
        exact Nat.mul_le_mul h.card.1 h.card.2.1

private theorem bounded_zero (h : RuleSize T s m) {a : RankAtom T} (hy : a.y = 0)
    (hle : ∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) (hlarge : ∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β)
    (hβ : |a.β| ≤ 2 * (m : ℝ) ^ 3) : RankAtom.Bounded T m a :=
  ⟨hle, hlarge, hβ, fun _ => hy ▸ h.wf.zero⟩

private theorem single_le (β β' : WittCoordIdx T.dep) :
    (Pi.single β (1 : ℝ≥0) : WittCoordIdx T.dep → ℝ≥0) β' ≤ 1 := by
  rcases eq_or_ne β' β with rfl | hne <;> simp [*]

private theorem diagonal_ok (h : RuleSize T s m) (β : WittCoordIdx T.dep) {α : ℝ}
    (hα : |α| ≤ 2 * (m : ℝ) ^ 3) :
    RankAtom.Bounded T m (diagonal T.dep β α) ∧ RankAtom.Neutral T (diagonal T.dep β α) :=
  ⟨bounded_zero h rfl (fun β' => ⟨single_le β β', single_le β β'⟩)
    ⟨β, .inl (by simp [diagonal])⟩ hα, rfl, le_rfl⟩

private theorem single_ok (h : RuleSize T s m) (β : WittCoordIdx T.dep) :
    RankAtom.Bounded T m ⟨0, 0, Pi.single β 1, 0⟩ ∧
      RankAtom.Neutral T (⟨0, 0, Pi.single β 1, 0⟩ : RankAtom T) :=
  ⟨bounded_zero h rfl (fun β' => ⟨zero_le_one, single_le β β'⟩)
    ⟨β, .inr (by simp)⟩ (by simp), rfl, fun _ => zero_le⟩

private theorem cutoff_ok (h : RuleSize T s m) {ω : T.ι → ℝ≥0} {γ : ℝ} (hω : ∀ l, ω l ≤ 1)
    (hlarge : ∃ l, 1 / 2 ≤ ω l) (hγ₀ : 0 ≤ γ) (hγ : γ ≤ m) :
    RankAtom.Bounded T m (cutoff T.dep s ω γ) ∧
      RankAtom.Neutral T (cutoff T.dep s ω γ) := by
  obtain ⟨l, hl⟩ := hlarge
  obtain ⟨β, rfl⟩ := slot_surjective h.wf l
  refine ⟨bounded_zero h rfl (fun _ => ⟨zero_le_one, hω _⟩) ⟨β, .inr hl⟩ ?_, rfl,
    fun _ => zero_le⟩
  have : γ * s.N ≤ γ := mul_le_of_le_one_right hγ₀ h.N
  have := one_le_cube h
  exact threshold_abs h (x := γ * s.N) (by nlinarith [s.N_pos]) (by linarith)

private theorem point_ok (h : RuleSize T s m) {y : Tagged T} {U : Finset T.ι} {θ : ℝ}
    (hU : U.Nonempty) (hθ₀ : 0 ≤ θ) (hθ : θ ≤ m) (hy : y.2 = false → y.1 ∈ T.small) :
    RankAtom.Bounded T m (point T.dep s y U θ) := by
  obtain ⟨l, hl⟩ := hU
  obtain ⟨β, rfl⟩ := slot_surjective h.wf l
  refine ⟨fun β' => ⟨?_, zero_le_one⟩, ⟨β, .inl ?_⟩, ?_, hy⟩
  · simp only [point]
    split_ifs <;> simp
  · simp [point, hl]
  have hnb : (coordinateCount T.dep U : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (count_bound h.wf U).trans (Nat.pow_le_pow_left h.k 2)
  have hA : (coordinateCount T.dep U : ℝ) * s.A ≤ (m : ℝ) ^ 2 * m :=
    mul_le_mul hnb h.A s.A_pos.le (sq_nonneg _)
  have : θ * s.N ≤ θ := mul_le_of_le_one_right hθ₀ h.N
  have := mul_nonneg (Nat.cast_nonneg (coordinateCount T.dep U)) s.A_pos.le
  have := mul_nonneg hθ₀ s.N_pos.le
  exact threshold_abs h (by simp only [point]; linarith)
    (by simp only [point]; nlinarith)

private theorem box_ok (h : RuleSize T s m) :
    (box T.dep s : LatticeExpression (RankAtom T)).All
      (fun a => RankAtom.Bounded T m a ∧ RankAtom.Neutral T a) := by
  have := one_le_cube h
  have hβ (β : WittCoordIdx T.dep) : (slotPair T.dep s β : LatticeExpression (RankAtom T)).All
      (fun a => RankAtom.Bounded T m a ∧ RankAtom.Neutral T a) :=
    ⟨diagonal_ok h β (threshold_abs h (by linarith [s.A_pos])
      (by linarith [h.A])), single_ok h β⟩
  obtain ⟨l⟩ := h.wf.ne
  obtain ⟨β₀, -⟩ := slot_surjective h.wf l
  unfold box
  split
  · next he => exact ((Finset.univ_eq_empty_iff.1 (Finset.toList_eq_nil.1 he)).false β₀).elim
  · exact all_meet.2 ⟨hβ _, List.forall_mem_map.2 fun β _ => hβ β⟩

private theorem margin_ok (h : RuleSize T s m) :
    (margin T.dep s : LatticeExpression (RankAtom T)).All
      (fun a => RankAtom.Bounded T m a ∧ RankAtom.Neutral T a) := by
  have hm := one_le_size h
  obtain ⟨l⟩ := h.wf.ne
  have : s.ε * s.N ≤ 1 := by nlinarith [h.e, h.N, s.ε_pos, s.N_pos]
  have := one_le_cube h
  refine ⟨box_ok h, all_join.2 ⟨cutoff_ok h (fun _ => le_rfl)
    ⟨l, by norm_num⟩ zero_le_one hm, List.forall_mem_map.2 fun β _ => diagonal_ok h β ?_⟩⟩
  exact threshold_abs h (by nlinarith [s.A_pos, s.ε_pos, s.N_pos])
    (by linarith [h.A])

theorem box_margin_ok (h : RuleSize T s m) :
    (box T.dep s : LatticeExpression (RankAtom T)).All
        (fun a => RankAtom.Bounded T m a ∧ RankAtom.Neutral T a) ∧
      (margin T.dep s : LatticeExpression (RankAtom T)).All
        (fun a => RankAtom.Bounded T m a ∧ RankAtom.Neutral T a) :=
  ⟨box_ok h, margin_ok h⟩

theorem small_ok : ∀ (T : RuleSystem) (s : LocalParameters) (m : ℕ), RuleSize T s m →
  ∀ x : LatticeExpression (Constraint T.ι T.V), x.All
      (fun a => a.Bounded T.k ∧ a.Supported T.small) →
    (up T s false x).All (fun a => RankAtom.Bounded T m a ∧ RankAtom.Allowed T none a) := by
  intro T s m h x hx
  have hk : (T.k : ℝ) ≤ m := by exact_mod_cast h.k
  have hfix (a : RankAtom T) (ha : RankAtom.Bounded T m a ∧ RankAtom.Neutral T a) :
      RankAtom.Bounded T m a ∧ RankAtom.Allowed T none a :=
    ⟨ha.1, congrArg Prod.snd ha.2.1⟩
  have hM := all_mono (box_ok h) hfix
  have hO := all_mono (margin_ok h) hfix
  unfold up
  refine all_bind (fun ℓ hℓ => ?_) hx
  cases ℓ with
  | atPoint z U θ =>
    obtain ⟨⟨hU, hθ₀, hθ⟩, hz⟩ := hℓ
    exact ⟨⟨hM, point_ok h hU hθ₀ (hθ.trans hk) fun _ => hz, rfl⟩, hO⟩
  | weightCut ω γ =>
    obtain ⟨⟨hω, hlarge, hγ₀, hγ⟩, -⟩ := hℓ
    exact ⟨⟨hM, hfix _ (cutoff_ok h hω hlarge hγ₀ (hγ.trans hk))⟩, hO⟩

theorem source_ok : ∀ (T : RuleSystem) (s : LocalParameters) (m : ℕ), RuleSize T s m →
  ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ), (Constraint.atPoint z U θ : Constraint T.ι
      T.V).Bounded T.k →
    (up T s true (.atom (.atPoint z U θ))).All
      (fun a => RankAtom.Bounded T m a ∧ RankAtom.Allowed T (some z) a) := by
  intro T s m h z U θ ⟨hU, hθ₀, hθ⟩
  have hfix (a : RankAtom T) (ha : RankAtom.Bounded T m a ∧ RankAtom.Neutral T a) :
      RankAtom.Bounded T m a ∧ RankAtom.Allowed T (some z) a :=
    ⟨ha.1, .inr ha.2⟩
  exact ⟨⟨all_mono (box_ok h) hfix, point_ok h hU hθ₀ (hθ.trans (by exact_mod_cast h.k))
    nofun, .inl rfl⟩, all_mono (margin_ok h) hfix⟩

end Selection

end RationalAbcReading.Preliminary
