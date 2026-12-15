import RationalAbc.Lifts.ConvexBalls
import RationalAbc.Lifts.Busemann

/-!
# Translating along a pair of opposite points

When n and n′ have box sum zero, pairing with both gives a nonpositive
sum. On the set where this sum vanishes, the two inequalities from
box superadditivity squeeze one another to equalities. Adding n has an
inverse there, preserves distances and associates with other box sums
in the set. These conclusions hold even when neither individual pairing
vanishes.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
noncomputable section

namespace RationalAbcReading.Lifts.MetricCone

open HadamardSpace

variable {X : Type*} [MetricSpace X] [MetricCone X] [HadamardSpace X] {n n' x y z : X}

-- Project 11 · P.M19375 · lines 15–23
theorem opposite_formulas (h : n ⊞₂ n' = 0) : coneNorm n' = coneNorm n ∧ coneInner n n' = -coneNorm n ^ 2 ∧ dist n n' = 2 * coneNorm n := by
  have h₁ : coneNorm n' = coneNorm n := by rw [← dist_self_box n n', h, coneNorm]
  have h₂ : coneInner n n' = -coneNorm n ^ 2 := by
    have := coneNorm_box_sq n n'
    rw [h, h₁, coneNorm_zero] at this
    linarith
  refine ⟨h₁, h₂, ?_⟩
  rw [← pow_left_inj₀ dist_nonneg (mul_nonneg zero_le_two (coneNorm_nonneg n)) two_ne_zero, dist_sq_eq, h₁, h₂]
  ring

-- Project 11 · P.M19375 · lines 24–28
theorem opposite_of_inner_le (h : coneNorm n' = coneNorm n) (h' : coneInner n n' ≤ -coneNorm n ^ 2) : n ⊞₂ n' = 0 := by
  have h₁ : coneNorm (n ⊞₂ n') ^ 2 ≤ 0 := by rw [coneNorm_box_sq, h]; linarith
  exact dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₁ (sq_nonneg _)))
theorem opposite_smul (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by rw [← smul_box, h, MetricCone.smul_zero]
theorem opposite_sum_le (h : n ⊞₂ n' = 0) (z : X) : coneInner z n + coneInner z n' ≤ 0 := by simpa [h, coneInner_zero_right] using coneInner_add_le_box z n n'

-- Project 11 · P.M19375 · lines 29–35
-- Busemann proves IsConeOrthogonal.symm (29), .smul_right (32–33)
-- and .smul_left (34–35). Its naming follows the argument scaled.
omit [HadamardSpace X] in
theorem orthogonal_zero (n n' : X) : IsConeOrthogonal n n' 0 := by
  simp [IsConeOrthogonal, coneInner_zero_left]

theorem opposite_self (h : n ⊞₂ n' = 0) : IsConeOrthogonal n n' n := by simp [IsConeOrthogonal, coneInner_self, (opposite_formulas h).2.1]

-- Project 11 · P.M19375 · lines 36–41
theorem IsConeOrthogonal.box (h : n ⊞₂ n' = 0) (hx : IsConeOrthogonal n n' x) (hy : IsConeOrthogonal n n' y) : IsConeOrthogonal n n' (x ⊞₂ y) := by
  have h₁ := coneInner_add_le_box n x y
  have h₂ := coneInner_add_le_box n' x y
  rw [coneInner_comm n, coneInner_comm n, coneInner_comm n] at h₁
  rw [coneInner_comm n', coneInner_comm n', coneInner_comm n'] at h₂
  exact le_antisymm (opposite_sum_le h _) (by linarith [hx.ge, hy.ge])

-- Project 11 · P.M19375 · lines 42–45
omit [HadamardSpace X] in
theorem isClosed_orthogonal (n n' : X) : IsClosed {z | IsConeOrthogonal n n' z} := by
  unfold IsConeOrthogonal coneInner coneNorm
  exact isClosed_eq (by fun_prop) continuous_const

theorem closedConvex_orthogonal (h : n ⊞₂ n' = 0) : ClosedConvex {z | IsConeOrthogonal n n' z} := by
  refine ⟨isClosed_orthogonal n n', ?_, 0, orthogonal_zero n n'⟩
  intro x hx y hy t ht
  rw [geodesic_eq_box x y ht]
  exact IsConeOrthogonal.box h (IsConeOrthogonal.smul_right hx _) (IsConeOrthogonal.smul_right hy _)

-- Project 11 · P.M19375 · lines 46–53
theorem IsConeOrthogonal.pair_box (h : n ⊞₂ n' = 0) (hx : IsConeOrthogonal n n' x) (hy : IsConeOrthogonal n n' y) :
    coneInner n (x ⊞₂ y) = coneInner n x + coneInner n y := by
  have h₁ := coneInner_add_le_box n' x y
  have h₂ := opposite_sum_le h (x ⊞₂ y)
  rw [coneInner_comm n', coneInner_comm n', coneInner_comm n'] at h₁
  refine le_antisymm ?_ (coneInner_add_le_box n x y)
  rw [coneInner_comm n, coneInner_comm n, coneInner_comm n]
  linarith [hx.ge, hy.ge]

-- Project 11 · P.M19375 · lines 54–66
/-- Translation by the opposite point undoes the original translation. -/
theorem IsConeOrthogonal.undo (h : n ⊞₂ n' = 0) (hx : IsConeOrthogonal n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  obtain ⟨hn, hi, -⟩ := opposite_formulas h
  have h₁ : coneNorm (x ⊞₂ n ⊞₂ n') ^ 2 = coneNorm x ^ 2 := by
    rw [coneNorm_box_sq, coneNorm_box_sq, coneInner_comm _ n', IsConeOrthogonal.pair_box ((box_comm n' n).trans h) hx.symm (opposite_self h).symm,
      coneInner_comm n', coneInner_comm n', hn, hi]
    linarith [hx.ge, hx.le]
  have h₂ := coneInner_add_le_box x (x ⊞₂ n) n'
  have h₃ := coneInner_add_le_box x x n
  have h₄ : dist x (x ⊞₂ n ⊞₂ n') ^ 2 ≤ 0 := by
    rw [coneInner_self] at h₃
    rw [dist_sq_eq, h₁]
    linarith [hx.ge]
  exact (eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₄ (sq_nonneg _)))).symm

-- Project 11 · P.M19375 · lines 67–71
theorem IsConeOrthogonal.pair_shift (h : n ⊞₂ n' = 0) (hx : IsConeOrthogonal n n' x) (hz : IsConeOrthogonal n n' z) :
    coneInner z (x ⊞₂ n) = coneInner z x + coneInner z n := by
  have h₁ := coneInner_add_le_box z (x ⊞₂ n) n'
  rw [hx.undo h] at h₁
  exact le_antisymm (by linarith [hz.ge]) (coneInner_add_le_box z x n)

-- Project 11 · P.M19375 · lines 72–78
-- Both the translation and its inverse are nonexpanding.
theorem IsConeOrthogonal.dist_box_right (h : n ⊞₂ n' = 0) (hx : IsConeOrthogonal n n' x)
    (hy : IsConeOrthogonal n n' y) : dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  have forward := dist_box_le x n y n
  have backward := dist_box_le (x ⊞₂ n) n' (y ⊞₂ n) n'
  rw [hx.undo h, hy.undo h] at backward
  rw [dist_self, add_zero] at forward backward
  exact le_antisymm forward backward

-- Project 11 · P.M19375 · lines 79–96
theorem IsConeOrthogonal.box_assoc (h : n ⊞₂ n' = 0) (hx : IsConeOrthogonal n n' x) (hy : IsConeOrthogonal n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have hn : coneNorm (x ⊞₂ y ⊞₂ n) ^ 2 = coneNorm (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    rw [coneNorm_box_sq, coneNorm_box_sq, coneNorm_box_sq, coneNorm_box_sq, coneInner_comm _ n, hx.pair_box h hy, hy.pair_shift h hx,
      coneInner_comm n, coneInner_comm n]
    ring
  refine eq_box_of_coneNorm_le_of_coneInner (le_of_sq_le_sq hn.le (coneNorm_nonneg _)) ?_
  have h₁ := coneInner_add_le_box (x ⊞₂ y ⊞₂ n) y n
  have h₂ : ∀ z, coneInner z x + coneInner z y + coneInner z n ≤ coneInner (x ⊞₂ y ⊞₂ n) z := fun z => by
    rw [coneInner_comm _ z]
    linarith [coneInner_add_le_box z (x ⊞₂ y) n, coneInner_add_le_box z x y]
  have hx' := h₂ x
  have hy' := h₂ y
  have hn' := h₂ n
  rw [coneInner_self] at hx' hy' hn'
  rw [coneInner_comm y x] at hy'
  rw [coneInner_comm n x, coneInner_comm n y] at hn'
  rw [coneNorm_box_sq, coneNorm_box_sq, hy.pair_shift h hx]
  linarith

-- Project 11 · P.M19375 · lines 97–102
theorem IsConeOrthogonal.translate_twice (h : n ⊞₂ n' = 0) (hx : IsConeOrthogonal n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have ha := (opposite_self h).smul_right a
  have h₁ : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [(hx.smul_left b).box_assoc (opposite_smul h b) (ha.smul_left b), box_smul_add]
  exact ⟨h₁, by rw [← h₁, ((hx.box h ha).smul_left b).undo (opposite_smul h b)]⟩

-- Project 11 · P.M19375 · lines 103–121
/-- Compatible pairs of opposite points can be added componentwise. -/
theorem opposite_sum {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : IsConeOrthogonal n n' m) (h₂ : IsConeOrthogonal n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, IsConeOrthogonal n n' z → IsConeOrthogonal m m' z → IsConeOrthogonal (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := (box_comm n' n).trans h
  obtain ⟨hn, hi, -⟩ := opposite_formulas h
  obtain ⟨hn', hi', -⟩ := opposite_formulas hm
  have h₃ : coneInner m n + coneInner m' n = 0 := by
    rw [coneInner_comm m, coneInner_comm m', ← h₁.pair_box h h₂, hm, coneInner_zero_right]
  have e₁ : coneInner m n + coneInner m n' = 0 := h₁
  have e₂ : coneInner m' n + coneInner m' n' = 0 := h₂
  have hsq : coneNorm (m' ⊞₂ n') ^ 2 = coneNorm (m ⊞₂ n) ^ 2 := by
    rw [coneNorm_box_sq, coneNorm_box_sq, hn, hn']
    linarith
  refine ⟨opposite_of_inner_le ((pow_left_inj₀ (coneNorm_nonneg _) (coneNorm_nonneg _) two_ne_zero).1 hsq) (le_of_eq ?_),
    fun z hz hz' => ?_⟩
  · rw [h₂.symm.pair_shift h' (h₁.box h (opposite_self h)).symm, coneInner_comm _ m', coneInner_comm _ n', h₁.pair_shift h h₂,
      h₁.symm.pair_box h' (opposite_self h).symm, coneNorm_box_sq, coneInner_comm m' m, coneInner_comm n' m, coneInner_comm n' n, hi, hi']
    linarith
  · rw [IsConeOrthogonal, h₁.pair_shift h hz, h₂.symm.pair_shift h' hz.symm]
    linarith [hz.ge, hz.le, hz'.ge, hz'.le]

end RationalAbcReading.Lifts.MetricCone
