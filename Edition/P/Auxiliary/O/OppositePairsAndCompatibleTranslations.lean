/- Reading edition
Characterizes opposite pairs by norms and inner products, then proves that translation by
either member preserves distances on their closed compatible set.
-/

module

public import P.Auxiliary.M.MetricConeInnerProductsAndAddition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {n n' x y z : X}
theorem norm_inner_dist_of_box_eq_zero (h : n ⊞₂ n' = 0) : norm2 n' = norm2 n ∧ pairing2 n n' = -norm2 n ^ 2 ∧ dist n n' = 2 * norm2 n := by
  have h₁ : norm2 n' = norm2 n := by rw [← dist_self_box n n', h, norm2]
  have h₂ : pairing2 n n' = -norm2 n ^ 2 := by
    have := normOf_box_sq n n'
    rw [h, h₁, normOf_zero] at this
    linarith
  refine ⟨h₁, h₂, ?_⟩
  rw [← pow_left_inj₀ dist_nonneg (mul_nonneg zero_le_two (normOf_nonneg n)) two_ne_zero, dist_sq_eq_norm_sq_sub_inner, h₁, h₂]
  ring
theorem box_eq_zero_of_norm_eq_inner_le (h : norm2 n' = norm2 n) (h' : pairing2 n n' ≤ -norm2 n ^ 2) : n ⊞₂ n' = 0 := by
  have h₁ : norm2 (n ⊞₂ n') ^ 2 ≤ 0 := by rw [normOf_box_sq, h]; linarith
  exact normOf_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₁ (sq_nonneg _)))
theorem smul_box_eq_zero (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by rw [← smul_box, h, smul_zero2]
theorem inner_add_nonpos_of_box_eq_zero (h : n ⊞₂ n' = 0) (z : X) : pairing2 z n + pairing2 z n' ≤ 0 := by simpa [h] using inner_box_left_of_compatible z n n'
theorem Orthogonal2.symm (h : Orthogonal2 n n' z) : Orthogonal2 n' n z := (add_comm _ _).trans h
theorem compatible_zero (n n' : X) : Orthogonal2 n n' 0 := by simp [Orthogonal2]
theorem compatible_self_of_box_eq_zero (h : n ⊞₂ n' = 0) : Orthogonal2 n n' n := by simp [Orthogonal2, inner_self, (norm_inner_dist_of_box_eq_zero h).2.1]
theorem Orthogonal2.smul (hz : Orthogonal2 n n' z) (a : ℝ≥0) : Orthogonal2 n n' (a • z) := by
  rw [Orthogonal2, inner_smul_left2, inner_smul_left2, ← mul_add, hz, mul_zero]
theorem Orthogonal2.smul_left2 (hz : Orthogonal2 n n' z) (a : ℝ≥0) : Orthogonal2 (a • n) (a • n') z := by
  rw [Orthogonal2, inner_smul_right2, inner_smul_right2, ← mul_add, hz, mul_zero]
theorem Orthogonal2.box (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (hy : Orthogonal2 n n' y) : Orthogonal2 n n' (x ⊞₂ y) := by
  have h₁ := inner_box_left_of_compatible n x y
  have h₂ := inner_box_left_of_compatible n' x y
  rw [inner_comm n, inner_comm n, inner_comm n] at h₁
  rw [inner_comm n', inner_comm n', inner_comm n'] at h₂
  exact le_antisymm (inner_add_nonpos_of_box_eq_zero h _) (by linarith [hx.ge, hy.ge])
theorem isClosed_compatible (n n' : X) : IsClosed {z | Orthogonal2 n n' z} :=
  isClosed_eq ((continuous_inner2.comp (.prodMk_left n)).add (continuous_inner2.comp (.prodMk_left n'))) continuous_const
theorem isClosedCone_compatible (h : n ⊞₂ n' = 0) : CompleteCATZeroSpace.ClosedConvexSet {z | Orthogonal2 n n' z} :=
  ⟨isClosed_compatible n n', convex_of_smul_box_mem (fun a _ hx => Orthogonal2.smul hx a) fun _ hx _ hy => Orthogonal2.box h hx hy, 0, compatible_zero n n'⟩
theorem Orthogonal2.inner_box_of_compatible (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (hy : Orthogonal2 n n' y) :
    pairing2 n (x ⊞₂ y) = pairing2 n x + pairing2 n y := by
  have h₁ := inner_box_left_of_compatible n' x y
  have h₂ := inner_add_nonpos_of_box_eq_zero h (x ⊞₂ y)
  rw [inner_comm n', inner_comm n', inner_comm n'] at h₁
  refine le_antisymm ?_ (inner_box_left_of_compatible n x y)
  rw [inner_comm n, inner_comm n, inner_comm n]
  linarith [hx.ge, hy.ge]
theorem Orthogonal2.field_point_ext_of_base_change (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  obtain ⟨hn, hi, -⟩ := norm_inner_dist_of_box_eq_zero h
  have h₁ : norm2 (x ⊞₂ n ⊞₂ n') ^ 2 = norm2 x ^ 2 := by
    rw [normOf_box_sq, normOf_box_sq, inner_comm _ n', Orthogonal2.inner_box_of_compatible ((box_comm n' n).trans h) hx.symm (compatible_self_of_box_eq_zero h).symm,
      inner_comm n', inner_comm n', hn, hi]
    linarith [hx.ge, hx.le]
  have h₂ := inner_box_left_of_compatible x (x ⊞₂ n) n'
  have h₃ := inner_box_left_of_compatible x x n
  have h₄ : dist x (x ⊞₂ n ⊞₂ n') ^ 2 ≤ 0 := by
    rw [inner_self] at h₃
    rw [dist_sq_eq_norm_sq_sub_inner, h₁]
    linarith [hx.ge]
  exact (eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₄ (sq_nonneg _)))).symm
theorem Orthogonal2.inner_box_left_of_compatible (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (hz : Orthogonal2 n n' z) :
    pairing2 z (x ⊞₂ n) = pairing2 z x + pairing2 z n := by
  have h₁ := MetricCone.inner_box_left_of_compatible z (x ⊞₂ n) n'
  rw [hx.field_point_ext_of_base_change h] at h₁
  exact le_antisymm (by linarith [hz.ge]) (MetricCone.inner_box_left_of_compatible z x n)
theorem Orthogonal2.dist_box_eq_of_compatible (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (hy : Orthogonal2 n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  have h₁ := MetricCone.dist_box_eq_of_compatible x n y n
  have h₂ := MetricCone.dist_box_eq_of_compatible (x ⊞₂ n) n' (y ⊞₂ n) n'
  rw [hx.field_point_ext_of_base_change h, hy.field_point_ext_of_base_change h] at h₂
  rw [dist_self, add_zero] at h₁ h₂
  exact le_antisymm h₁ h₂
theorem Orthogonal2.box_assoc2 (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (hy : Orthogonal2 n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have hn : norm2 (x ⊞₂ y ⊞₂ n) ^ 2 = norm2 (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    rw [normOf_box_sq, normOf_box_sq, normOf_box_sq, normOf_box_sq, inner_comm _ n, hx.inner_box_of_compatible h hy, hy.inner_box_left_of_compatible h hx,
      inner_comm n, inner_comm n]
    ring
  refine eq_add_of_norm_le (le_of_sq_le_sq hn.le (normOf_nonneg _)) ?_
  have h₁ := MetricCone.inner_box_left_of_compatible (x ⊞₂ y ⊞₂ n) y n
  have h₂ : ∀ z, pairing2 z x + pairing2 z y + pairing2 z n ≤ pairing2 (x ⊞₂ y ⊞₂ n) z := fun z => by
    rw [inner_comm _ z]
    linarith [MetricCone.inner_box_left_of_compatible z (x ⊞₂ y) n, MetricCone.inner_box_left_of_compatible z x y]
  have hx' := h₂ x
  have hy' := h₂ y
  have hn' := h₂ n
  rw [inner_self] at hx' hy' hn'
  rw [inner_comm y x] at hy'
  rw [inner_comm n x, inner_comm n y] at hn'
  rw [normOf_box_sq, normOf_box_sq, hy.inner_box_left_of_compatible h hx]
  linarith
theorem Orthogonal2.box_smul_add_and_cancel (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have ha := (compatible_self_of_box_eq_zero h).smul a
  have h₁ : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [(hx.smul_left2 b).box_assoc2 (smul_box_eq_zero h b) (ha.smul_left2 b), smul_box_smul_same]
  exact ⟨h₁, by rw [← h₁, ((hx.box h ha).smul_left2 b).field_point_ext_of_base_change (smul_box_eq_zero h b)]⟩
theorem box_opposite_pairs_compatible {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : Orthogonal2 n n' m) (h₂ : Orthogonal2 n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, Orthogonal2 n n' z → Orthogonal2 m m' z → Orthogonal2 (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := (box_comm n' n).trans h
  obtain ⟨hn, hi, -⟩ := norm_inner_dist_of_box_eq_zero h
  obtain ⟨hn', hi', -⟩ := norm_inner_dist_of_box_eq_zero hm
  have h₃ : pairing2 m n + pairing2 m' n = 0 := by
    rw [inner_comm m, inner_comm m', ← h₁.inner_box_of_compatible h h₂, hm, inner_zero_right2]
  have e₁ : pairing2 m n + pairing2 m n' = 0 := h₁
  have e₂ : pairing2 m' n + pairing2 m' n' = 0 := h₂
  have hsq : norm2 (m' ⊞₂ n') ^ 2 = norm2 (m ⊞₂ n) ^ 2 := by
    rw [normOf_box_sq, normOf_box_sq, hn, hn']
    linarith
  refine ⟨box_eq_zero_of_norm_eq_inner_le ((pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 hsq) (le_of_eq ?_),
    fun z hz hz' => ?_⟩
  · rw [h₂.symm.inner_box_left_of_compatible h' (h₁.box h (compatible_self_of_box_eq_zero h)).symm, inner_comm _ m', inner_comm _ n', h₁.inner_box_left_of_compatible h h₂,
      h₁.symm.inner_box_of_compatible h' (compatible_self_of_box_eq_zero h).symm, normOf_box_sq, inner_comm m' m, inner_comm n' m, inner_comm n' n, hi, hi']
    linarith
  · rw [Orthogonal2, h₁.inner_box_left_of_compatible h hz, h₂.symm.inner_box_left_of_compatible h' hz.symm]
    linarith [hz.ge, hz.le, hz'.ge, hz'.le]
end MetricCone

end AuxiliaryTheory
