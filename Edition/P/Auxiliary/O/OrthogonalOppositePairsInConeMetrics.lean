/- Reading edition
Studies pairs n, n′ with n ⊞2 n′ = 0 in a cone metric space and their orthogonality set,
showing it is a closed convex cone where translation by n acts isometrically.
-/

module

public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace MetricCone
variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {n n' x y z : X}

private theorem gram_add_le_gram_box (z x y : X) : pairing2 x z + pairing2 y z ≤ pairing2 (x ⊞₂ y) z := by
  simpa only [inner_comm _ z] using MetricCone.inner_box_left_of_compatible z x y

private theorem norm_eq_of_sq_eq {x y : X} (h : norm2 x ^ 2 = norm2 y ^ 2) : norm2 x = norm2 y :=
  (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 h

theorem norm_inner_dist_of_box_eq_zero (h : n ⊞₂ n' = 0) :
    norm2 n' = norm2 n ∧ pairing2 n n' = -norm2 n ^ 2 ∧ dist n n' = 2 * norm2 n := by
  have h1 : norm2 n' = norm2 n := by rw [← dist_self_box n n', h]; rfl
  have h2 : pairing2 n n' = -norm2 n ^ 2 := by
    have e := normOf_box_sq n n'
    norm_num [h, h1] at e; linarith
  refine ⟨h1, h2, (pow_left_inj₀ dist_nonneg (by linarith [normOf_nonneg n]) two_ne_zero).1 ?_⟩
  rw [dist_sq_eq_norm_sq_sub_inner, h1, h2]; ring

theorem box_eq_zero_of_norm_eq_inner_le (h : norm2 n' = norm2 n) (h' : pairing2 n n' ≤ -norm2 n ^ 2) : n ⊞₂ n' = 0 := by
  refine (eq_add_of_norm_le (w := 0) (by simp [normOf_nonneg]) ?_).symm
  rw [gram_zero_left4, gram_zero_left4, normOf_box_sq, h]; linarith

theorem smul_box_eq_zero (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by
  rw [← smul_box, h, smul_zero2]

theorem inner_add_nonpos_of_box_eq_zero (h : n ⊞₂ n' = 0) (z : X) : pairing2 z n + pairing2 z n' ≤ 0 := by
  simpa [h] using MetricCone.inner_box_left_of_compatible z n n'

theorem Orthogonal2.symm (h : Orthogonal2 n n' z) : Orthogonal2 n' n z := (add_comm _ _).trans h

theorem compatible_zero (n n' : X) : Orthogonal2 n n' 0 := by simp [Orthogonal2]

theorem compatible_self_of_box_eq_zero (h : n ⊞₂ n' = 0) : Orthogonal2 n n' n := by
  simp [Orthogonal2, inner_self, (norm_inner_dist_of_box_eq_zero h).2.1]

theorem Orthogonal2.smul (hz : Orthogonal2 n n' z) (a : ℝ≥0) : Orthogonal2 n n' (a • z) := by
  simp_all [Orthogonal2, inner_smul_left2, ← mul_add]

theorem Orthogonal2.smul_left2 (hz : Orthogonal2 n n' z) (a : ℝ≥0) : Orthogonal2 (a • n) (a • n') z := by
  simp_all [Orthogonal2, inner_smul_right2, ← mul_add]

theorem Orthogonal2.box (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (hy : Orthogonal2 n n' y) : Orthogonal2 n n' (x ⊞₂ y) := by
  unfold Orthogonal2 at *
  linarith [gram_add_le_gram_box n x y, gram_add_le_gram_box n' x y, inner_add_nonpos_of_box_eq_zero h (x ⊞₂ y)]

theorem isClosed_compatible (n n' : X) : IsClosed {z | Orthogonal2 n n' z} :=
  isClosed_eq ((continuous_inner2.comp (.prodMk_left n)).add (continuous_inner2.comp (.prodMk_left n')))
    continuous_const

theorem isClosedCone_compatible (h : n ⊞₂ n' = 0) : CompleteCATZeroSpace.ClosedConvexSet {z | Orthogonal2 n n' z} :=
  ⟨isClosed_compatible n n',
    convex_of_smul_box_mem (fun a _ hz => Orthogonal2.smul hz a) (fun _ hx _ hy => Orthogonal2.box h hx hy),
    ⟨0, compatible_zero n n'⟩⟩

theorem Orthogonal2.inner_box_of_compatible (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (hy : Orthogonal2 n n' y) :
    pairing2 n (x ⊞₂ y) = pairing2 n x + pairing2 n y := by
  have hBoxOrthogonal := hx.box h hy
  unfold Orthogonal2 at *
  rw [inner_comm n (x ⊞₂ y), inner_comm n x, inner_comm n y]
  linarith [gram_add_le_gram_box n x y, gram_add_le_gram_box n' x y]

theorem Orthogonal2.field_point_ext_of_base_change (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  have h' : n' ⊞₂ n = 0 := box_comm n n' ▸ h
  obtain ⟨hCompatible, hnn, -⟩ := norm_inner_dist_of_box_eq_zero h
  have e := Orthogonal2.inner_box_of_compatible h' hx.symm (compatible_self_of_box_eq_zero h).symm
  unfold Orthogonal2 at hx
  have sq : norm2 (x ⊞₂ n ⊞₂ n') ^ 2 = norm2 x ^ 2 := by
    rw [normOf_box_sq, normOf_box_sq, hCompatible]; linarith [inner_comm (x ⊞₂ n) n', inner_comm n' x, inner_comm n' n]
  refine (eq_add_of_norm_le (norm_eq_of_sq_eq sq).ge ?_).symm
  rw [sq]; linarith [MetricCone.inner_box_left_of_compatible x x n, inner_self x]

theorem Orthogonal2.inner_box_left_of_compatible (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (hz : Orthogonal2 n n' z) :
    pairing2 z (x ⊞₂ n) = pairing2 z x + pairing2 z n := by
  have c := MetricCone.inner_box_left_of_compatible z (x ⊞₂ n) n'
  rw [hx.field_point_ext_of_base_change h] at c
  unfold Orthogonal2 at hz
  linarith [MetricCone.inner_box_left_of_compatible z x n]

theorem Orthogonal2.dist_box_eq_of_compatible (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (hy : Orthogonal2 n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  refine le_antisymm (by simpa using MetricCone.dist_box_eq_of_compatible x n y n) ?_
  simpa [hx.field_point_ext_of_base_change h, hy.field_point_ext_of_base_change h] using MetricCone.dist_box_eq_of_compatible (x ⊞₂ n) n' (y ⊞₂ n) n'

theorem Orthogonal2.box_assoc2 (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (hy : Orthogonal2 n n' y) :
    x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have e1 := Orthogonal2.inner_box_of_compatible h hx hy
  have e2 := Orthogonal2.inner_box_left_of_compatible h hy hx
  have := normOf_box_sq (x ⊞₂ y) n
  have := normOf_box_sq x y
  have := inner_comm (x ⊞₂ y) n
  have := inner_comm n x
  have := inner_comm n y
  have sq : norm2 (x ⊞₂ y ⊞₂ n) ^ 2 = norm2 (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    linarith [normOf_box_sq x (y ⊞₂ n), normOf_box_sq y n]
  refine eq_add_of_norm_le (norm_eq_of_sq_eq sq).le ?_
  rw [← sq]
  linarith [inner_comm (x ⊞₂ y ⊞₂ n) x, MetricCone.inner_box_left_of_compatible x (x ⊞₂ y) n, MetricCone.inner_box_left_of_compatible x x y, inner_self x,
    inner_comm (x ⊞₂ y ⊞₂ n) (y ⊞₂ n), MetricCone.inner_box_left_of_compatible (y ⊞₂ n) (x ⊞₂ y) n, MetricCone.inner_box_left_of_compatible (y ⊞₂ n) x y,
    inner_comm (y ⊞₂ n) x, inner_comm (y ⊞₂ n) y, MetricCone.inner_box_left_of_compatible y y n, inner_self y,
    inner_comm (y ⊞₂ n) n, MetricCone.inner_box_left_of_compatible n y n, inner_self n]

theorem Orthogonal2.box_smul_add_and_cancel (h : n ⊞₂ n' = 0) (hx : Orthogonal2 n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have hb := smul_box_eq_zero h b
  have hxb : Orthogonal2 (b • n) (b • n') x := hx.smul_left2 b
  have hab : Orthogonal2 (b • n) (b • n') (a • n) := ((compatible_self_of_box_eq_zero h).smul a).smul_left2 b
  have first : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [hxb.box_assoc2 hb hab, smul_box_smul_same]
  exact ⟨first, first ▸ (hxb.box hb hab).field_point_ext_of_base_change hb⟩

theorem box_opposite_pairs_compatible {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : Orthogonal2 n n' m)
    (h₂ : Orthogonal2 n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, Orthogonal2 n n' z → Orthogonal2 m m' z → Orthogonal2 (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := box_comm n n' ▸ h
  have hn := compatible_self_of_box_eq_zero h
  obtain ⟨nn, star_dotProduct_self_ne_zero, -⟩ := norm_inner_dist_of_box_eq_zero h
  obtain ⟨mm, hGramWitness, -⟩ := norm_inner_dist_of_box_eq_zero hm
  have k : pairing2 n m + pairing2 n m' = 0 := by rw [← Orthogonal2.inner_box_of_compatible h h₁ h₂, hm, inner_zero_right2]
  have e₁ : pairing2 m n + pairing2 m n' = 0 := h₁
  have e₂ : pairing2 m' n + pairing2 m' n' = 0 := h₂
  have sq : norm2 (m' ⊞₂ n') ^ 2 = norm2 (m ⊞₂ n) ^ 2 := by
    rw [normOf_box_sq, normOf_box_sq, nn, mm]; linarith [inner_comm m' n, inner_comm n m]
  have f1 := Orthogonal2.inner_box_left_of_compatible h h₁ h₂
  have f2 := Orthogonal2.inner_box_left_of_compatible h' h₂.symm (h₁.box h hn).symm
  have hInnerBox := Orthogonal2.inner_box_of_compatible h' h₁.symm hn.symm
  refine ⟨box_eq_zero_of_norm_eq_inner_le (norm_eq_of_sq_eq sq) ?_, ?_⟩
  · linarith [normOf_box_sq m n, inner_comm (m ⊞₂ n) m', inner_comm (m ⊞₂ n) n', inner_comm m' m,
      inner_comm n' n, inner_comm n' m, inner_comm n m, inner_comm n m']
  · intro z hz hz'
    rw [Orthogonal2, Orthogonal2.inner_box_left_of_compatible h h₁ hz, Orthogonal2.inner_box_left_of_compatible h' h₂.symm hz.symm]
    unfold Orthogonal2 at hz hz'
    linarith
end MetricCone

end AuxiliaryTheory
