/- Reading edition
Proves the valuation of a family equals the support integral of its range, and bounds a
position-indexed functional under range inclusion, added points, bounded ambient sets, and
pointwise displacement at most δ.
-/

module

public import P.Auxiliary.G.GradedValuationBasicApiPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorPowers
variable {B A A' : Type} [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype A']
  [DecidableEq A'] {R : Set EuclideanPlane} {G : ℝ} {F : Flat} {ψ : GradedValuation R B G}

theorem g_eq_halfSupport (F : Flat) (y : A → EuclideanPlane) : F.g y = halfSupportIntegral2 (Set.range y) := by
  cases isEmpty_or_nonempty A
  · rw [TensorValuation.g, F.preservesRelation2 _ y isEmptyElim, zero_div, ← halfSupport_eq_halfPerimeter,
      Subsingleton.elim y fun _ => 0, halfSupport_const]
  · rw [F.g_eq_half_support_integral, halfSupport_eq_halfPerimeter]

theorem I_mono_range (ψ : GradedValuation R B G) (b : B) {pos : A → R} {pos' : A' → R}
    (h : Set.range pos ⊆ Set.range pos') :
    ψ.I b pos ≤ ψ.I b pos' := by
  obtain ⟨f, rfl⟩ := Set.range_subset_range_iff_exists_comp.1 h
  exact ψ.nodeCost_comp_le b pos' f

section
variable (hG : 0 < G) (h : ψ.ExtendsTensorValuation F.toTensorValuation Subtype.val id)
include hG h

private theorem I_insert_le [Nonempty A] (b : B) (pos : A → R) (q : R) {pos' : A' → R}
    (hp : Set.range pos' ⊆ insert q (Set.range pos)) :
    ψ.I b pos' ≤ ψ.I b pos +
      (halfSupportIntegral2 (Subtype.val '' insert q (Set.range pos)) - halfSupportIntegral2 (Subtype.val '' Set.range pos)) := by
  have e : Set.range (fun o : Option A => o.elim q pos) = insert q (Set.range pos) :=
    Option.range_eq _
  have h1 := ψ.nodeCost_option_le hG (F := F.toTensorValuation.comap2 Subtype.val) (fun T y => h T y) b pos q
  simp only [TensorValuation.comap_g, g_eq_halfSupport, Set.range_comp, e] at h1
  linarith [I_mono_range ψ b (pos' := fun o : Option A => o.elim q pos) (e ▸ hp)]

private theorem I_le_add_of_subset_union [Nonempty A'] (b : B) (pos' : A' → R) (Z : Finset R) :
    ∀ (A : Type) [Fintype A] [DecidableEq A] (pos : A → R), Set.range pos ⊆ Set.range pos' ∪ Z →
      ψ.I b pos ≤ ψ.I b pos' +
        (halfSupportIntegral2 (Subtype.val '' (Set.range pos' ∪ Z)) - halfSupportIntegral2 (Subtype.val '' Set.range pos')) := by
  classical
  induction Z using Finset.induction_on with
  | empty =>
    intro A _ _ pos hp
    simpa using I_mono_range ψ b (pos' := pos') (hp.trans (by simp))
  | insert q Z _ ih =>
    intro A _ _ pos hp
    rw [Finset.coe_insert, Set.union_insert] at hp ⊢
    have e0 : Set.range (Sum.elim pos' (Subtype.val : Z → R)) = Set.range pos' ∪ ↑Z := by
      simp [Set.Sum.elim_range]
    have h2 := I_insert_le hG h b (Sum.elim pos' (Subtype.val : Z → R)) q (pos' := pos) (e0 ▸ hp)
    rw [e0] at h2
    linarith [ih _ _ e0.le]

theorem I_le_width_add_excess [Nonempty A'] (b : B) {K : Set EuclideanPlane} (hK : Bornology.IsBounded K)
    (pos : A → R) (hp : ∀ a, (pos a : EuclideanPlane) ∈ K) (pos' : A' → R) (hp' : ∀ a, (pos' a : EuclideanPlane) ∈ K) :
    ψ.I b pos ≤ halfSupportIntegral2 K + (ψ.I b pos' - halfSupportIntegral2 (Set.range (Subtype.val ∘ pos'))) := by
  classical
  have h2 : halfSupportIntegral2 (Subtype.val '' (Set.range pos' ∪ ↑(univ.image pos))) ≤ halfSupportIntegral2 K :=
    halfPerimeter_mono (Set.image_subset_iff.2 (Set.union_subset (Set.range_subset_iff.2 hp')
      fun x hx => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx; exact hp a)) hK
  rw [Set.range_comp]
  linarith [I_le_add_of_subset_union hG h b pos' (univ.image pos) A pos
    fun x hx => Or.inr (by simpa using hx)]

theorem I_le_add_card_mul_dist (b : B) (pos pos' : A → R) {δ : ℝ}
    (hd : ∀ a, dist (pos a : EuclideanPlane) (pos' a) ≤ δ) :
    ψ.I b pos ≤ ψ.I b pos' + Fintype.card A * δ := by
  have h1 := ψ.nodeCost_le_add_sum_dist hG (F := F.toTensorValuation.comap2 Subtype.val) (fun T y => h T y) b pos' pos
  simp [F.distEq] at h1
  have h2 := Finset.sum_le_card_nsmul univ (fun a => dist (pos' a : EuclideanPlane) (pos a)) δ
    fun a _ => by rw [dist_comm]; exact hd a
  simp at h2
  linarith
end

end AuxiliaryTheory.PlanarValuation.TensorPowers
