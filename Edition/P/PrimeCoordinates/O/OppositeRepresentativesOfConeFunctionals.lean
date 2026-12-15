/- Reading edition
Characterizes points representing a function by inner products together with an opposite
representative, proves uniqueness, and establishes compatibility with cone sums, scaling
and barycenters.
-/

module

public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebra

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {P : Set X} {x y z u u' : X} {φ ψ : X → ℝ}

omit [CompleteCATZeroSpace X] in
theorem eq_of_inner_eq_on_set (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, pairing2 z x = pairing2 z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, h x hx, ← h y hy, inner_comm y x]
  ring

theorem relation_finset_box_sum {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (coneSum s u) (∑ i ∈ s, c i) := by
  have list : ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum := by
    intro l
    induction l with
    | nil => exact fun _ => zero
    | cons a l ih =>
      exact fun hl => add _ _ _ _ (hl a List.mem_cons_self) (ih fun i hi => hl i (List.mem_cons_of_mem a hi))
  rw [← Finset.sum_map_toList]
  exact list _ fun i hi => h i (Finset.mem_toList.1 hi)

theorem map_barycenter_of_isometry_on {Y : Type} [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] {K : Set X} (hK : ClosedConvexSet K) {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (prefixBarycenter u N) = prefixBarycenter (fun i => f (u i)) N := by
  have := hK.filtration_box_structure
  have : Nonempty K := hK.ne.to_subtype
  have h0 : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  have iso : Isometry fun x : K => f x := Isometry.of_dist_eq fun x y => hf x x.2 y y.2
  have e₁ := isometry_barycenter _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have e₂ := isometry_barycenter _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 iso
  rw [prefixBarycenter, prefixBarycenter, ← e₂, e₁]

structure RepresentsWithOpposite (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  inner_eq_integral_mul : ∀ z ∈ P, pairing2 z x = φ z
  of_equiv2 : ∃ x' ∈ P, ∀ z ∈ P, pairing2 z x' = -φ z

namespace RepresentsWithOpposite
theorem exists_opposite_orthogonal_on (h : RepresentsWithOpposite P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, MetricCone.Orthogonal2 x x' z := by
  obtain ⟨x', hx', e⟩ := h.of_equiv2
  have cross : pairing2 x x' = -norm2 x ^ 2 := by rw [e x h.mem, ← h.inner_eq_integral_mul x h.mem, inner_self]
  have sq : norm2 x' ^ 2 = norm2 x ^ 2 := by
    rw [← inner_self, e x' hx', ← h.inner_eq_integral_mul x' hx', inner_comm, cross, neg_neg]
  exact ⟨x', box_eq_zero_of_norm_eq_inner_le ((sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 sq) cross.le,
    fun z hz => by rw [MetricCone.Orthogonal2, h.inner_eq_integral_mul z hz, e z hz, add_neg_cancel]⟩

omit [CompleteCATZeroSpace X] in
theorem represents_inner_of_orthogonal {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, MetricCone.Orthogonal2 n n' z) :
    RepresentsWithOpposite P n fun z => pairing2 z n :=
  ⟨hn, fun _ _ => rfl, n', hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz)⟩

omit [CompleteCATZeroSpace X] in
theorem represents_neg_inner_of_orthogonal {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, MetricCone.Orthogonal2 n n' z) :
    RepresentsWithOpposite P n' fun z => -pairing2 z n :=
  ⟨hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz), n, hn, fun _ _ => (neg_neg _).symm⟩

omit [CompleteCATZeroSpace X] in
theorem congr (h : RepresentsWithOpposite P x φ) (e : ∀ z ∈ P, φ z = ψ z) : RepresentsWithOpposite P x ψ :=
  ⟨h.mem, fun z hz => (h.inner_eq_integral_mul z hz).trans (e z hz),
    h.of_equiv2.imp fun _ hx' => ⟨hx'.1, fun z hz => by rw [hx'.2 z hz, e z hz]⟩⟩

omit [CompleteCATZeroSpace X] in
theorem unique2 (h : RepresentsWithOpposite P x φ) (h' : RepresentsWithOpposite P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  eq_of_inner_eq_on_set h.mem h'.mem fun z hz => by rw [h.inner_eq_integral_mul z hz, h'.inner_eq_integral_mul z hz, e z hz]

theorem inner_box_left_of_compatible (h : RepresentsWithOpposite P x φ) (hu : u ∈ P) (hz : z ∈ P) : pairing2 z (u ⊞₂ x) = pairing2 z u + pairing2 z x :=
  let ⟨_, o, k⟩ := h.exists_opposite_orthogonal_on
  MetricCone.Orthogonal2.inner_box_left_of_compatible o (k u hu) (k z hz)

theorem box_assoc2 (h : RepresentsWithOpposite P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, o, k⟩ := h.exists_opposite_orthogonal_on
  MetricCone.Orthogonal2.box_assoc2 o (k u hu) (k u' hu')

theorem barycenter_box_right (h : RepresentsWithOpposite P x φ) {v : ℕ → X} (hWitness : ∀ i, v i ∈ P) (N : ℕ) :
    prefixBarycenter v N ⊞₂ x = prefixBarycenter (fun i => v i ⊞₂ x) N :=
  let ⟨_, o, k⟩ := h.exists_opposite_orthogonal_on
  map_barycenter_of_isometry_on (f := (· ⊞₂ x)) (isClosedCone_compatible o) (fun _ ha _ hb => MetricCone.Orthogonal2.dist_box_eq_of_compatible o ha hb) (fun i => k _ (hWitness i)) N

variable (hP : IsBoxCone P)
include hP
theorem topPath : RepresentsWithOpposite P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => inner_zero_right2 z, 0, hP.zero, fun z _ => by rw [inner_zero_right2, neg_zero]⟩

theorem smul (h : RepresentsWithOpposite P x φ) (c : ℝ≥0) : RepresentsWithOpposite P (c • x) fun z => c * φ z := by
  obtain ⟨x', hx', e⟩ := h.of_equiv2
  exact ⟨hP.smul c x h.mem, fun z hz => by rw [inner_smul_right2, h.inner_eq_integral_mul z hz], c • x', hP.smul c x' hx',
    fun z hz => by rw [inner_smul_right2, e z hz, mul_neg]⟩

theorem box (h : RepresentsWithOpposite P x φ) (h' : RepresentsWithOpposite P y ψ) : RepresentsWithOpposite P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.of_equiv2
  obtain ⟨y', hy', e'⟩ := h'.of_equiv2
  have hNegPsi : RepresentsWithOpposite P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.inner_eq_integral_mul z hz, neg_neg]⟩
  exact ⟨hP.box x h.mem y h'.mem, fun z hz => by rw [h'.inner_box_left_of_compatible h.mem hz, h.inner_eq_integral_mul z hz, h'.inner_eq_integral_mul z hz],
    x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => by rw [hNegPsi.inner_box_left_of_compatible hx' hz, e z hz, e' z hz, neg_add]⟩

theorem coneSum {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ} (h : ∀ i ∈ s, RepresentsWithOpposite P (v i) (χ i)) :
    RepresentsWithOpposite P (coneSum s v) fun z => ∑ i ∈ s, χ i z :=
  (relation_finset_box_sum (r := RepresentsWithOpposite P) (topPath hP) (fun _ _ _ _ => box hP) h).congr fun z _ => Finset.sum_apply z s χ

theorem level2 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, MetricCone.Orthogonal2 n n' z) (α : ℝ) :
    RepresentsWithOpposite P (level2 n n' α) fun z => α * pairing2 z n := by
  refine (((represents_inner_of_orthogonal hn hn' h).smul hP _).box hP ((represents_neg_inner_of_orthogonal hn hn' h).smul hP _)).congr fun z _ => ?_
  rw [Real.coe_toNNReal', Real.coe_toNNReal', mul_neg, ← sub_eq_add_neg, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]

theorem box_translation_interchange (h : RepresentsWithOpposite P x φ) (h' : RepresentsWithOpposite P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.box_assoc2 (hP.box u hu x h.mem) hu', box_comm (u ⊞₂ x) u', ← h.box_assoc2 hu' hu, box_comm u' u,
    h'.box_assoc2 (hP.box u hu u' hu') h.mem]
end RepresentsWithOpposite

end AuxiliaryTheory.PrimeCoordinates
