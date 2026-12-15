/- Reading edition
Studies points of a cone representing a linear functional through the Gram pairing
together with an opposite point, proving closure under sums, scaling, finite sums and
uniqueness.
-/

module

public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {P : Set X} {x y z u u' : X}
  {φ ψ : X → ℝ}

omit [CompleteCATZeroSpace X] in
theorem eq_of_inner_eq_on_set (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, pairing2 z x = pairing2 z y) : x = y := by
  refine dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ?_)
  linarith [h x hx, h y hy, dist_sq_eq_norm_sq_sub_inner x y, inner_self x, inner_self y, inner_comm x y]

private theorem list_foldr_box_rel {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {u : σ → X} {c : σ → A} :
    ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum
  | [], _ => zero
  | a :: l, h => add _ _ _ _ (h a (by simp)) (list_foldr_box_rel zero add l fun i hi => h i (by simp [hi]))

theorem relation_finset_box_sum {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (coneSum s u) (∑ i ∈ s, c i) := by
  simpa only [coneSum, Finset.sum_map_toList] using
    list_foldr_box_rel zero add s.toList fun i hi => h i (Finset.mem_toList.mp hi)

theorem map_barycenter_of_isometry_on {Y : Type} [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] {K : Set X} (hK : ClosedConvexSet K)
    {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (prefixBarycenter u N) = prefixBarycenter (fun i => f (u i)) N := by
  have : CompleteCATZeroSpace K := hK.filtration_box_structure
  have : Nonempty K := ⟨⟨u 0, hu 0⟩⟩
  have : Nonempty Y := ⟨f (u 0)⟩
  have h0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have hWitness := isometry_barycenter _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have hi : Isometry fun p : K => f p := Isometry.of_dist_eq fun p q => hf p p.2 q q.2
  exact (congrArg f hWitness.symm).trans (isometry_barycenter _ _ _ h0 h1 hi)

structure RepresentsWithOpposite (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  inner_eq_integral_mul : ∀ z ∈ P, pairing2 z x = φ z
  of_equiv2 : ∃ x' ∈ P, ∀ z ∈ P, pairing2 z x' = -φ z

namespace RepresentsWithOpposite
theorem exists_opposite_orthogonal_on (h : RepresentsWithOpposite P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, MetricCone.Orthogonal2 x x' z := by
  obtain ⟨x', hx', e'⟩ := h.of_equiv2
  have h1 := h.inner_eq_integral_mul x h.mem
  have h2 := e' x h.mem
  refine ⟨x', box_eq_zero_of_norm_eq_inner_le ((pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).mp ?_)
    (by linarith [inner_self x]), fun z hz => ?_⟩
  · linarith [inner_self x, inner_self x', h.inner_eq_integral_mul x' hx', e' x' hx', inner_comm x x']
  simp [MetricCone.Orthogonal2, h.inner_eq_integral_mul z hz, e' z hz]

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
  let ⟨x', hx', e'⟩ := h.of_equiv2
  ⟨h.mem, fun z hz => (h.inner_eq_integral_mul z hz).trans (e z hz), x', hx', fun z hz => by
    rw [e' z hz, e z hz]⟩

omit [CompleteCATZeroSpace X] in
theorem unique2 (h : RepresentsWithOpposite P x φ) (h' : RepresentsWithOpposite P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  eq_of_inner_eq_on_set h.mem h'.mem fun z hz => by rw [h.inner_eq_integral_mul z hz, h'.inner_eq_integral_mul z hz, e z hz]

theorem inner_box_left_of_compatible (h : RepresentsWithOpposite P x φ) (hu : u ∈ P) (hz : z ∈ P) :
    pairing2 z (u ⊞₂ x) = pairing2 z u + pairing2 z x :=
  let ⟨_, ho, hp⟩ := h.exists_opposite_orthogonal_on
  (hp u hu).inner_box_left_of_compatible ho (hp z hz)

theorem box_assoc2 (h : RepresentsWithOpposite P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, ho, hp⟩ := h.exists_opposite_orthogonal_on
  (hp u hu).box_assoc2 ho (hp u' hu')

theorem barycenter_box_right (h : RepresentsWithOpposite P x φ) {v : ℕ → X} (hWitness : ∀ i, v i ∈ P) (N : ℕ) :
    prefixBarycenter v N ⊞₂ x = prefixBarycenter (fun i => v i ⊞₂ x) N :=
  let ⟨_, ho, hp⟩ := h.exists_opposite_orthogonal_on
  map_barycenter_of_isometry_on (isClosedCone_compatible ho) (f := (· ⊞₂ x)) (fun _ ha _ hb => Orthogonal2.dist_box_eq_of_compatible ho ha hb)
    (fun i => hp _ (hWitness i)) N

variable (hP : IsBoxCone P)
include hP
theorem topPath : RepresentsWithOpposite P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => inner_zero_right2 z, 0, hP.zero, fun z _ => by simp⟩

theorem smul (h : RepresentsWithOpposite P x φ) (c : ℝ≥0) : RepresentsWithOpposite P (c • x) fun z => c * φ z :=
  let ⟨x', hx', e'⟩ := h.of_equiv2
  ⟨hP.smul c x h.mem, fun z hz => by rw [inner_smul_right2, h.inner_eq_integral_mul z hz], c • x',
    hP.smul c x' hx', fun z hz => by rw [inner_smul_right2, e' z hz, mul_neg]⟩

theorem box (h : RepresentsWithOpposite P x φ) (h' : RepresentsWithOpposite P y ψ) : RepresentsWithOpposite P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.of_equiv2
  obtain ⟨y', hy', e'⟩ := h'.of_equiv2
  have g' : RepresentsWithOpposite P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.inner_eq_integral_mul z hz, neg_neg]⟩
  refine ⟨hP.box x h.mem y h'.mem, fun z hz => ?_, x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => ?_⟩
  · rw [h'.inner_box_left_of_compatible h.mem hz, h.inner_eq_integral_mul z hz, h'.inner_eq_integral_mul z hz]
  · rw [g'.inner_box_left_of_compatible hx' hz, e z hz, e' z hz, neg_add]

theorem coneSum {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ}
    (h : ∀ i ∈ s, RepresentsWithOpposite P (v i) (χ i)) : RepresentsWithOpposite P (coneSum s v) fun z => ∑ i ∈ s, χ i z :=
  (relation_finset_box_sum (r := fun x (φ : X → ℝ) => RepresentsWithOpposite P x φ) (RepresentsWithOpposite.topPath hP)
    (fun _ _ _ _ a b => RepresentsWithOpposite.box hP a b) h).congr fun z _ => Finset.sum_apply z s χ

theorem level2 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, MetricCone.Orthogonal2 n n' z) (α : ℝ) :
    RepresentsWithOpposite P (level2 n n' α) fun z => α * pairing2 z n := by
  refine (RepresentsWithOpposite.box hP (RepresentsWithOpposite.smul hP (represents_inner_of_orthogonal hn hn' h) α.toNNReal)
    (RepresentsWithOpposite.smul hP (represents_neg_inner_of_orthogonal hn hn' h) (-α).toNNReal)).congr fun z _ => ?_
  simp only [Real.coe_toNNReal']
  linear_combination pairing2 z n * max_zero_sub_max_neg_zero_eq_self α

theorem box_translation_interchange (h : RepresentsWithOpposite P x φ) (h' : RepresentsWithOpposite P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.box_assoc2 (hP.box u hu x h.mem) hu', box_comm (u ⊞₂ x) u', ← h.box_assoc2 hu' hu, box_comm u' u,
    h'.box_assoc2 (hP.box u hu u' hu') h.mem]
end RepresentsWithOpposite

end AuxiliaryTheory.PrimeCoordinates
