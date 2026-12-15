/- Reading edition
Defines weighted representations and the determination-at-a-point predicate, then shows
they survive reindexing, restriction, products and extensions, and uses local matching
kernels to bound one exponential quantity by another.
-/

module

public import P.Auxiliary.W.WeightedTensorExponentialBoundsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GaussianLimit
open Flat (halfSupportIntegral)

variable {S : Type} [Fintype S] {μ : S → ℚ} {a b : WeightedTensor} {φ : S → ∀ v, a.X v} {ψ : S → ∀ v, b.X v}

def HasWeightedRepresentation (a : WeightedTensor) (μ : S → ℚ) (φ : S → ∀ v, a.X v) : Prop :=
  ∀ x, a.T x = ∑ s, haveI := Classical.propDecidable (x = φ s); if x = φ s then μ s else 0

def DeterminesAt (a : WeightedTensor) (φ : S → ∀ v, a.X v) (p : EuclideanPlane) {M : Type} (component2 : S → M) : Prop :=
  ∀ s s', (∀ v, a.y v = p → φ s v = φ s' v) → component2 s = component2 s'

theorem HasWeightedRepresentation.exists_preimage_of_ne_zero (h : HasWeightedRepresentation a μ φ) {x} (hx : a.T x ≠ 0) : ∃ s, x = φ s := by
  by_contra! hNonzero
  exact hx <| (h x).trans <| sum_eq_zero fun s _ => ite_eq_right (hNonzero s)

theorem representation_of_injective_support (hφ : Function.Injective φ) (h1 : ∀ s, a.T (φ s) = μ s)
    (h0 : ∀ x, a.T x ≠ 0 → ∃ s, x = φ s) : HasWeightedRepresentation a μ φ := by
  intro x
  by_cases hx : ∃ s, x = φ s
  · obtain ⟨s, rfl⟩ := hx
    rw [h1, sum_eq_single s (fun t _ ht => ite_eq_right fun e => ht (hφ e).symm) (by simp),
      ite_eq_left rfl]
  · rw [sum_eq_zero fun s _ => ite_eq_right fun e => hx ⟨s, e⟩]
    by_contra h2
    exact hx (h0 x h2)

theorem HasWeightedRepresentation.up (h : HasWeightedRepresentation a μ φ) (c : ℝ) : HasWeightedRepresentation (a.up c) μ φ :=
  h

theorem HasWeightedRepresentation.reindex3 {S' : Type} [Fintype S'] (h : HasWeightedRepresentation a μ φ) (e : S' ≃ S) :
    HasWeightedRepresentation a (μ ∘ e) (φ ∘ e) :=
  fun x => (h x).trans (e.sum_comp _).symm

theorem HasWeightedRepresentation.restrict2 {S' : Type} [Fintype S'] (h : HasWeightedRepresentation a μ φ) {f : S' → S}
    (hf : Function.Injective f) (h0 : ∀ s ∉ Set.range f, μ s = 0) : HasWeightedRepresentation a (μ ∘ f) (φ ∘ f) :=
  fun x => (h x).trans
    (Fintype.sum_of_injective f hf _ _ (fun s hs => by simp [h0 s hs]) fun _ => rfl).symm

theorem HasWeightedRepresentation.ex_eq_zero_of_empty [IsEmpty S] (h : HasWeightedRepresentation a μ φ) (F : Flat) (G : ℝ) : a.ex F G = 0 :=
  WeightedTensor.ex_eq_zero_of_eq_zero F G <| funext fun x => by simp [h x]

theorem upper_stack_up (a : WeightedTensor) (c : ℝ) (x) : (a.up c).UpperStack x = a.UpperStack x + c :=
  (add_assoc _ _ _).symm

open Classical in
def localMatchingKernel (a b : WeightedTensor) (φ : S → ∀ v, a.X v) (ψ : S → ∀ v, b.X v) : LocalKernel ℚ a.X b.X a.y b.y where
  Z := (univ.image a.y ∪ univ.image b.y : Finset EuclideanPlane)
  place z := z
  p v := ⟨a.y v, by simp⟩
  p' v := ⟨b.y v, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ s, (∀ v, a.y v = z → x v = φ s v) ∧ ∀ v, b.y v = z → x' v = ψ s v then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun s => and_congr ?_ ?_) rfl rfl
    · exact forall_congr' fun v => forall_congr' fun hWitness => by rw [h v (Subtype.ext hWitness)]
    · exact forall_congr' fun v => forall_congr' fun hWitness => by rw [h' v (Subtype.ext hWitness)]

theorem eq_of_local_matches (hk : ∀ v, DeterminesAt b ψ (a.y v) fun s => φ s v) {x} {s : S}
    (h : ∀ z, (localMatchingKernel a b φ ψ).A z x (ψ s) ≠ 0) : x = φ s := by
  funext v
  have := h ((localMatchingKernel a b φ ψ).p v)
  simp only [localMatchingKernel, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at this
  obtain ⟨t, hx, hψ⟩ := this
  rw [hx v rfl]
  exact hk v t s fun u hu => (hψ u hu).symm

open Classical in
theorem prod_local_matches_eq_indicator (hk : ∀ v, DeterminesAt b ψ (a.y v) fun s => φ s v) (x) (s : S) :
    ∏ z, (localMatchingKernel a b φ ψ).A z x (ψ s) = if x = φ s then 1 else 0 := by
  split_ifs with hxs
  · subst hxs
    exact prod_eq_one fun z _ => ite_eq_left ⟨s, fun _ _ => rfl, fun _ _ => rfl⟩
  · rw [prod_eq_zero_iff]
    by_contra! hNonzero
    exact hxs (eq_of_local_matches hk fun z => hNonzero z (mem_univ z))

theorem HasWeightedRepresentation.commutant_bound_of_pow_sub (ha : HasWeightedRepresentation a μ φ) (hb : HasWeightedRepresentation b μ ψ)
    (hk : ∀ v, DeterminesAt b ψ (a.y v) fun s => φ s v)
    (hw : ∀ s, a.UpperStack (φ s) ≤ b.UpperStack (ψ s)) : a.Reaches b := by
  have hb' : ∀ x, b.T x = _ := hb
  refine WeightedTensor.ForwardStep.commutant_bound_of_pow_sub ⟨localMatchingKernel a b φ ψ, fun x => ?_, fun x x' hx' hA => ?_⟩
  · simp_rw [ha x, hb', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_eq_single (ψ s) (fun x' _ hx' => by rw [ite_eq_right hx', mul_zero]) (by simp),
      ite_eq_left rfl, prod_local_matches_eq_indicator hk]
    split_ifs <;> simp
  · obtain ⟨s, rfl⟩ := hb.exists_preimage_of_ne_zero hx'
    rw [eq_of_local_matches hk hA]
    exact hw s

theorem HasWeightedRepresentation.ex_le (ha : HasWeightedRepresentation a μ φ) (hb : HasWeightedRepresentation b μ ψ)
    (hk : ∀ v, DeterminesAt b ψ (a.y v) fun s => φ s v) {c : ℝ}
    (hw : ∀ s, a.UpperStack (φ s) ≤ b.UpperStack (ψ s) + c) (F : Flat) {G : ℝ} (hG : 0 < G) :
    a.ex F G ≤ Real.exp (c / G) * b.ex F G := by
  rw [← WeightedTensor.ex_up F b c]
  exact (ha.commutant_bound_of_pow_sub (hb.up c) hk fun s => (hw s).trans_eq (upper_stack_up b c _).symm).ex_le F hG

def productEncoding {S' : Type} (a b : WeightedTensor) (φ : S → ∀ v, a.X v) (ψ : S' → ∀ v, b.X v) (s : S × S') :
    ∀ v, (a.mul b).X v :=
  Sum.rec (φ s.1) (ψ s.2)

theorem HasWeightedRepresentation.mul {S' : Type} [Fintype S'] {ν : S' → ℚ} {ψ : S' → ∀ v, b.X v} (ha : HasWeightedRepresentation a μ φ)
    (hb : HasWeightedRepresentation b ν ψ) : HasWeightedRepresentation (a.mul b) (fun s => μ s.1 * ν s.2) (productEncoding a b φ ψ) := by
  intro x
  refine (congrArg₂ (· * ·) (ha _) (hb _)).trans ?_
  rw [sum_mul_sum, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
  have key : x = productEncoding a b φ ψ (s, t) ↔
      (fun v => x (.inl v)) = φ s ∧ (fun v => x (.inr v)) = ψ t :=
    ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => funext <| Sum.rec (congrFun h1) (congrFun h2)⟩
  split_ifs <;> first | rfl | (exfalso; tauto) | simp

theorem constant_configuration_representation {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (M : Type) [Fintype M]
    (y : V → EuclideanPlane) :
    HasWeightedRepresentation (WeightedTensor.scaleParameter M y) (fun _ : M => 1) fun m _ => m := by
  refine representation_of_injective_support (fun m m' h => congrFun h (Classical.arbitrary V))
    (fun m => ite_eq_left fun _ _ => rfl) fun x hx => ?_
  have : ∀ u v, x u = x v := by_contra fun h => hx (ite_eq_right h)
  exact ⟨x (Classical.arbitrary V), funext fun u => this _ _⟩

variable {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q]

open Classical in
def ext (a : WeightedTensor) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (component2 : S → M) (q : Q → EuclideanPlane) : WeightedTensor where
  V := a.V ⊕ Q
  X := Sum.rec a.X fun _ => M
  coordinateInstance := Sum.rec a.coordinateInstance fun _ => inferInstance
  T x := ∑ s, haveI := Classical.propDecidable (x = Sum.rec (φ s) fun _ => component2 s)
    if x = Sum.rec (φ s) (fun _ => component2 s) then μ s else 0
  y := Sum.elim a.y q
  wt := Sum.rec a.wt fun _ _ => 0
  w0 := a.w0

def extensionEncoding (a : WeightedTensor) (μ : S → ℚ) (φ : S → ∀ v, a.X v) (component2 : S → M) (q : Q → EuclideanPlane) (s : S) :
    ∀ v, (ext a μ φ component2 q).X v := Sum.rec (φ s) fun _ => component2 s

theorem extension_representation (component2 : S → M) (q : Q → EuclideanPlane) : HasWeightedRepresentation (ext a μ φ component2 q) μ (extensionEncoding a μ φ component2 q) :=
  fun _ => rfl

theorem upper_stack_extension_encoding (component2 : S → M) (q : Q → EuclideanPlane) (s : S) :
    (ext a μ φ component2 q).UpperStack (extensionEncoding a μ φ component2 q s) = a.UpperStack (φ s) := by
  change ∑ v : a.V ⊕ Q, _ + a.w0 = _
  rw [Fintype.sum_sum_type]
  simp [WeightedTensor.UpperStack, ext, extensionEncoding]

theorem DeterminesAt.ext {p : EuclideanPlane} {N : Type} {l : S → N} (h : DeterminesAt a φ p l) (component2 : S → M)
    (q : Q → EuclideanPlane) :
    DeterminesAt (ext a μ φ component2 q) (extensionEncoding a μ φ component2 q) p l :=
  fun s s' hs => h s s' fun v hWitness => hs (.inl v) hWitness

theorem extension_determines_label (component2 : S → M) (q : Q → EuclideanPlane) (p : Q) :
    DeterminesAt (ext a μ φ component2 q) (extensionEncoding a μ φ component2 q) (q p) component2 :=
  fun _ _ hs => hs (.inr p) rfl

omit [Fintype S] in
theorem determines_coordinate (v : a.V) : DeterminesAt a φ (a.y v) fun s => φ s v :=
  fun _ _ hs => hs v rfl

omit [Fintype S] in
theorem DeterminesAt.mono {p : EuclideanPlane} {N N' : Type} {l : S → N} {l' : S → N'} (h : DeterminesAt a φ p l)
    (hl : ∀ s s', l s = l s' → l' s = l' s') : DeterminesAt a φ p l' :=
  fun s s' hs => hl s s' (h s s' hs)

def copiedCoordinateEncoding (a : WeightedTensor) (φ : S → ∀ v, a.X v) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (s : S) :
    ∀ v, (a.diagonalColorTensor v₀ c q).X v := Sum.rec (φ s) fun _ => c (φ s v₀)

theorem HasWeightedRepresentation.diagonalColorTensor (h : HasWeightedRepresentation a μ φ) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) :
    HasWeightedRepresentation (a.diagonalColorTensor v₀ c q) μ (copiedCoordinateEncoding a φ v₀ c q) := by
  classical
  intro z
  dsimp only [WeightedTensor.diagonalColorTensor]
  split_ifs with hz
  · refine (h _).trans <| sum_congr rfl fun s _ =>
      if_congr ⟨fun e => funext fun v => ?_, fun e => ?_⟩ rfl rfl
    · cases v with
      | inl v => exact congrFun e v
      | inr p => rw [hz p]; exact congrArg c (congrFun e v₀)
    · subst e
      rfl
  · refine (sum_eq_zero fun s _ => ite_eq_right ?_).symm
    rintro rfl
    exact hz fun _ => rfl

omit [Fintype S] in
theorem upper_stack_attach_copies (v₀ : a.V) (c : a.X v₀ → M) (q : Q → EuclideanPlane) (s : S) :
    (a.diagonalColorTensor v₀ c q).UpperStack (copiedCoordinateEncoding a φ v₀ c q s) = a.UpperStack (φ s) := by
  change ∑ v : a.V ⊕ Q, _ + a.w0 = _
  rw [Fintype.sum_sum_type]
  simp [WeightedTensor.UpperStack, WeightedTensor.diagonalColorTensor, copiedCoordinateEncoding]

end AuxiliaryTheory.PlanarValuation.GaussianLimit
