/- Reading edition
Defines frame reductions between circuit families, proves monotonicity, embedding of exact
reductions, transitivity and compatibility with sign-valued factors, and combines them
into an intermediate box bound for layout evaluations.
-/

module
public import P.Auxiliary.L.LayeredLayoutAndWiringsPart2
public import P.Auxiliary.F.FamilySizeWithAdviceClosure
import P.Auxiliary.W.WeightPushforwardAndRankBounds
import P.Auxiliary.A.ArrayTestsAndKernelTransformations

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {ι κ κ' : Type} {T : ℕ}

def FrameReduction [Val] (Frame2 : Frame) (i c : ℕ) (p : BoxBudget) [Fintype ι] (f : (BinaryVector T → ι → F) → LaurentPoly)
    (g : (BinaryVector T → κ → F) → LaurentPoly) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (BinaryVector T → ι ⊕ A → F) → LaurentPoly) (r : (ι ⊕ A → F) → κ → F), card A ≤ p.S ∧
    hasSizeWithAdvice p.s p.α L ∧ (∀ x, norm2 Frame2.D (L x) ≤ 2 ^ (p.cm * 2 ^ T) ∧ VarsInRange 0 (i + p.f670928) (L x)) ∧ (∀ k, DependsOnOneCoord (r · k)) ∧
    ∀ h, kernelApprox Frame2 h i p.f670928 c (fun z (_ _ : Unit) => f z) fun z _ _ => ∑ u : BinaryVector T → A → F,
      L (fun g => Sum.elim (z g) (u g)) * g fun h => r (Sum.elim (z h) (u h))

private lemma depends_on_one_coord_comp {φ : (κ → F) → F} {r : (ι → F) → κ → F} (hφ : DependsOnOneCoord φ) (hr : ∀ k, DependsOnOneCoord (r · k)) :
    DependsOnOneCoord fun x => φ (r x) := by
  obtain ⟨k, ψ, hψ⟩ := hφ
  obtain ⟨i, χ, hχ⟩ := hr k
  exact ⟨i, ψ ∘ χ, fun x => by simp [hψ, hχ]⟩

private lemma sum_aux_norm_le {A : Type} [Fintype A] {D a m : ℕ} (h : card A ≤ a) {w : (BinaryVector T → A → F) → LaurentPoly}
    (hw : ∀ u, norm2 D (w u) ≤ 2 ^ (m * 2 ^ T)) : ∑ u, norm2 D (w u) ≤ 2 ^ ((a + m) * 2 ^ T) := by
  exact (sum_norm_binary_array_le hw).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega)))

private lemma two_pow_mul_two_pow_mono {m m' : ℕ} (h : m ≤ m') : (2 : ℝ) ^ (m * 2 ^ T) ≤ 2 ^ (m' * 2 ^ T) := by
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h)

private lemma kernelApprox.weighted_sum_reindex {Frame2 : Frame} {h i k c m : ℕ} {Z Z' A : Type} [Fintype Z] [Fintype Z'] [Fintype A]
    {Φ Φ' : Z → LaurentPoly} (H : kernelApprox Frame2 h i k (c + m) (fun z (_ _ : Unit) => Φ z) fun z _ _ => Φ' z) (M : Z' → A → LaurentPoly)
    (r : Z' → A → Z) (he : ∀ z y, VarsInRange 0 i (M z y)) (hn : ∀ z, ∑ y, norm2 Frame2.D (M z y) ≤ 2 ^ m) :
    kernelApprox Frame2 h i k c (fun z (_ _ : Unit) => ∑ y, M z y * Φ (r z y)) fun z _ _ => ∑ y, M z y * Φ' (r z y) := by
  exact ((H.weighted_sum_reindex2 (fun z (_ _ : Unit) y => M z y) (fun z _ _ y => r z y) (fun z _ _ y => he z y)
    (fun z _ _ => hn z)).reindex_endpoints (Equiv.punitProd Unit).symm).congr (fun _ _ _ => rfl) fun _ _ _ => rfl

private lemma Box.mono_of_same_span [Val] [Fintype ι] {Frame2 : Frame} {h i : ℕ} {p q : BoxBudget} {f : (BinaryVector T → ι → F) → LaurentPoly}
    (H : Box Frame2 h i p f) (h0 : p.f670928 = q.f670928) (e : p.Le q) : Box Frame2 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hR⟩ := H
  obtain ⟨e1, e2, hExpEqPow2, hPenaltyBound, hLeBound3⟩ := e
  refine ⟨S, inferInstance, B, hS.trans hLeBound3, hasFamilySizeWithAdvice.mono hB hExpEqPow2 hPenaltyBound fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (two_pow_mul_two_pow_mono e2), h0 ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← h0]
  exact hR c (le_trans (by have := Nat.mul_le_mul_right (2 ^ T) e2; omega) hc)

section
variable [V : Val] [Fintype ι] [Fintype κ] [Fintype κ'] {Frame2 : Frame} {i c c' s α a : ℕ} {p q : BoxBudget}
  {f : (BinaryVector T → ι → F) → LaurentPoly} {g : (BinaryVector T → κ → F) → LaurentPoly} {k : (BinaryVector T → κ' → F) → LaurentPoly}
lemma FrameReduction.mono (H : FrameReduction Frame2 i c p f g) (hc : c' ≤ c) (h0 : p.f670928 = q.f670928) (h : p.Le q) : FrameReduction Frame2 i c' q f g := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨e1, e2, hExpEqPow2, hPenaltyBound, hLeBound3⟩ := h
  refine ⟨A, inferInstance, L, r, hA.trans hLeBound3, hasFamilySizeWithAdvice.mono hL hExpEqPow2 hPenaltyBound fun _ _ => rfl,
    fun x => ⟨(hn x).1.trans (two_pow_mul_two_pow_mono e2), h0 ▸ (hn x).2⟩, hr, fun h => ?_⟩
  rw [← h0]
  exact (hR h).mono hc

lemma FrameReduction.of_dist_le2 (H : ExactReduction s α a f g) : FrameReduction Frame2 i c ⟨0, 0, s, α, a⟩ f g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, inferInstance, L, r, hA, hasFamilySizeWithAdvice.of_trivial_valuation hL, fun x => ⟨by simpa using (hs x).norm_from_zero_le, (hs x).f670928⟩, hr,
    fun h => (kernelApprox.refl2 _).congr (fun z _ _ => e z) fun _ _ _ => rfl⟩

lemma FrameReduction.trans (H : FrameReduction Frame2 i c p f g) (H' : FrameReduction Frame2 (i + p.f670928) (c + (p.S + p.cm) * 2 ^ T) q g k) :
    FrameReduction Frame2 i c (p + q) f k := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hn', hr', hR'⟩ := H'
  let f1 : (ι ⊕ (A ⊕ A') → F) → ι ⊕ A → F := fun y => Sum.elim (fun j => y (.inl j)) fun a => y (.inr (.inl a))
  let f2 : (ι ⊕ (A ⊕ A') → F) → κ ⊕ A' → F := fun y => Sum.elim (r (f1 y)) fun a => y (.inr (.inr a))
  have l1 : ∀ j, DependsOnOneCoord (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have routing_lower_bound : ∀ j, DependsOnOneCoord (f2 · j) := by
    rintro (j | a)
    exacts [depends_on_one_coord_comp (hr j) l1, ⟨_, id, fun _ => rfl⟩]
  refine ⟨A ⊕ A', inferInstance, fun x => L (fun g => f1 (x g)) * L' (fun g => f2 (x g)), fun y => r' (f2 y),
    ?_, (hL.comp f1 l1).mul (hL'.comp f2 routing_lower_bound), fun x => ⟨?_, ?_⟩, fun j => depends_on_one_coord_comp (hr' j) routing_lower_bound, fun h => ?_⟩
  · simp only [Fintype.card_sum]
    exact Nat.add_le_add hA hA'
  · have := norm_mul_le_pow_add (hn fun g => f1 (x g)).1 (hn' fun g => f2 (x g)).1
    rwa [← add_mul] at this
  · exact ((hn _).2.mono le_rfl (by change i + p.f670928 ≤ i + (p.f670928 + q.f670928); omega)).mul
      ((hn' _).2.mono le_rfl (by change i + p.f670928 + q.f670928 ≤ i + (p.f670928 + q.f670928); omega))
  · have H2 := kernelApprox.weighted_sum_reindex (hR' h) (fun (z : BinaryVector T → ι → F) (u : BinaryVector T → A → F) => L fun g => Sum.elim (z g) (u g))
      (fun (z : BinaryVector T → ι → F) (u : BinaryVector T → A → F) g => r (Sum.elim (z g) (u g))) (fun z u => (hn _).2) fun z => sum_aux_norm_le hA fun u => (hn _).1
    refine ((hR h).trans H2).congr (fun _ _ _ => rfl) fun z _ _ => ?_
    rw [sum_assignments_sum_type]
    simp only [Finset.mul_sum, mul_assoc]
    rfl

lemma FrameReduction.both (H : FrameReduction Frame2 i c p f g) (hk : ∀ x, IsSign (k x)) : FrameReduction Frame2 i c p (both k f) (both k g) := by
  obtain ⟨A, _, L, r, hA, hL, hn, hr, hR⟩ := H
  let f1 : ((κ' ⊕ ι) ⊕ A → F) → ι ⊕ A → F := fun y => Sum.elim (fun j => y (.inl (.inr j))) fun a => y (.inr a)
  have l1 : ∀ j, DependsOnOneCoord (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have routing_lower_bound : ∀ j, DependsOnOneCoord fun y : (κ' ⊕ ι) ⊕ A → F => Sum.elim (fun j => y (.inl (.inl j))) (r (f1 y)) j := by
    rintro (j | j)
    exacts [⟨_, id, fun _ => rfl⟩, depends_on_one_coord_comp (hr j) l1]
  refine ⟨A, inferInstance, fun x => L fun g => f1 (x g),
    fun y => Sum.elim (fun j => y (.inl (.inl j))) (r (f1 y)), hA, hL.comp f1 l1, fun x => hn _, routing_lower_bound, fun h => ?_⟩
  refine (kernelApprox.weighted_sum_reindex (m := 0) (hR h) (fun (z : BinaryVector T → κ' ⊕ ι → F) (_ : Unit) => k fun g j => z g (.inl j))
    (fun z _ g j => z g (.inr j)) (fun _ _ => (hk _).f670928) fun _ => ?_).congr (fun z _ _ => ?_) fun z _ _ => ?_
  · simpa using (hk _).norm_from_zero_le
  · rw [Fintype.sum_unique]
    rfl
  · simp only [Fintype.sum_unique, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
end

lemma reduce_to_global_consistency (𝓛 : LayeredLayout) (Φ : (BinaryVector 𝓛.T → 𝓛.BlockIndex × 𝓛.GateInput → F) → LaurentPoly) :
    ExactReduction (card 𝓛.BlockIndex * card 𝓛.BoxRow * 2 ^ (𝓛.l + 1)) 0 (card 𝓛.BlockIndex * card 𝓛.BoxRow * 2 ^ (𝓛.l + 1)) (𝓛.leadingCoefficientSpace Φ)
      (both (globalFlaggedConsistency (J := 𝓛.PortIndex) (CodeBit := 𝓛.CodeBit) (Kv := BinaryVector (𝓛.l + 1))) Φ) := by
  let _ : Val := Val.empty2
  let P : (𝓛.LayerInputIndex ⊕ (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F) → Prop :=
    fun z => ∀ s j, z (.inl (.inl (.inr (.inl s, .inl true)))) = 0 → z (.inr (s, j)) = 0
  have hP : hasSizeBound (card 𝓛.BlockIndex * card 𝓛.BoxRow * 2 ^ (𝓛.l + 1)) fun z => indicator2 (P z) := by
    refine of_size_le (indicator_forall fun s => indicator_forall fun j => atom_relation
      (f := fun z : 𝓛.LayerInputIndex ⊕ (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F => z (.inl (.inl (.inr (.inl s, .inl true)))))
      (g := fun z : 𝓛.LayerInputIndex ⊕ (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F => z (.inr (s, j)))
      (k := fun z : 𝓛.LayerInputIndex ⊕ (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F => z (.inr (s, j))) ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩
      ⟨_, id, fun _ => rfl⟩ fun a b _ => a = 0 → b = 0) (le_of_eq ?_)
    simp [Fintype.card_prod, ZMod.card, mul_assoc]
  let r : (𝓛.LayerInputIndex ⊕ (𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1) → F) →
      (𝓛.PortIndex × ((Bool ⊕ 𝓛.CodeBit) ⊕ BinaryVector (𝓛.l + 1))) ⊕ 𝓛.BlockIndex × 𝓛.GateInput → F := fun y =>
    Sum.elim (fun p => p.2.elim (fun k => y (.inl (.inl (.inr (p.1, k))))) (𝓛.portValue (fun c => y (.inl c)) (fun a => y (.inr a)) p.1))
      fun p => p.2.elim (fun k => y (.inl (.inl (.inl (p.1, k))))) fun s => y (.inr ((p.1, s.1), s.2))
  have hr : ∀ k, DependsOnOneCoord (r · k) := by
    rintro (⟨i, k | j⟩ | ⟨w, k | s⟩)
    · exact ⟨_, id, fun _ => rfl⟩
    · rcases i with s | p | u <;> exact ⟨_, id, fun _ => rfl⟩
    · exact ⟨_, id, fun _ => rfl⟩
    · exact ⟨_, id, fun _ => rfl⟩
  refine ⟨(𝓛.BlockIndex × 𝓛.BoxRow) × BinaryVector (𝓛.l + 1), inferInstance, fun x => ∏ g, indicator2 (P (x g)), r, le_of_eq ?_, hasFamilySizeWithAdvice.compare_of_coordinate_dependence hP,
    fun x => IsSign.abelianProd fun _ => IsSign.indicator2 _, hr, fun x => ?_⟩
  · simp [Fintype.card_prod, ZMod.card]
  simp only [prod_boolIndicator]
  exact Finset.sum_congr rfl fun u _ => rfl

def IntermediateBoxBound [Val] (Frame2 : Frame) (𝓛 : LayeredLayout) (E : (𝓛.GateInput → F) → LaurentPoly) (h i₁ k₁ c m i₂ r : ℕ) (p : BoxBudget) : Prop :=
  ∃ mid : (BinaryVector 𝓛.T → 𝓛.LayerInputIndex → F) → LaurentPoly,
    kernelApprox Frame2 h i₁ k₁ c (fun z (_ _ : Unit) => 𝓛.leadingCoefficientSpace (prodGates E) z) (fun z _ _ => mid z) ∧
    (∀ x, norm2 Frame2.D (mid x) ≤ 2 ^ (m * 2 ^ 𝓛.T) ∧ VarsInRange 0 (i₁ + k₁) (mid x)) ∧
    ∀ i, i₂ ≤ i → i + p.f670928 ≤ r → Box Frame2 h i p mid

theorem intermediate_box_of_reduction [Val] {Frame2 : Frame} {𝓛 : LayeredLayout} {E : (𝓛.GateInput → F) → LaurentPoly} [Fintype κ] {g : (BinaryVector 𝓛.T → κ → F) → LaurentPoly}
    {h i₁ c i₂ r : ℕ} {p q : BoxBudget} (H : FrameReduction Frame2 i₁ c p (𝓛.leadingCoefficientSpace (prodGates E)) g) (hg : ∀ x, IsSign (g x))
    (hi : i₁ + p.f670928 ≤ i₂) (B : ∀ i, i₂ ≤ i → i + q.f670928 ≤ r → Box Frame2 h i q g) :
    IntermediateBoxBound Frame2 𝓛 E h i₁ p.f670928 c (p.S + p.cm) i₂ r (q + ⟨0, p.S + p.cm, p.s + p.S, p.α, 0⟩) := by
  obtain ⟨A, _, L, r', hA, hL, hn, hr, hR⟩ := H
  let mid : (BinaryVector 𝓛.T → 𝓛.LayerInputIndex → F) → LaurentPoly :=
    fun z => ∑ u : BinaryVector 𝓛.T → A → F, L (fun g => Sum.elim (z g) (u g)) * g fun h => r' (Sum.elim (z h) (u h))
  refine ⟨mid, hR h, fun x => ⟨?_, VarsInRange.sum2 fun u _ => (hn _).2.mul (hg _).f670928⟩, fun i hi2 hir => ?_⟩
  · calc _ ≤ _ := norm_sum_le2 _ _
      _ ≤ _ := Finset.sum_le_sum fun u _ => norm_mul_le2.trans (mul_le_of_le_one_right (normOf_nonneg _ _) (hg _).norm_from_zero_le)
      _ ≤ _ := sum_aux_norm_le hA fun u => (hn _).1
  let f1 : ((𝓛.LayerInputIndex ⊕ Bool × Empty) ⊕ A → F) → 𝓛.LayerInputIndex ⊕ A → F :=
    fun y => Sum.elim (fun j => y (.inl (.inl j))) fun a => y (.inr a)
  have l1 : ∀ j, DependsOnOneCoord (f1 · j) := by rintro (j | a) <;> exact ⟨_, id, fun _ => rfl⟩
  have := Box.of_auxiliary_sum (f := mid) (S := Empty) (e := 0) (m := p.cm) (fun x => L fun g => f1 (x g)) (fun y => r' (f1 y))
    (fun j => depends_on_one_coord_comp (hr j) l1) (hL.comp f1 l1)
    (fun x => ⟨(hn _).1, (hn _).2.mono le_rfl (by omega)⟩) (fun c' _ => (kernelApprox.refl2 _).congr (fun z a b => by
      rw [Subsingleton.elim a b, bool_indicator_of_true rfl, mul_one]; rfl) fun _ _ _ => rfl) (B i hi2 (le_trans (by show i + q.f670928 ≤ i + (q.f670928 + 0); omega) hir))
  refine Box.mono_of_same_span this (by show 0 + q.f670928 = q.f670928 + 0; omega) ?_
  show 0 + q.f670928 ≤ q.f670928 + 0 ∧ p.cm + card A + q.cm ≤ q.cm + (p.S + p.cm) ∧ p.s + card A + q.s ≤ q.s + (p.s + p.S) ∧
    p.α + q.α ≤ q.α + p.α ∧ card Empty + q.S ≤ q.S + 0
  simp only [Fintype.card_empty]
  omega

lemma product_reduction_zero_cost {Q GateInput : Type} [Fintype Q] {t : ℕ} (E : (GateInput → F) → LaurentPoly) :
    ExactReduction 0 0 0 (prodGates (T := T) (J := Q × BinaryVector t) E)
      (prodGates (J := Q) fun x : BinaryVector t × GateInput → F => ∏ g, E fun k => x (g, k)) := by
  have hr : ∀ j : Q × BinaryVector t × GateInput, DependsOnOneCoord fun y : (Q × BinaryVector t) × GateInput → F => y ((j.1, j.2.1), j.2.2) :=
    fun j => ⟨_, id, fun _ => rfl⟩
  convert ExactReduction.comp (T := T) (g := prodGates (J := Q) fun x : BinaryVector t × GateInput → F => ∏ g, E fun k => x (g, k))
    (fun y j => y ((j.1, j.2.1), j.2.2)) hr using 1
  funext x
  simp only [prodGates, Fintype.prod_prod_type]

end
end AuxiliaryTheory.SignedSumProduct
