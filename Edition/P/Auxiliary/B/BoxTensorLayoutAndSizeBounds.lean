/- Reading edition
Defines the index layouts, coordinate assignments, validity predicate and box tensor
summing over local witnesses, then bounds its circuit size and the norm growth of related
sums and products.
-/

module

public import P.Auxiliary.P.PermutationCyclesAndTaggedPairings
public import P.Auxiliary.L.LaurentNormAndPrefixEvaluation

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.HeightTransfer2
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]

abbrev MaskPayloadIndex (R : Type) (w : ℕ) := R ⊕ R × Fin w
abbrev BoxRow (R : Type) := Bool ⊕ Bool × Option R
abbrev BoxTagIndex (R : Type) (τ : ℕ) := Option (Bool × Option R) ⊕ Fin τ
abbrev BoxColumn (R : Type) (τ w : ℕ) := (Bool ⊕ BoxTagIndex R τ) ⊕ Fin w
abbrev BoxInputIndex (τ : ℕ) (L : Type) := Option (Bool × Fin τ) ⊕ Bool × L
abbrev BoxAuxIndex (R : Type) (k w : ℕ) (L : Type) := Bool × Fin 3 × Fin k ⊕ L ⊕ Bool × MaskPayloadIndex R w

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3
    × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (MaskPayloadIndex R w ⊕ Bool × L → F) → LaurentPoly)

def cycleLabel (u : Bool × Fin 3 × Fin k → F) (b i) := binaryEncode fun j => u (b, i, j)
def finalCost (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (indicator2 (cycleLabel u false 0 < e)) fun p => indicator2 (cond p.2 (cycleLabel u false 1 < cycleLabel u p.1 2) (cycleLabel u p.1 2 <
    cycleLabel u false 1)))
def selectedLabelBits (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def boxCoord (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × MaskPayloadIndex R w → F)
    (g : Option (Bool × Bool) → F) : BoxRow R → BoxColumn R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (indicator2 b)) (Sum.elim (indicator2 <| none = ·) fun i => c (b,
    i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g
      (p.1, true)))
      (Sum.elim (indicator2 <| some p = ·) (selectedLabelBits e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def orientedFactor (g g' : F) (m : MaskPayloadIndex R w → F) (x : Bool × L → F) : LaurentPoly :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else indicator2 (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def ValidBox (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : BoxRow R × BoxColumn R τ w → F) (u : Bool × Fin 3 ×
    Fin k → F)
    (m : Bool × MaskPayloadIndex R w → F) : Prop :=
  (∀ p, y p = boxCoord e₁ e₂ e₃ c u m (finalCost e u) p.1 p.2) ∧ CycleLabelStep e (cycleLabel u true) (cycleLabel u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def branchSpace (e : ℕ) (x : BoxInputIndex τ L ⊕ BoxRow R × BoxColumn R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × MaskPayloadIndex R w → F) : LaurentPoly :=
  indicator2 (ValidBox e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, orientedFactor A (finalCost e u (s, true)) (finalCost e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def boxTensor (e : ℕ) (x : BoxInputIndex τ L ⊕ BoxRow R × BoxColumn R τ w → F) : LaurentPoly := ∑ u, ∑ v, ∑ m, branchSpace e₁ e₂ e₃ A e x u v m

lemma orientedFactor_size_bound {ι : Type} [Nonempty ι] (hA : ∀ b, hasSizeBound s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → MaskPayloadIndex
    R w → F}
    {x : (ι → F) → Bool × L → F} (hg : DependsOnOneCoord g) (hg' : DependsOnOneCoord g') (hm : ∀ j, DependsOnOneCoord (m · j)) (hx : ∀ j, DependsOnOneCoord
      (x · j)) :
    hasSizeBound (10 * s + 10 * (10 * s + 10 * (card (MaskPayloadIndex R w) + card L))) fun z => orientedFactor A (g z) (g' z) (m z)
      (x z) := by
  have hy : ∀ i, DependsOnOneCoord fun z => Sum.elim (m z) (x z) i := Sum.rec hm hx
  exact congr_fun2 (circuit_ite hg ((hA true).comp hy) (circuit_ite hg' ((hA false).comp hy)
    (indicator_and (circuit_indicator_eq (K := MaskPayloadIndex R w) hm fun _ => DependsOnOneCoord.const 0)
      (circuit_indicator_eq (K := L) (fun i => hx (false, i)) fun i => hx (true, i))))) fun z => rfl

lemma comparison_graph_size_bound {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    hasGraphSizeBound (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => finalCost e fun p => x (r p) := by
  letI := Val.empty2
  have hc : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} (o), (∀ i, DependsOnOneCoord (a · i)) →
      (∀ i, DependsOnOneCoord (b · i)) → hasSizeBound (5 * k + 1) fun x => indicator2 (x (.inr o) = indicator2 (binaryEncode (a x) < binaryEncode (b x))) :=
    fun o ha hb => congr_fun2 (Carry2.binary_lt_with_carry k ha hb (DependsOnOneCoord.const 0) (DependsOnOneCoord.coord3 (.inr o))) fun x =>
      bool_indicator_congr <| eq_indicator_iff_one_iff.trans <| iff_congr Iff.rfl
        ⟨Or.inl, fun h => h.resolve_right fun h' => absurd h'.2 (by decide)⟩
  refine congr_fun2 (indicator_forall fun o => ?_) fun x => bool_indicator_congr funext_iff
  rcases o with _ | ⟨b, _ | _⟩ <;> simp only [finalCost, cycleLabel, cond, Option.elim]
  · simpa only [binaryEncode_binaryDecode he] using hc (a := fun x j => x (.inl (r (false, 0, j))))
      (b := fun _ => binaryDecode k e) none (fun _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.const _
  all_goals exact hc _ (fun _ => DependsOnOneCoord.coord3 _) fun _ => DependsOnOneCoord.coord3 _

lemma box_coord_check_size_bound {ι : Type} (rc : Option (Bool × Fin τ) → ι) (outIdx : Bool × Fin 3 × Fin k → ι) (carryIdx :
    Bool × MaskPayloadIndex R w → ι)
    (hFlatRep : Option (Bool × Bool) → ι) (o : ι) (p : BoxRow R × BoxColumn R τ w) : hasSizeBound 128 fun x : ι → F => indicator2 (x
      o =
      boxCoord e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (outIdx i)) (fun i => x (carryIdx i)) (fun i => x (hFlatRep i))
        p.1 p.2) := by
  haveI : Nonempty ι := ⟨o⟩
  have hl : ∀ {f : (ι → F) → F}, DependsOnOneCoord f → hasSizeBound 128 fun x : ι → F => indicator2 (x o = f x) := fun hf =>
    circuit_four_input_pred (DependsOnOneCoord.coord3 o) hf (DependsOnOneCoord.const 0) (DependsOnOneCoord.const 0) fun a b _ _ => a = b
  obtain ⟨b | ⟨b, _ | r⟩, ((_ | _) | t | i) | j⟩ := p
  all_goals try simp only [boxCoord, selectedLabelBits, Sum.elim_inl, Sum.elim_inr, cond, Option.elim]
  all_goals first
    | exact hl (by first | exact DependsOnOneCoord.coord3 _ | exact DependsOnOneCoord.const _ | exact dependsOnOneCoord_extend _ _ _)
    | exact circuit_four_input_pred (DependsOnOneCoord.coord3 o) (DependsOnOneCoord.coord3 _) (DependsOnOneCoord.coord3 _) (by first | exact DependsOnOneCoord.coord3 _ | exact DependsOnOneCoord.const _)
        fun a b c e => a = (b + c) * e
    | exact circuit_four_input_pred (DependsOnOneCoord.coord3 o) (DependsOnOneCoord.coord3 _) (dependsOnOneCoord_extend _ _ _) (dependsOnOneCoord_extend _ _ _)
        fun a b c e => a = if b = 1 then c else e

lemma exists_cycle_label_step_indicator {ι : Type} {e : ℕ} (he : e < 2 ^ k) (outIdx : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → LaurentPoly, hasSizeBound (200 * k + 100) Φ ∧ ∀ x, x g = indicator2 (cycleLabel (fun i => x (outIdx i)) false 0 < e) →
      Φ x = indicator2 (CycleLabelStep e (cycleLabel (fun i => x (outIdx i)) true) (cycleLabel (fun i => x (outIdx i)) false)) := by
  haveI : Nonempty ι := ⟨g⟩
  have h0 : binaryEncode (binaryDecode k 0) = 0 := binaryEncode_binaryDecode (Nat.two_pow_pos k)
  have h1 : (1 : F).val = 1 := rfl
  have l : ∀ b i, ∀ j : Fin k, DependsOnOneCoord fun x : ι → F => x (outIdx (b, i, j)) := fun _ _ _ => DependsOnOneCoord.coord3 _
  have c : ∀ n, ∀ j : Fin k, DependsOnOneCoord fun _ : ι → F => binaryDecode k n j := fun _ _ => DependsOnOneCoord.const _
  refine ⟨_, of_size_le ((circuit_indicator_eq (l false 0) (l true 0)).mul (circuit_ite (DependsOnOneCoord.coord3 g)
    ((binary_add_circuit k (l true 1) (c 0) (l false 1) (DependsOnOneCoord.const 1)).conj2
      (binary_add_circuit k (l false 2) (c 0) (l true 2) (DependsOnOneCoord.const 1)))
    ((circuit_indicator_eq (l false 0) (c e)).conj2 ((circuit_indicator_eq (l false 1) (c 0)).conj2 (circuit_indicator_eq (l true 2) (c 0))))))
    (by simp; omega), fun x hx => ?_⟩
  rw [ite_indicator_eq, indicator_mul]
  refine bool_indicator_congr ?_
  simp only [hx, indicator_eq_one_iff, CycleLabelStep, cycleLabel, ← binaryEncode_injective.eq_iff, binaryEncode_binaryDecode he, h0, h1, add_zero]
  omega

lemma boxTensor_size_bound (hA : ∀ b, hasSizeBound s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    hasSizeBound (1000 * (s + card (BoxRow R × BoxColumn R τ w) + card (BoxAuxIndex R k w L) + 1)) (boxTensor e₁ e₂ e₃ A e) := by
  obtain ⟨Φ, hΦ, hPhiProp⟩ := exists_cycle_label_step_indicator (ι := ((BoxInputIndex τ L ⊕ BoxRow R × BoxColumn R τ w) ⊕ BoxAuxIndex R k w L) ⊕
    Option (Bool × Bool)) he (fun i => .inl (.inr (.inl i))) (.inr none)
  refine of_size_le (congr_fun2 (sum_aux_vars (hasGraphSizeBound.use (comparison_graph_size_bound he fun p => .inr (.inl p)) (hasSizeBound.mul (hasSizeBound.mul
    (hasSizeBound.mul (indicator_forall fun q => box_coord_check_size_bound e₁ e₂ e₃ (fun i => .inl (.inl (.inl (.inl i))))
      (fun i => .inl (.inr (.inl i))) (fun i => .inl (.inr (.inr (.inr i)))) .inr
      (.inl (.inl (.inr q))) q) hΦ) (indicator_forall fun q : Fin 3 × Fin k =>
      atom_relation (DependsOnOneCoord.coord3 (.inl (.inl (.inl (.inl none))))) (DependsOnOneCoord.coord3 (.inl (.inr (.inl (true, q)))))
        (DependsOnOneCoord.coord3 (.inl (.inr (.inl (false, q))))) fun a b c => a ≠ 1 → b = c))
    (prod_uniform fun t => orientedFactor_size_bound A hA (m := fun z j => z (.inl (.inr (.inr (.inr (t, j))))))
      (x := fun z p => z (if p.1 = t then .inl (.inl (.inl (.inr p))) else
        .inl (.inr (.inr (.inl p.2)))))
      (DependsOnOneCoord.coord3 (.inr (some (t, true)))) (DependsOnOneCoord.coord3 (.inr (some (t, false)))) (fun _ => DependsOnOneCoord.coord3 _)
      fun _ => DependsOnOneCoord.coord3 _))))
    fun x => ?_) ?_
  · simp only [boxTensor, branchSpace, sum_sum_type_fun, apply_ite, Sum.elim_inl, Sum.elim_inr]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
      Finset.sum_congr rfl fun m _ => ?_
    rw [hPhiProp]
    · simp only [ValidBox, indicator_mul, and_assoc, imp_forall_iff, Sum.elim_inl, Sum.elim_inr]
    rfl
  · have hAx : card (BoxAuxIndex R k w L) = 6 * k + card L + 2 * card (MaskPayloadIndex R w) := by
      simp only [BoxAuxIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      ring
    have h5 : card (Option (Bool × Bool)) = 5 := rfl
    have h3 : card (Fin 3 × Fin k) = 3 * k := by simp
    have h2 : card Bool = 2 := rfl
    rw [h5, h3, h2, hAx]
    omega

variable {D i : ℕ}
lemma orientedFactor_bounds (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ norm2 D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    VarsInRange i (i + 1) (orientedFactor A g g' m x) ∧ norm2 D (orientedFactor A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold orientedFactor
  split_ifs
  exacts [hA _ _, hA _ _,
    ⟨(IsSign.indicator2 _).varsInRange, (norm_indicator_le_one _).trans (one_le_pow₀ (by norm_num))⟩]

lemma norm_sum_assignments_le {B : Type} [Fintype B] {f : (B → F) → LaurentPoly} {n : ℕ} (h : ∀ b, norm2 D (f b) ≤ 2 ^ n) :
    norm2 D (∑ b, f b) ≤ 2 ^ (card B + n) := by
  refine (norm_sum_le2 _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq ?_)
  simp [Fintype.card_fun, ZMod.card, pow_add, nsmul_eq_mul]
lemma norm_prod_le_pow {B : Type} [Fintype B] {f : B → LaurentPoly} {n : ℕ} (h : ∀ b, norm2 D (f b) ≤ 2 ^ n) :
    norm2 D (∏ b, f b) ≤ 2 ^ (card B * n) := by
  refine (norm_prod_le _ _).trans
    ((Finset.prod_le_prod₀ (fun b _ => normOf_nonneg _ _) fun b _ => h b).trans_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm]
lemma norm_indicator_mul_le {p : Prop} {a : LaurentPoly} : norm2 D (indicator2 p * a) ≤ norm2 D a := by
  exact norm_mul_le2.trans
    (by simpa using mul_le_mul_of_nonneg_right (norm_indicator_le_one (D := D) p) (normOf_nonneg D a))

lemma boxTensor_bounds (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ norm2 D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    VarsInRange i (i + 1) (boxTensor e₁ e₂ e₃ A e x) ∧ norm2 D (boxTensor e₁ e₂ e₃ A e x) ≤ 2 ^ (card (BoxAuxIndex R k w L) + 4 * s)
      := by
  unfold boxTensor branchSpace
  refine ⟨VarsInRange.sum2 fun u _ => VarsInRange.sum2 fun v _ => VarsInRange.sum2 fun m _ =>
    (IsSign.indicator2 _).varsInRange.mul (VarsInRange.abelianProd fun b _ => (orientedFactor_bounds A hA _ _ _ _).1), ?_⟩
  refine (norm_sum_assignments_le fun u => norm_sum_assignments_le fun v => norm_sum_assignments_le fun m => norm_indicator_mul_le.trans
    (norm_prod_le_pow fun b => (orientedFactor_bounds A hA _ _ _ _).2)).trans_eq ?_
  congr 1
  simp only [BoxAuxIndex, Fintype.card_sum, Fintype.card_bool]
  ring

end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
