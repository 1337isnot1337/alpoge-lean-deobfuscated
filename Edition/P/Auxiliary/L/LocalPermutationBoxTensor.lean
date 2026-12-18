/- Reading edition
Sums valid-box indicators times two oriented factors to define boxTensor. Binary comparisons
transfer circuit-size bounds for e < 2^k. Also bounds variable ranges and weighted norms.
-/

module

public import P.Auxiliary.P.PermutationHittingAndTaggedPairs
public import P.Auxiliary.W.WeightedLaurentNormsAndTruncation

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

variable {R L : Type} [Fintype R] [Fintype L] {k τ w s : ℕ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w)
  (e₃ : R ↪ Fin w) (A : Bool → (MaskPayloadIndex R w ⊕ Bool × L → F) → LaurentPoly)

def cycleLabel (u : Bool × Fin 3 × Fin k → F) (b i) := binaryEncode fun j => u (b, i, j)
def cycleLabelCmp (e : ℕ) (u : Bool × Fin 3 × Fin k → F) : Option (Bool × Bool) → F :=
  (·.elim (indicator2 (cycleLabel u false 0 < e)) fun p => indicator2 (cond p.2 (cycleLabel u false 1 < cycleLabel u p.1 2) (cycleLabel u p.1 2 < cycleLabel u false 1)))
def selectedLabelBits (u : Bool × Fin 3 × Fin k → F) (s : Bool) (g : F) (i : Fin τ) : F :=
  if g = 1 then Function.extend e₁ (fun q => u (false, cond q.1 1 0, q.2)) 0 i
  else Function.extend e₁ (fun q => u (cond q.1 (s, 2, q.2) (false, 0, q.2))) 0 i
def boxCoord (c : Option (Bool × Fin τ) → F) (u : Bool × Fin 3 × Fin k → F) (m : Bool × MaskPayloadIndex R w → F)
    (g : Option (Bool × Bool) → F) : BoxRow R → BoxColumn R τ w → F := Sum.elim
  (fun b => Sum.elim (Sum.elim (cond · (c none) (indicator2 b)) (Sum.elim (indicator2 <| none = ·) fun i => c (b, i)))
    (Function.extend e₂ (fun p => u (b, p)) 0))
  fun p => Sum.elim
    (Sum.elim (cond · ((g (p.1, true) + g (p.1, false)) * p.2.elim 1 fun j => m (p.1, .inl j)) (g (p.1, true)))
      (Sum.elim (indicator2 <| some p = ·) (selectedLabelBits e₁ u p.1 (g (p.1, true)))))
    (p.2.elim (Function.extend e₃ (fun j => m (p.1, .inl j)) 0) fun j i => m (p.1, .inr (j, i)))
def orientedFactor (g g' : F) (m : MaskPayloadIndex R w → F) (x : Bool × L → F) : LaurentPoly :=
  if g = 1 then A true (Sum.elim m x) else if g' = 1 then A false (Sum.elim m x)
  else indicator2 (m = 0 ∧ (fun i => x (false, i)) = fun i => x (true, i))
def ValidBox (e : ℕ) (c : Option (Bool × Fin τ) → F) (y : BoxRow R × BoxColumn R τ w → F) (u : Bool × Fin 3 × Fin k → F)
    (m : Bool × MaskPayloadIndex R w → F) : Prop :=
  (∀ p, y p = boxCoord e₁ e₂ e₃ c u m (cycleLabelCmp e u) p.1 p.2) ∧ CycleLabelStep e (cycleLabel u true) (cycleLabel u false) ∧
    (c none ≠ 1 → ∀ p, u (true, p) = u (false, p))
def boxTensorSummand (e : ℕ) (x : BoxInputIndex τ L ⊕ BoxRow R × BoxColumn R τ w → F) (u : Bool × Fin 3 × Fin k → F) (v : L → F)
    (m : Bool × MaskPayloadIndex R w → F) : LaurentPoly :=
  indicator2 (ValidBox e₁ e₂ e₃ e (fun i => x (.inl (.inl i))) (fun p => x (.inr p)) u m) *
    ∏ s, orientedFactor A (cycleLabelCmp e u (s, true)) (cycleLabelCmp e u (s, false)) (fun j => m (s, j))
      fun p => if p.1 = s then x (.inl (.inr p)) else v p.2
def boxTensor (e : ℕ) (x : BoxInputIndex τ L ⊕ BoxRow R × BoxColumn R τ w → F) : LaurentPoly := ∑ u, ∑ v, ∑ m, boxTensorSummand e₁ e₂ e₃ A e x u v m

lemma orientedFactor_size_bound {ι : Type} [Nonempty ι] (hA : ∀ b, hasSizeBound s (A b)) {g g' : (ι → F) → F} {m : (ι → F) → MaskPayloadIndex R w → F}
    {x : (ι → F) → Bool × L → F} (hg : DependsOnOneCoord g) (hg' : DependsOnOneCoord g') (hm : ∀ j, DependsOnOneCoord (m · j)) (hx : ∀ j, DependsOnOneCoord (x · j)) :
    hasSizeBound (10 * s + 10 * (10 * s + 10 * (card (MaskPayloadIndex R w) + card L))) fun z => orientedFactor A (g z) (g' z) (m z) (x z) := by
  have host : ∀ b, hasSizeBound s fun z => A b (Sum.elim (m z) (x z)) := fun b =>
    (hA b).comp (by rintro (j | j); exacts [hm j, hx j])
  exact circuit_ite hg (host _) (circuit_ite hg' (host _) (indicator_and (circuit_indicator_eq hm fun _ => .const 0)
    (circuit_indicator_eq (fun i => hx (false, i)) fun i => hx (true, i))))

lemma comparison_graph_size_bound {ι : Type} {e : ℕ} (he : e < 2 ^ k) (r : Bool × Fin 3 × Fin k → ι) :
    hasGraphSizeBound (card (Option (Bool × Bool)) * (5 * k + 1)) fun x : ι → F => cycleLabelCmp e fun p => x (r p) := by
  let _ := Val.empty2
  have lt : ∀ {a b : (ι ⊕ Option (Bool × Bool) → F) → Fin k → F} o, (∀ i, DependsOnOneCoord (a · i)) → (∀ i, DependsOnOneCoord (b · i)) →
      hasSizeBound (5 * k + 1) fun x => indicator2 (x o = indicator2 (binaryEncode (a x) < binaryEncode (b x))) := fun o a b =>
    hasSizeBound_of_pointwise_eq (Carry2.binary_lt_with_carry k a b (.const 0) (.coord3 o)) fun x => by simp [eq_indicator_iff_one_iff]
  have hDependsOnCoord : ∀ b i j, DependsOnOneCoord fun x : ι ⊕ Option (Bool × Bool) → F => x (.inl (r (b, i, j))) := fun _ _ _ => .coord3 _
  refine hasSizeBound_of_pointwise_eq (indicator_forall ?_) fun x => bool_indicator_congr funext_iff
  rintro (_ | ⟨s, _ | _⟩)
  exacts [hasSizeBound_of_pointwise_eq (lt (b := fun _ => binaryDecode k e) _ (hDependsOnCoord false 0) fun _ => .const _) fun x => by rw [binaryEncode_binaryDecode he]; rfl,
    lt _ (hDependsOnCoord s 2) (hDependsOnCoord false 1), lt _ (hDependsOnCoord false 1) (hDependsOnCoord s 2)]

lemma box_coord_check_size_bound {ι : Type} (rc : Option (Bool × Fin τ) → ι) (tripleCoord : Bool × Fin 3 × Fin k → ι) (pairedCoord : Bool × MaskPayloadIndex R w → ι)
    (cmpCoord : Option (Bool × Bool) → ι) (o : ι) (p : BoxRow R × BoxColumn R τ w) : hasSizeBound 128 fun x : ι → F => indicator2 (x o =
      boxCoord e₁ e₂ e₃ (fun i => x (rc i)) (fun i => x (tripleCoord i)) (fun i => x (pairedCoord i)) (fun i => x (cmpCoord i)) p.1 p.2) := by
  have : Nonempty ι := ⟨o⟩
  have c0 : DependsOnOneCoord fun _ : ι → F => (0 : F) := .const _
  have v : ∀ {f : _ → F}, DependsOnOneCoord f → hasSizeBound 128 fun x => indicator2 (x o = f x) := fun h =>
    circuit_four_input_pred (.coord3 o) h c0 c0 fun a b _ _ => a = b
  obtain ⟨b | ⟨s, t⟩, ((_ | _) | i | i) | i⟩ := p
  · exact v (.const _)
  · exact v (.coord3 _)
  · exact v (.const _)
  · exact v (.coord3 _)
  · exact v (dependsOnOneCoord_extend e₂ (fun p => tripleCoord (b, p)) i)
  · exact v (.coord3 _)
  · exact circuit_four_input_pred (.coord3 _) (.coord3 _) (.coord3 _) (by cases t; exacts [.const _, .coord3 _]) fun a b c e => a = (b + c) * e
  · exact v (.const _)
  · exact circuit_four_input_pred (.coord3 _) (.coord3 _) (dependsOnOneCoord_extend e₁ (fun q => tripleCoord (false, cond q.1 1 0, q.2)) i)
      (dependsOnOneCoord_extend e₁ (fun q => tripleCoord (cond q.1 (s, 2, q.2) (false, 0, q.2))) i) fun a b c e => a = if b = 1 then c else e
  · exact v (by cases t; exacts [dependsOnOneCoord_extend e₃ (fun j => pairedCoord (s, .inl j)) i, .coord3 _])

lemma exists_cycle_label_step_indicator {ι : Type} {e : ℕ} (he : e < 2 ^ k) (tripleCoord : Bool × Fin 3 × Fin k → ι) (g : ι) :
    ∃ Φ : (ι → F) → LaurentPoly, hasSizeBound (200 * k + 100) Φ ∧ ∀ x, x g = indicator2 (cycleLabel (fun i => x (tripleCoord i)) false 0 < e) →
      Φ x = indicator2 (CycleLabelStep e (cycleLabel (fun i => x (tripleCoord i)) true) (cycleLabel (fun i => x (tripleCoord i)) false)) := by
  have : Nonempty ι := ⟨g⟩
  have c0 : DependsOnOneCoord fun _ : ι → F => (0 : F) := .const _
  have hDependsOnCoord : ∀ b i j, DependsOnOneCoord fun x : ι → F => x (tripleCoord (b, i, j)) := fun _ _ _ => .coord3 _
  refine ⟨_, of_size_le ((circuit_indicator_eq (hDependsOnCoord false 0) (hDependsOnCoord true 0)).mul (circuit_ite (.coord3 g)
    (indicator_and (binary_add_circuit k (hDependsOnCoord true 1) (fun _ => c0) (hDependsOnCoord false 1) (.const 1))
      (binary_add_circuit k (hDependsOnCoord false 2) (fun _ => c0) (hDependsOnCoord true 2) (.const 1)))
    (indicator_and (circuit_indicator_eq (hDependsOnCoord false 0) fun i => .const (binaryDecode k e i))
      (indicator_and (circuit_indicator_eq (hDependsOnCoord false 1) fun _ => c0) (circuit_indicator_eq (hDependsOnCoord true 2) fun _ => c0))))) (by simp; omega), fun x hx => ?_⟩
  have z : binaryEncode (fun _ : Fin k => (0 : F)) = 0 := by simp [Comp.binaryEncode_eq_sum]
  rw [ite_indicator_eq, indicator_mul, hx]
  refine bool_indicator_congr ?_
  simp only [← binaryEncode_injective.eq_iff, z, binaryEncode_binaryDecode he, CycleLabelStep, cycleLabel, indicator_eq_one_iff, ZMod.val_one]
  omega

lemma boxTensor_size_bound (hA : ∀ b, hasSizeBound s (A b)) {e : ℕ} (he : e < 2 ^ k) :
    hasSizeBound (1000 * (s + card (BoxRow R × BoxColumn R τ w) + card (BoxAuxIndex R k w L) + 1)) (boxTensor e₁ e₂ e₃ A e) := by
  let ι := (BoxInputIndex τ L ⊕ BoxRow R × BoxColumn R τ w) ⊕ BoxAuxIndex R k w L
  let κ := ι ⊕ Option (Bool × Bool)
  let tripleCoord : Bool × Fin 3 × Fin k → κ := fun p => .inl (.inr (.inl p))
  obtain ⟨Φ, h1, h2⟩ := exists_cycle_label_step_indicator he tripleCoord (.inr none)
  have slots := indicator_forall fun p => box_coord_check_size_bound e₁ e₂ e₃ (ι := κ) (fun i => .inl (.inl (.inl (.inl i)))) tripleCoord
    (fun p => .inl (.inr (.inr (.inr p)))) .inr (.inl (.inl (.inr p))) p
  have idle := indicator_forall fun p : Fin 3 × Fin k => atom_relation (ι := κ) (.coord3 (.inl (.inl (.inl (.inl none)))))
    (.coord3 (tripleCoord (true, p))) (.coord3 (tripleCoord (false, p))) fun a b c => a ≠ 1 → b = c
  have hOrientedProd := prod_uniform fun s : Bool => orientedFactor_size_bound A (ι := κ) hA (.coord3 (.inr (some (s, true))))
    (.coord3 (.inr (some (s, false)))) (m := fun x j => x (.inl (.inr (.inr (.inr (s, j)))))) (fun _ => .coord3 _)
    (x := fun x p => if p.1 = s then x (.inl (.inl (.inl (.inr p)))) else x (.inl (.inr (.inr (.inl p.2)))))
    fun p => by split_ifs <;> exact .coord3 _
  refine of_size_le (hasSizeBound_of_pointwise_eq (sum_aux_vars ((comparison_graph_size_bound he fun p => (.inr (.inl p) : ι)).use
    (((slots.mul h1).mul idle).mul hOrientedProd))) fun x => ?_) (by simp; omega)
  simp only [sum_sum_type_fun, boxTensor, boxTensorSummand]
  refine sum_congr rfl fun u _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [h2 _ rfl]
  simp only [Sum.elim_inl, Sum.elim_inr, tripleCoord, indicator_mul, ValidBox, and_assoc, forall_comm (β := _ ≠ _)]

variable {D i : ℕ}
lemma orientedFactor_bounds (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ weightedCoeffNorm D (A b y) ≤ 2 ^ (2 * s)) (g g' m x) :
    VarsInRange i (i + 1) (orientedFactor A g g' m x) ∧ weightedCoeffNorm D (orientedFactor A g g' m x) ≤ 2 ^ (2 * s) := by
  unfold orientedFactor
  split_ifs
  exacts [hA .., hA .., ⟨(IsSign.indicator2 _).varsInRange, (norm_indicator_le_one _).trans (one_le_pow₀ one_le_two)⟩]

lemma norm_sum_assignments_le {B : Type} [Fintype B] {f : (B → F) → LaurentPoly} {n : ℕ} (h : ∀ b, weightedCoeffNorm D (f b) ≤ 2 ^ n) :
    weightedCoeffNorm D (∑ b, f b) ≤ 2 ^ (card B + n) :=
  (norm_sum_le2 _ _).trans ((sum_le_card_nsmul _ _ _ fun b _ => h b).trans_eq (by simp [pow_add]))
lemma norm_prod_le_pow {B : Type} [Fintype B] {f : B → LaurentPoly} {n : ℕ} (h : ∀ b, weightedCoeffNorm D (f b) ≤ 2 ^ n) :
    weightedCoeffNorm D (∏ b, f b) ≤ 2 ^ (card B * n) :=
  (norm_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ => normOf_nonneg _ _) fun b _ => h b).trans_eq
    (by rw [prod_const, card_univ, ← pow_mul, mul_comm]))
lemma norm_indicator_mul_le {p : Prop} {a : LaurentPoly} : weightedCoeffNorm D (indicator2 p * a) ≤ weightedCoeffNorm D a :=
  norm_mul_le2.trans (mul_le_of_le_one_left (normOf_nonneg _ _) (norm_indicator_le_one _))

lemma boxTensor_bounds (hA : ∀ b y, VarsInRange i (i + 1) (A b y) ∧ weightedCoeffNorm D (A b y) ≤ 2 ^ (2 * s)) (e x) :
    VarsInRange i (i + 1) (boxTensor e₁ e₂ e₃ A e x) ∧ weightedCoeffNorm D (boxTensor e₁ e₂ e₃ A e x) ≤ 2 ^ (card (BoxAuxIndex R k w L) + 4 * s) := by
  refine ⟨.sum2 fun _ _ => .sum2 fun _ _ => .sum2 fun _ _ => (IsSign.indicator2 _).varsInRange.mul
    (.finset_prod fun _ _ => (orientedFactor_bounds A hA ..).1), ?_⟩
  refine (norm_sum_assignments_le fun _ => norm_sum_assignments_le fun _ => norm_sum_assignments_le fun _ =>
    norm_indicator_mul_le.trans (norm_prod_le_pow fun _ => (orientedFactor_bounds A hA ..).2)).trans_eq ?_
  congr 1
  simp only [Fintype.card_sum, Fintype.card_bool]
  omega

end
end AuxiliaryTheory.SignedSumProduct.HeightTransfer2
