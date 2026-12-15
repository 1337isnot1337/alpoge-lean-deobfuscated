/- Reading edition
Defines scale bounds for function graphs and derives composition, substitution and pairing
rules with instances for matrix inversion, norms, distances and valuation comparisons.
-/

import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules

set_option autoImplicit false
set_option synthInstance.maxSize 9999
noncomputable section
namespace PureShimuraBounds2.K
open Matrix P
variable {s : Sc} {i j k n : ℕ} {K α β γ δ σ τ E : Type} [Field K] [FiniteCoords K α] [FiniteCoords K β] [FiniteCoords K γ] [FiniteCoords K δ] [FiniteCoords K E] {T : thetaChar K}

class hasGraphSizeBound {K : Type} [Field K] (T : thetaChar K) (s : Sc) {α β : Type} [FiniteCoords K α] [FiniteCoords K β] (f : α → β) (j : outParam ℕ) : Prop where
  g : IsBoundedDefinable T s (fun _ (p : α × β) => p.2 = f p.1) j
class BoundedGraphInput {K : Type} [Field K] (T : thetaChar K) (s : Sc) {α β : Type} [FiniteCoords K α] [FiniteCoords K β] (f : α → β) (j : outParam ℕ) : Prop where
  p : hasGraphSizeBound T s f j
class IsBoundedDefinableMap {K : Type} [Field K] (T : thetaChar K) (s : Sc) {α β : Type} [FiniteCoords K α] [FiniteCoords K β] (f : α → β) (j : outParam ℕ) : Prop where
  p : hasGraphSizeBound T s f j
theorem levelPowerOperator.of_prod_fst (c : lexKey K (α × β) ≤ s.affineLineGrading i) : levelPowerOperator s (lexKey K α) i := ⟨le_of_add_le_left (Fintype.card_sum.ge.trans c)⟩
theorem levelPowerOperator.r (c : lexKey K (α × β) ≤ s.affineLineGrading i) : levelPowerOperator s (lexKey K β) i := ⟨le_of_add_le_right (Fintype.card_sum.ge.trans c)⟩
instance BoundedGraphInput.of_dist_le2 {f : α → β} [h : hasGraphSizeBound T s f i] : BoundedGraphInput T s f i := ⟨h⟩
instance (priority := 20) BoundedGraphInput.stack [Fintype σ] {f : α → σ → β} [levelPowerOperator s (lexKey K (α × (σ → β))) i] [h : ∀ x, BoundedGraphInput T s (fun a => f a x) j] :
    BoundedGraphInput T s f (max i j + 1) :=
  ⟨⟨(IsBoundedDefinable.hIntegralAux5 (h := fun x => (h x).p.g.comp₂ (S := fun _ a b => b = f a x) _ Prod.fst (fun p : α × (σ → β) => p.2 x) _ _)).up.isFormula_congr fun _ _ => funext_iff⟩⟩
namespace hasGraphSizeBound
variable {f : α → β}
theorem up (h : hasGraphSizeBound T s f i) (l : i ≤ j := by omega) : hasGraphSizeBound T s f j := ⟨h.g.up l⟩
theorem isFormula_congr {g : α → β} (h : hasGraphSizeBound T s f i) (e : ∀ a, g a = f a) : hasGraphSizeBound T s g i := funext e ▸ h
instance (priority := 2000) hasGraphSizeBoundMax [ZeroDetectedByRelation T] [h : polyQbar K s f i] [levelPowerOperator s (lexKey K β) j] : hasGraphSizeBound T s f (max i j + 4) :=
  have : levelPowerOperator s (lexKey K α) i := ⟨h.p.c⟩
  have := h.p.comp
  ⟨IsBoundedDefinable.eq.up⟩
variable [CompatibleData T s]
theorem logDetDefect (h : hasGraphSizeBound T s f i) {S : T.W → α → β → Prop} (h' : IsBoundedDefinable T s (fun w (p : α × β) => S w p.1 p.2) j) :
    IsBoundedDefinable T s (fun w a => S w a (f a)) (max i j + 1) :=
  (IsBoundedDefinable.ex (S := fun w a b => b = f a ∧ S w a b) (h := .conj2 (h := h.g) (h' := h'))).isFormula_congr fun _ _ => exists_eq_left.symm
theorem comp {g : β → γ} (h : hasGraphSizeBound T s g i) (α : Type) [FiniteCoords K α] (f : α → β) (j : ℕ) [h' : BoundedGraphInput T s f j] :
    hasGraphSizeBound T s (fun a => g (f a)) (max i j + 4) :=
  have := levelPowerOperator.of_prod_fst h'.p.g.c; have := levelPowerOperator.of_prod_fst h.g.c; have := levelPowerOperator.r h.g.c
  ⟨(logDetDefect (f := fun p : α × γ => f p.1) ⟨h'.p.g.comp₂ (S := fun _ a b => b = f a) _ (fun p : (α × γ) × β => p.1.1) Prod.snd _ _⟩
    (S := fun _ p b => p.2 = g b) (h.g.comp₂ (S := fun _ b c => c = g b) _ Prod.snd (fun p : (α × γ) × β => p.1.2) _ _)).up⟩
omit [CompatibleData T s] in
theorem mk' {g : α → γ} (h : hasGraphSizeBound T s f i) (h' : hasGraphSizeBound T s g j) : hasGraphSizeBound T s (fun a => (f a, g a)) (max i j + 3) :=
  have := levelPowerOperator.of_prod_fst h.g.c; have := levelPowerOperator.r h.g.c; have := levelPowerOperator.r h'.g.c
  ⟨(IsBoundedDefinable.conj2 (h := h.g.comp₂ (S := fun _ a b => b = f a) _ Prod.fst (fun p : α × β × γ => p.2.1) _ _)
    (h' := h'.g.comp₂ (S := fun _ a b => b = g a) _ Prod.fst (fun p : α × β × γ => p.2.2) _ _)).up.isFormula_congr fun _ _ => Prod.ext_iff⟩
theorem comp₂ {g : β → γ → δ} (h : hasGraphSizeBound T s (fun p : β × γ => g p.1 p.2) i) (α : Type) [FiniteCoords K α] (f : α → β) (f' : α → γ) (j k : ℕ)
    [u : BoundedGraphInput T s f j] [v : BoundedGraphInput T s f' k] : hasGraphSizeBound T s (fun a => g (f a) (f' a)) (max i (max j k + 3) + 4) :=
  h.comp α (fun a => (f a, f' a)) _ (h' := ⟨u.p.mk' v.p⟩)
instance (priority := 90) bounded_comp2 {g : β → γ → δ} {f' : α → γ} [h : IsBoundedDefinableMap T s (fun p : β × γ => g p.1 p.2) i] [BoundedGraphInput T s f j] [BoundedGraphInput T s f' k] :
    hasGraphSizeBound T s (fun a => g (f a) (f' a)) (max i (max j k + 3) + 4) := h.p.comp₂ α f f' j k
instance (priority := 100) modular_uniform_below_budget {g : β → γ} [h : IsBoundedDefinableMap T s g i] [BoundedGraphInput T s f j] : hasGraphSizeBound T s (fun a => g (f a)) (max i j + 4) := h.p.comp α f j
instance (priority := 80) exists_int_lift_of_reduction {ι : Type} {g : β → ι → γ} {c : ι} [h : IsBoundedDefinableMap T s (fun b => g b c) i] [BoundedGraphInput T s f j] :
    hasGraphSizeBound T s (fun a => g (f a) c) (max i j + 4) := h.p.comp α f j
instance (priority := 70) map_mem2 [Fintype σ] {f : α → σ → β} {x : σ} [h : IsBoundedDefinableMap T s (fun b : σ → β => b x) i] [hasGraphSizeBound T s f j] :
    hasGraphSizeBound T s (fun a => f a x) (max i j + 4) := h.p.comp α f j
instance (priority := 70) row [Fintype σ] [Fintype τ] {f : α → Matrix σ τ β} {x : σ} [h : IsBoundedDefinableMap T s (fun b : Matrix σ τ β => (b x : τ → β)) i]
    [hasGraphSizeBound T s f j] : hasGraphSizeBound T s (fun a => (f a x : τ → β)) (max i j + 4) := h.p.comp α f j
end hasGraphSizeBound
namespace IsBoundedDefinable
variable [CompatibleData T s]
theorem adCentralizer {S : T.W → β → Prop} (h : IsBoundedDefinable T s S i) (α : Type) [FiniteCoords K α] (f : α → β) (j : ℕ) [h' : BoundedGraphInput T s f j] :
    IsBoundedDefinable T s (fun w a => S w (f a)) (max i j + 2) :=
  have : levelPowerOperator s (lexKey K (α × β)) j := ⟨h'.p.g.c⟩
  (h'.p.logDetDefect (S := fun w _ b => S w b) (h.comp _ Prod.snd _)).up
theorem comp_two_graphs {S : T.W → β → γ → Prop} (h : IsBoundedDefinable T s (fun w (p : β × γ) => S w p.1 p.2) i) (α : Type) [FiniteCoords K α] (f : α → β) (g : α → γ)
    (j k : ℕ) [u : BoundedGraphInput T s f j] [v : BoundedGraphInput T s g k] : IsBoundedDefinable T s (fun w a => S w (f a) (g a)) (max i (max j k + 3) + 2) :=
  h.adCentralizer α (fun a => (f a, g a)) _ (h' := ⟨u.p.mk' v.p⟩)
instance (priority := 40) section_defect_eq {f g : α → β} [h : BoundedGraphInput T s f i] [h' : BoundedGraphInput T s g j] : IsBoundedDefinable T s (fun _ a => f a = g a) (max i j + 1) :=
  h.p.logDetDefect (S := fun _ a b => b = g a) h'.p.g
end IsBoundedDefinable
namespace IsBoundedDefinableMap
variable [ZeroDetectedByRelation T]
instance (priority := 100) bracket2 {g : β → γ} [h : polyQbar K s (fun p : β × Unit => g p.1) i] [levelPowerOperator s (lexKey K γ) j] : IsBoundedDefinableMap T s g (max i j + 5) :=
  ⟨(hasGraphSizeBound.hasGraphSizeBoundMax (h := ⟨h.p.comp β _ _ (h' := modular_uniform_below_budget h.p.c)⟩)).up⟩
variable [Field E] [generatedSubalgebra K E] [levelPowerOperator s (lexKey K E) i]
instance isBetweenAt_of_affine : IsBoundedDefinableMap T s (fun p : E × E => p.1 / p.2) (i + 5) :=
  ⟨⟨(inferInstance : IsBoundedDefinable T s (fun _ (p : (E × E) × E) => p.1.2 = 0 ∧ p.2 = 0 ∨ p.1.2 ≠ 0 ∧ p.2 * p.1.2 = p.1.1) _).up.isFormula_congr fun _ p => by
    by_cases h : p.1.2 = 0 <;> simp [h, eq_div_iff]⟩⟩
instance inv2 : IsBoundedDefinableMap T s (Inv.inv : E → E) (i + 4) :=
  ⟨⟨(inferInstance : IsBoundedDefinable T s (fun _ (p : E × E) => p.1 = 0 ∧ p.2 = 0 ∨ p.2 * p.1 = 1) _).up.isFormula_congr fun _ p => by
    by_cases h : p.1 = 0 <;> simp [h, mul_eq_one_iff_eq_inv₀]⟩⟩
instance boundedCoords_inv [Fintype σ] [DecidableEq σ] [levelPowerOperator s (Fintype.card σ) k] : IsBoundedDefinableMap T s (Inv.inv : Matrix σ σ E → Matrix σ σ E) (max i k + 8) :=
  ⟨⟨(inferInstance : IsBoundedDefinable T s (fun _ (p : Matrix σ σ E × Matrix σ σ E) => p.1.det = 0 ∧ p.2 = 0 ∨ p.2 * p.1 = 1) _).up.isFormula_congr fun _ p =>
    ⟨fun e => (em (p.1.det = 0)).imp (fun h => ⟨h, e.trans (nonsing_inv_apply_not_isUnit _ (h ▸ not_isUnit_zero))⟩)
      fun h => e ▸ nonsing_inv_mul _ (Ne.isUnit h), fun h => h.elim (fun h => h.2.trans (nonsing_inv_apply_not_isUnit _
        (h.1 ▸ not_isUnit_zero)).symm) fun h => (inv_eq_left_inv h).symm⟩⟩⟩
end IsBoundedDefinableMap
instance IsBoundedDefinable.scaleParameter [Field E] [generatedSubalgebra K E] {f : α → E} [h : IsBoundedDefinable T s (fun _ a => f a = 0) i] : IsBoundedDefinable T s (fun _ a => IsUnit (f a)) i :=
  (IsBoundedDefinable.leDefinable (h := h)).isFormula_congr fun _ _ => isUnit_iff_ne_zero
instance smallCols.intCastMatrix [CommRing E] [generatedSubalgebra K E] [Fintype σ] [Fintype τ] {A : Matrix σ τ ℤ} [∀ x y, levelPowerOperator s (A x y).natAbs i] :
    smallCols K s (A.map (Int.cast : ℤ → E)) (i + 1) := ⟨fun y => (smallCols.int (c := A y.1 y.2.1)).al y.2.2⟩
instance smallCols.embed2 [Field E] [CharZero E] [generatedSubalgebra K E] {q : ℚ} [h : smallCols ℚ s q i] : smallCols K s (q : E) (i + 1) := .of_dist_le2 (height_bound_map (Rat.castHom E) (h.al ()))
instance smallCols.ratCastMatrix [Field E] [CharZero E] [generatedSubalgebra K E] [Fintype σ] [Fintype τ] {A : Matrix σ τ ℚ} [smallCols ℚ s A i] :
    smallCols K s (A.map (Rat.cast : ℚ → E)) (i + 1) := ⟨fun y => (smallCols.embed2 (q := A y.1 y.2.1)).al y.2.2⟩

instance IsBoundedDefinableMap.abs2 : IsBoundedDefinableMap realOrder s (abs : ℝ → ℝ) 4 :=
  ⟨⟨(inferInstance : IsBoundedDefinable realOrder s (fun _ (p : ℝ × ℝ) => 0 ≤ p.2 ∧ (p.1 = p.2 ∨ p.1 = -p.2)) _).up.isFormula_congr fun _ _ =>
    ⟨fun e => have h := (abs_nonneg _).trans e.ge; ⟨h, (abs_eq h).1 e.symm⟩, fun h => ((abs_eq h.1).2 h.2).symm⟩⟩⟩
instance IsBoundedDefinableMap.hProd5 : IsBoundedDefinableMap realOrder s (norm : ℝ → ℝ) 4 := IsBoundedDefinableMap.abs2
instance IsBoundedDefinableMap.hNormHeight2 : IsBoundedDefinableMap realOrder s (norm : ℂ → ℝ) 5 :=
  ⟨⟨(inferInstance : IsBoundedDefinable realOrder s (fun _ (p : ℂ × ℝ) => 0 ≤ p.2 ∧ p.2 ^ 2 = ‖p.1‖ ^ 2) _).up.isFormula_congr fun _ _ =>
    ⟨fun e => ⟨(norm_nonneg _).trans e.ge, congrArg (· ^ 2) e⟩, fun h => (sq_eq_sq₀ h.1 (norm_nonneg _)).1 h.2⟩⟩⟩
instance IsBoundedDefinableMap.sqrt2 : IsBoundedDefinableMap realOrder s Real.sqrt 4 :=
  ⟨⟨(inferInstance : IsBoundedDefinable realOrder s (fun _ (p : ℝ × ℝ) => p.2 * p.2 = p.1 ∧ 0 ≤ p.2 ∨ p.1 < 0 ∧ p.2 = 0) _).up.isFormula_congr fun _ _ =>
    eq_comm.trans Real.sqrt_eq_cases⟩⟩
instance IsBoundedDefinableMap.hMax2 : IsBoundedDefinableMap realOrder s (fun p : ℝ × ℝ => max p.1 p.2) 4 :=
  ⟨⟨(inferInstance : IsBoundedDefinable realOrder s (fun _ (p : (ℝ × ℝ) × ℝ) => p.1.1 = p.2 ∧ p.1.2 ≤ p.1.1 ∨ p.1.2 = p.2 ∧ p.1.1 ≤ p.1.2) _).up.isFormula_congr fun _ _ =>
    eq_comm.trans max_eq_iff⟩⟩
instance IsBoundedDefinableMap.min2 : IsBoundedDefinableMap realOrder s (fun p : ℝ × ℝ => min p.1 p.2) 4 :=
  ⟨⟨(inferInstance : IsBoundedDefinable realOrder s (fun _ (p : (ℝ × ℝ) × ℝ) => p.1.1 = p.2 ∧ p.1.1 ≤ p.1.2 ∨ p.1.2 = p.2 ∧ p.1.2 ≤ p.1.1) _).up.isFormula_congr fun _ _ =>
    eq_comm.trans min_eq_iff⟩⟩
section
variable {α β : Type} [FiniteCoords ℝ α] [FiniteCoords ℝ β] [CompatibleData realOrder s] {f g : α → ℝ}
instance (priority := 40) IsBoundedDefinable.section_defect_le [BoundedGraphInput realOrder s f i] [BoundedGraphInput realOrder s g j] : IsBoundedDefinable realOrder s (fun _ a => f a ≤ g a) (max i j + 5) :=
  (IsBoundedDefinable.comp_two_graphs (S := fun _ x y => x ≤ y) IsBoundedDefinable.le α f g i j).up
instance (priority := 40) IsBoundedDefinable.section_defect_lt [BoundedGraphInput realOrder s f i] [BoundedGraphInput realOrder s g j] : IsBoundedDefinable realOrder s (fun _ a => f a < g a) (max i j + 5) :=
  (IsBoundedDefinable.comp_two_graphs (S := fun _ x y => x < y) IsBoundedDefinable.lt2 α f g i j).up
instance (priority := 40) IsBoundedDefinable.hEventuallyEq4 [Fintype σ] [levelPowerOperator s (Fintype.card σ) k] {f : α → Matrix σ σ ℝ} [BoundedGraphInput realOrder s f i] :
    IsBoundedDefinable realOrder s (fun _ a => (f a).PosDef) (max i k + 13) := ((IsBoundedDefinable.posDef_succ_smul_sub_of_form_le (f := fun a => a)).adCentralizer α f i).up
instance IsBoundedDefinableMap.hNormLeR [Fintype σ] [SeminormedAddCommGroup β] [h : IsBoundedDefinableMap realOrder s (norm : β → ℝ) i] [levelPowerOperator s (Fintype.card σ) k] :
    IsBoundedDefinableMap realOrder s (norm : (σ → β) → ℝ) (max i k + 17) :=
  have := levelPowerOperator.of_prod_fst h.p.g.c
  ⟨⟨(inferInstance : IsBoundedDefinable realOrder s (fun _ (p : (σ → β) × ℝ) => ∀ r : ℝ, p.2 ≤ r ↔ 0 ≤ r ∧ ∀ x, ‖p.1 x‖ ≤ r) _).up.isFormula_congr fun _ p => by
    have : ∀ r : ℝ, (0 ≤ r ∧ ∀ x, ‖p.1 x‖ ≤ r) ↔ ‖p.1‖ ≤ r := fun r => ⟨fun h => (pi_norm_le_iff_of_nonneg h.1).2 h.2,
      fun h => ⟨(norm_nonneg _).trans h, fun x => (norm_le_pi_norm _ x).trans h⟩⟩
    simp only [this]
    exact ⟨fun e => by simp [e], eq_of_forall_ge_iff⟩⟩⟩
instance IsBoundedDefinableMap.targetNode [SeminormedAddCommGroup β] [IsScaledLinearChange ℝ β] [h : IsBoundedDefinableMap realOrder s (norm : β → ℝ) i] : IsBoundedDefinableMap realOrder s (fun p : β × β => dist p.1 p.2) (i + 11) :=
  have := levelPowerOperator.of_prod_fst h.p.g.c
  ⟨(inferInstance : hasGraphSizeBound realOrder s (fun p : β × β => ‖p.1 - p.2‖) _).up.isFormula_congr fun _ => dist_eq_norm _ _⟩
end
section
variable {α : Type} [FiniteCoords ℂ α] [CompatibleData valuationOrder s] {f g : α → ℂ} [BoundedGraphInput valuationOrder s f i]
instance (priority := 40) IsBoundedDefinable.section_defect_mem : IsBoundedDefinable valuationOrder s (fun O a => f a ∈ O.1) (i + 3) := ((IsBoundedDefinable.mem_hom_iff_intertwines (f := fun a => a)).adCentralizer α f i).up
instance (priority := 40) IsBoundedDefinable.instValLtOne : IsBoundedDefinable valuationOrder s (fun O a => O.1.valuation (f a) < 1) (i + 3) := ((IsBoundedDefinable.valuationLtOne (f := fun a => a)).adCentralizer α f i).up
instance (priority := 40) IsBoundedDefinable.instValEqOne : IsBoundedDefinable valuationOrder s (fun O a => O.1.valuation (f a) = 1) (i + 3) := ((IsBoundedDefinable.valuationEqOne (f := fun a => a)).adCentralizer α f i).up
variable [BoundedGraphInput valuationOrder s g j]
instance (priority := 40) IsBoundedDefinable.instValLe : IsBoundedDefinable valuationOrder s (fun O a => O.1.valuation (f a) ≤ O.1.valuation (g a)) (max i j + 5) :=
  (IsBoundedDefinable.comp_two_graphs (T := valuationOrder) (S := fun O x y => O.1.valuation x ≤ O.1.valuation y) IsBoundedDefinable.valuation_le α f g i j).up
instance (priority := 40) IsBoundedDefinable.instValLt : IsBoundedDefinable valuationOrder s (fun O a => O.1.valuation (f a) < O.1.valuation (g a)) (max i j + 5) :=
  (IsBoundedDefinable.comp_two_graphs (T := valuationOrder) (S := fun O x y => O.1.valuation x < O.1.valuation y) IsBoundedDefinable.valuationLt α f g i j).up
end

theorem max_add_le_iff {a b c d : ℕ} : max a b + c ≤ d ↔ a + c ≤ d ∧ b + c ≤ d := by omega
theorem Place2.up' {f : α → β} (h : Place2 K s f i) (l : i ≤ j := by
    simp only [Nat.add_assoc, max_add_le_iff, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : Place2 K s f j := h.up l
theorem hasGraphSizeBound.up' {f : α → β} (h : hasGraphSizeBound T s f i) (l : i ≤ j := by
    simp only [Nat.add_assoc, max_add_le_iff, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : hasGraphSizeBound T s f j := h.up l
theorem IsBoundedDefinable.up' {S : T.W → α → Prop} (h : IsBoundedDefinable T s S i) (l : i ≤ j := by
    simp only [Nat.add_assoc, max_add_le_iff, Nat.max_le, Nat.reduceAdd, and_self]; (repeat' apply And.intro) <;> omega) : IsBoundedDefinable T s S j := h.up l

set_option synthInstance.maxHeartbeats 200000
example [levelPowerOperator s n j] [CompatibleData realOrder s] : hasGraphSizeBound realOrder s (fun p : Matrix (Fin n) (Fin n) ℂ × (Fin n → ℂ) =>
    Complex.I • ((p.1 * p.1 + (1 - p.1) * (1 - p.1))⁻¹ *ᵥ (p.1 *ᵥ p.2))) (max i j + 40) := hasGraphSizeBound.up' inferInstance
example [levelPowerOperator s n 0] [CompatibleData realOrder s] : PointedDifferentialAlgebra (s.affineLineGrading 99) fun b : ℝ => ∀ (g : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ), IsUnit g.det →
    ∀ i j, |g⁻¹ i j| ≤ b * (1 + ‖g *ᵥ y‖) ^ 3 ∧ √(∑ l, 1 / y l) < max b (dist y (g⁻¹ *ᵥ y)) := predicate_bound_of_prod_unit s 99
example [levelPowerOperator s n 0] [CompatibleData valuationOrder s] : valuedInvariant (s.affineLineGrading 99) fun O (g : Matrix (Fin n) (Fin n) ℂ) => ∀ i j, g⁻¹ i j / g.det ∈ O := valuation_bound_of_prod_unit s 99

end PureShimuraBounds2.K
