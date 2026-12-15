/- Reading edition
Introduces Boolean indicators and weighted product sums, proves locality criteria for
restriction between them, and shows copy tensors are nonzero scalar multiples whose
flattened values equal half-support integrals times logarithms.
-/

module

public import P.Auxiliary.H.HalfPerimeterSupportIntegralsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorGrowth

open Classical in
def indicator2 (p : Prop) : ℚ := if p then 1 else 0

section ind
variable {p q : Prop}

theorem boolIndicator_of_true (h : p) : indicator2 p = 1 := if_pos h
theorem boolIndicator_of_false (h : ¬p) : indicator2 p = 0 := if_neg h
@[simp] theorem boolIndicator_true : indicator2 True = 1 := boolIndicator_of_true trivial
@[simp] theorem boolIndicator_false : indicator2 False = 0 := boolIndicator_of_false not_false
theorem boolIndicator_congr (h : p ↔ q) : indicator2 p = indicator2 q := congrArg indicator2 (propext h)
theorem boolIndicator_eq_ite [Decidable p] : indicator2 p = if p then 1 else 0 := by
  by_cases h : p <;> simp [indicator2, h]
theorem of_boolIndicator_ne_zero (h : indicator2 p ≠ 0) : p := Classical.byContradiction fun hp => h (boolIndicator_of_false hp)

theorem boolIndicator_and : indicator2 (p ∧ q) = indicator2 p * indicator2 q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [indicator2, hp, hq]

theorem prod_boolIndicator {ι : Type} [Fintype ι] (r : ι → Prop) : ∏ i, indicator2 (r i) = indicator2 (∀ i, r i) := by
  by_cases h : ∀ i, r i <;> simp [indicator2, prod_ite_zero, h]

theorem sum_boolIndicator_eq_mul {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, indicator2 (i = a) * g i = g a := by
  classical
  simp [indicator2]

theorem sum_boolIndicator_eq_mul_rev {ι : Type} [Fintype ι] (a : ι) (g : ι → ℚ) : ∑ i, indicator2 (a = i) * g i = g a := by
  classical
  simp [indicator2]

end ind

variable {P H H' Y Y' Y'' : Type} {X X' : P → Type} [Fintype P] [DecidableEq P] [Fintype H]
  [Fintype H']

def weightedProductSum (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (x : ∀ p, X p) : ℚ := ∑ h, c h * ∏ p, f p h (x p)

omit [Fintype H] in
def Loc [Fintype Y] (S : H → Prop) (f' : H → Y' → ℚ) (f : H → Y → ℚ) : Prop :=
  ∃ L : Y' → Y → ℚ, ∀ h, S h → ∀ y', f' h y' = ∑ y, L y' y * f h y

section loc
omit [Fintype H]
variable [Fintype Y] {S : H → Prop} {f' : H → Y' → ℚ} {f : H → Y → ℚ}

theorem Loc.sum2 {τ : Type} [Fintype τ] (a : Y' → τ → ℚ) (r : Y' → τ → Y)
    (h : ∀ h, S h → ∀ y', f' h y' = ∑ i, a y' i * f h (r y' i)) : Loc S f' f := by
  refine ⟨fun y' y => ∑ i, indicator2 (y = r y' i) * a y' i, fun k hk y' => ?_⟩
  rw [h k hk y']; simp only [sum_mul, mul_assoc]; rw [sum_comm]; simp only [sum_boolIndicator_eq_mul]

theorem Loc.subst (a : Y' → ℚ) (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = a y' * f h (r y')) :
    Loc S f' f :=
  Loc.sum2 (τ := Unit) (fun y' _ => a y') (fun y' _ => r y') fun k hk y' => by simp [h k hk y']

theorem Loc.reindex4 (r : Y' → Y) (h : ∀ h, S h → ∀ y', f' h y' = f h (r y')) : Loc S f' f :=
  Loc.subst (fun _ => 1) r fun k hk y' => by rw [h k hk y', one_mul]

theorem Loc.readCoordinate {Φ : Type} [Fintype Φ] (φ : H → Φ) (σ : Φ → Y) (G : Y' → Φ → ℚ)
    (hf : ∀ h, S h → ∀ k, f h (σ k) = indicator2 (k = φ h))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G y' (φ h)) : Loc S f' f :=
  Loc.sum2 G (fun _ => σ) fun k hk y' => by
    rw [hf' k hk, ← sum_boolIndicator_eq_mul (φ k) (G y')]
    exact sum_congr rfl fun i _ => by rw [hf k hk, mul_comm]

theorem Loc.of_equivalence_indicator {R : Y → Y → Prop} (hR : Equivalence R) (φ : H → Y) (G : Y → Y' → ℚ)
    (hG : ∀ a b, R a b → G a = G b) (hf : ∀ h, S h → ∀ y, f h y = indicator2 (R y (φ h)))
    (hf' : ∀ h, S h → ∀ y', f' h y' = G (φ h) y') : Loc S f' f := by
  letI s : Setoid Y := ⟨R, hR⟩
  refine ⟨fun y' y => G y y' * indicator2 (y = (⟦y⟧ : Quotient s).out), fun k hk y' => ?_⟩
  have hc : ∀ y, y = (⟦y⟧ : Quotient s).out ∧ R y (φ k) ↔ y = (⟦φ k⟧ : Quotient s).out :=
    fun y => ⟨fun h => h.1.trans (congrArg Quotient.out (Quotient.sound h.2)), by
      rintro rfl; exact ⟨by rw [Quotient.out_eq], Quotient.mk_out (s := s) _⟩⟩
  simp only [hf k hk, hf' k hk, mul_assoc, ← boolIndicator_and, fun y => boolIndicator_congr (hc y)]
  exact (congrFun (hG _ _ (Quotient.mk_out (φ k))) y').symm.trans
    ((sum_boolIndicator_eq_mul _ fun y => G y y').symm.trans (sum_congr rfl fun y _ => mul_comm _ _))

end loc

theorem weightedProductSum_ratRestricts [∀ p, Fintype (X p)] {c' : H' → ℚ} {f' : ∀ p, H' → X' p → ℚ} {c : H → ℚ}
    {f : ∀ p, H → X p → ℚ} (e : H' ≃ H) (hc : ∀ h, c' h = c (e h))
    (hf : ∀ p, Loc (fun h => c' h ≠ 0) (f' p) fun h => f p (e h)) :
    RatRestricts (weightedProductSum c' f') (weightedProductSum c f) := by
  choose L hL using hf
  refine ⟨L, fun x => ?_⟩
  simp only [localApply, weightedProductSum, mul_sum]
  rw [sum_comm]
  refine Fintype.sum_equiv e _ _ fun h => ?_
  by_cases h0 : c' h = 0
  · simp [← hc, h0]
  · rw [← hc]
    simp only [hL _ h h0, prod_univ_sum, Fintype.piFinset_univ, mul_sum, prod_mul_distrib]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq P] in
theorem tensor_weightedProductSum (c : H → ℚ) (f : ∀ p, H → X p → ℚ) (c' : H' → ℚ) (f' : ∀ p, H' → X' p → ℚ) :
    tensor2 (weightedProductSum c f) (weightedProductSum c' f') =
      weightedProductSum (fun h : H × H' => c h.1 * c' h.2) fun p h x => f p h.1 x.1 * f' p h.2 x.2 := by
  funext z
  simp only [tensor2, weightedProductSum, sum_mul_sum, Fintype.sum_prod_type, prod_mul_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq P] in
theorem bigTensor_unweightedProductSum {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Fintype (H i)]
    {X : ι → P → Type} (f : ∀ i p, H i → X i p → ℚ) :
    bigTensor (fun i => weightedProductSum (fun _ => 1) (f i)) =
      weightedProductSum (fun _ : ∀ i, H i => 1) fun p h (x : ∀ i, X i p) => ∏ i, f i p (h i) (x i) := by
  funext z
  simp only [bigTensor, weightedProductSum, one_mul, prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun _ _ => prod_comm

omit [Fintype P] in
theorem g_eq_halfSupport (F : Flat) (y : P → EuclideanPlane) (S : Finset P) :
    F.g (fun v : S => y v) = halfSupportIntegral2 (y '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [TensorValuation.g, F.preservesRelation2, zero_div, coe_empty, Set.image_empty]
    · exact le_antisymm (halfPerimeter_nonneg Bornology.isBounded_empty)
        ((halfPerimeter_mono (Set.empty_subset {0}) Bornology.isBounded_singleton).trans_eq (halfPerimeter_singleton 0))
    · intro u; simpa using u.2
  · haveI : Nonempty S := ⟨⟨a, ha⟩⟩
    rw [F.g_eq_half_support_integral, halfSupport_eq_halfPerimeter]
    congr 1; ext; simp

def equalityTensor (A : Type) [Fintype A] (S : Finset P) : (P → A) → ℚ :=
  weightedProductSum (fun _ : A => 1) fun p l x => indicator2 (p ∈ S → x = l)

omit [DecidableEq P] in
theorem copy_eq_smul_diagonal {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (S : Finset P) :
    ∃ c : ℚ, c ≠ 0 ∧ equalityTensor A S = c • diagonalIndicator S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
  · refine ⟨Fintype.card A, Nat.cast_ne_zero.2 Fintype.card_ne_zero, funext fun x => ?_⟩
    simp [equalityTensor, weightedProductSum, diagonalIndicator]
  · refine ⟨1, one_ne_zero, funext fun x => ?_⟩
    simp only [equalityTensor, weightedProductSum, one_mul, prod_boolIndicator, one_smul]
    rw [Fintype.sum_eq_single (x u) fun l hl => boolIndicator_of_false fun h => hl (h u hu).symm]
    exact (boolIndicator_congr ⟨fun h a ha b hb => (h a ha).trans (h b hb).symm,
      fun h p hp => h p hp u hu⟩).trans boolIndicator_eq_ite

theorem copy_ne_zero {A : Type} [Fintype A] [Nonempty A] (S : Finset P) : equalityTensor A S ≠ 0 := by
  classical
  obtain ⟨c, hc, h⟩ := copy_eq_smul_diagonal (A := A) S
  rw [h]; exact smul_ne_zero hc (diagonal_ne_zero _)

theorem val_copy (F : Flat) {A : Type} [Fintype A] [Nonempty A] (S : Finset P) (y : P → EuclideanPlane) :
    F.val (mkLabeled (equalityTensor A S) y) = halfSupportIntegral2 (y '' S) * Real.log (Fintype.card A) := by
  classical
  obtain ⟨c, hc, h⟩ := copy_eq_smul_diagonal (A := A) S
  rw [h, F.smul hc, F.val_uniform, g_eq_halfSupport]

omit [Fintype P] [DecidableEq P] in
def isComparisonPoint {N : Type} {L : N → Type} (S : N → Finset P) (p : P) (x l : ∀ n, L n) : Prop :=
  ∀ n, p ∈ S n → x n = l n

omit [Fintype P] [DecidableEq P] in
theorem agreement_equivalence {N : Type} {L : N → Type} (S : N → Finset P) (p : P) :
    Equivalence (isComparisonPoint (L := L) S p) :=
  ⟨fun _ _ _ => rfl, fun h n hn => (h n hn).symm, fun h h' n hn => (h n hn).trans (h' n hn)⟩

theorem prod_equivalence {R : Y → Y → Prop} {R' : Y' → Y' → Prop} (h : Equivalence R)
    (h' : Equivalence R') : Equivalence fun a b : Y × Y' => R a.1 b.1 ∧ R' a.2 b.2 :=
  ⟨fun _ => ⟨h.refl _, h'.refl _⟩, fun e => ⟨h.symm e.1, h'.symm e.2⟩,
    fun e e' => ⟨h.trans e.1 e'.1, h'.trans e.2 e'.2⟩⟩

section combinedTensor
variable {N : Type} [Fintype N] [DecidableEq N] (L : N → Type) [∀ n, Fintype (L n)]
  (S : N → Finset P)

def combinedTensor : (P → ∀ n, L n) → ℚ := weightedProductSum (fun _ : ∀ n, L n => 1) fun p l x => indicator2 (isComparisonPoint S p x l)

omit [DecidableEq P] in
theorem multiCopy_eq_bigTensor : combinedTensor L S = bigTensor (X := fun n (_ : P) => L n) fun n => equalityTensor (L n) (S n) := by
  refine Eq.trans ?_ (bigTensor_unweightedProductSum fun n p (l x : L n) => indicator2 (p ∈ S n → x = l)).symm
  simp only [combinedTensor, isComparisonPoint, prod_boolIndicator]

variable [∀ n, Nonempty (L n)]

theorem multiCopy_ne_zero : combinedTensor L S ≠ 0 := by
  rw [multiCopy_eq_bigTensor]; exact bigTensor_ne_zero fun n => copy_ne_zero (S n)

theorem val_multiCopy (F : Flat) (y : P → EuclideanPlane) :
    F.val (mkLabeled (combinedTensor L S) y) = ∑ n, halfSupportIntegral2 (y '' S n) * Real.log (Fintype.card (L n)) := by
  rw [multiCopy_eq_bigTensor, F.bigTensor]
  · exact sum_congr rfl fun n _ => val_copy F (S n) y
  · exact fun n => copy_ne_zero (S n)

end combinedTensor

end AuxiliaryTheory.PlanarValuation.TensorGrowth
