/- Reading edition
Shows that forcing coordinate agreement on enlarged position sets raises a flat valuation
by at most the half-support increase times log of the label alphabet size, including
weighted product-sum versions.
-/

module

public import P.Auxiliary.B.BooleanIndicatorWeightedProductSumsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TensorGrowth
variable {P H M B : Type} {X : P → Type} [Fintype P] [DecidableEq P]
  [∀ p, Fintype (X p)] [Fintype M]

omit [Fintype P] [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
def ConstantOnCoordinates (S : Finset P) (c : ∀ p, X p → M) (x : ∀ p, X p) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)

theorem val_agreement_insert_le (F : Flat) (y : P → EuclideanPlane) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M) {S : Finset P}
    (hS : S.Nonempty)    (hT : ∀ x, T x ≠ 0 → ConstantOnCoordinates S c x) (q : P) :
    F.val (mkLabeled (fun x => indicator2 (ConstantOnCoordinates (insert q S) c x) * T x) y) ≤
      F.val (mkLabeled T y) +
        (halfSupportIntegral2 (y '' (insert q S : Finset P)) - halfSupportIntegral2 (y '' S)) * Real.log (Fintype.card M) := by
  classical
  rw [← g_eq_halfSupport F y, ← g_eq_halfSupport F y]
  refine (F.upper_companion (RatRestricts.sub' (fun v a => (a, c v a)) fun x => ?_) y).trans
    (F.val_colorConstraint_le T y S hS c hT q)
  dsimp only
  rw [indicator2, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h u hu => h u (mem_insert_of_mem hu) q (mem_insert_self q S),
    fun h u hu v hWitness => ?_⟩ rfl rfl
  have e : ∀ w ∈ insert q S, c w (x w) = c q (x q) := fun w hw =>
    (mem_insert.1 hw).elim (fun h => h ▸ rfl) (h w)
  exact (e u hu).trans (e v hWitness).symm

theorem val_agreement_union_le (F : Flat) (y : P → EuclideanPlane) (T : (∀ p, X p) → ℚ) (c : ∀ p, X p → M)
    {S : Finset P}
    (hS : S.Nonempty) (hT : ∀ x, T x ≠ 0 → ConstantOnCoordinates S c x) (R : Finset P) :
    F.val (mkLabeled (fun x => indicator2 (ConstantOnCoordinates (R ∪ S) c x) * T x) y) ≤
      F.val (mkLabeled T y) +
        (halfSupportIntegral2 (y '' (R ∪ S : Finset P)) - halfSupportIntegral2 (y '' S)) * Real.log (Fintype.card M) := by
  induction R using Finset.induction_on with
  | empty =>
    have h1 : (fun x => indicator2 (ConstantOnCoordinates (∅ ∪ S) c x) * T x) = T := funext fun x => by
      by_cases h0 : T x = 0
      · simp [h0]
      · rw [empty_union, boolIndicator_of_true (hT x h0), one_mul]
    rw [h1, empty_union, sub_self, zero_mul, add_zero]
  | @insert a R ha ih =>
    have h1 := val_agreement_insert_le F y (fun x => indicator2 (ConstantOnCoordinates (R ∪ S) c x) * T x) c
      (hS.mono subset_union_right)
      (fun x hx => of_boolIndicator_ne_zero (left_ne_zero_of_mul hx)) a
    have h2 : (fun x => indicator2 (ConstantOnCoordinates (insert a (R ∪ S)) c x) * (indicator2 (ConstantOnCoordinates (R ∪ S) c x) * T x)) =
        fun x => indicator2 (ConstantOnCoordinates (insert a R ∪ S) c x) * T x := funext fun x => by
      rw [← mul_assoc, ← boolIndicator_and, insert_union, boolIndicator_congr (and_iff_left_of_imp fun h u hu v hWitness =>
        h u (mem_insert_of_mem hu) v (mem_insert_of_mem hWitness))]
    rw [h2, ← insert_union] at h1
    linarith

theorem val_agreement_family_le (F : Flat) (y : P → EuclideanPlane) (T : (∀ p, X p) → ℚ) (c : B → ∀ p, X p → M)
    {S S' : B → Finset P} (hS : ∀ b, (S b).Nonempty) (hTripleNormLimit : ∀ b, S b ⊆ S' b)
    (hT : ∀ x, T x ≠ 0 → ∀ b, ConstantOnCoordinates (S b) (c b) x)
    (β : Finset B) :
    F.val (mkLabeled (fun x => indicator2 (∀ b ∈ β, ConstantOnCoordinates (S' b) (c b) x) * T x) y) ≤
      F.val (mkLabeled T y) +
        (∑ b ∈ β, (halfSupportIntegral2 (y '' S' b) - halfSupportIntegral2 (y '' S b))) * Real.log (Fintype.card M) := by
  classical
  induction β using Finset.induction_on with
  | empty => simp
  | @insert a β ha ih =>
    have h1 := val_agreement_union_le F y (fun x => indicator2 (∀ b ∈ β, ConstantOnCoordinates (S' b) (c b) x) * T x) (c a) (hS a)
      (fun x hx => hT x (right_ne_zero_of_mul hx) a) (S' a)
    have h2 : (fun x => indicator2 (ConstantOnCoordinates (S' a) (c a) x) *
        (indicator2 (∀ b ∈ β, ConstantOnCoordinates (S' b) (c b) x) * T x)) =
        fun x => indicator2 (∀ b ∈ insert a β, ConstantOnCoordinates (S' b) (c b) x) * T x := funext fun x => by
      rw [boolIndicator_congr (forall_mem_insert _ _ _), boolIndicator_and, mul_assoc]
    rw [union_eq_left.2 (hTripleNormLimit a), h2] at h1
    rw [sum_insert ha]
    linarith

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem agreement_product_sum_eq [Fintype H] (w : H → ℚ) {f : ∀ p, H → X p → ℚ} {c : B → ∀ p, X p → M}
    {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty) (hTripleNormLimit : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) (x : ∀ p, X p) :
    weightedProductSum w (fun p h x => f p h x * indicator2 (∀ b, p ∈ S' b → c b p x = ζ b h)) x =
      indicator2 (∀ b, ConstantOnCoordinates (S' b) (c b) x) * weightedProductSum w f x := by
  unfold weightedProductSum
  dsimp only
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [prod_mul_distrib, prod_boolIndicator]
  by_cases h0 : ∏ p, f p h (x p) = 0
  · simp [h0]
  have key : (∀ p b, p ∈ S' b → c b p (x p) = ζ b h) ↔ ∀ b, ConstantOnCoordinates (S' b) (c b) x :=
    ⟨fun H b u hu v hWitness => (H u b hu).trans (H v b hWitness).symm, fun H p b hp => by
      obtain ⟨u, hu⟩ := hS b
      exact (H b p hp u (hTripleNormLimit b hu)).trans
        (hf b u hu h (x u) (prod_ne_zero_iff.1 h0 u (mem_univ u)))⟩
  rw [boolIndicator_congr key]
  ring

theorem val_agreement_product_sum_le [Fintype H] [Fintype B] (F : Flat) (y : P → EuclideanPlane) (w : H → ℚ)
    {f : ∀ p, H → X p → ℚ} (c : B → ∀ p, X p → M) {S S' : B → Finset P} (ζ : B → H → M)
    (hS : ∀ b, (S b).Nonempty) (hTripleNormLimit : ∀ b, S b ⊆ S' b)
    (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h) :
    F.val (mkLabeled (weightedProductSum w fun p h x => f p h x * indicator2 (∀ b, p ∈ S' b → c b p x = ζ b h)) y) ≤
      F.val (mkLabeled (weightedProductSum w f) y) +
        (∑ b, (halfSupportIntegral2 (y '' S' b) - halfSupportIntegral2 (y '' S b))) * Real.log (Fintype.card M) := by
  have h1 := val_agreement_family_le F y (weightedProductSum w f) c hS hTripleNormLimit (fun x hx b u hu v hWitness => by
    obtain ⟨h, -, hh⟩ := exists_ne_zero_of_sum_ne_zero hx
    have hp := prod_ne_zero_iff.1 (right_ne_zero_of_mul hh)
    exact (hf b u hu h _ (hp u (mem_univ u))).trans (hf b v hWitness h _ (hp v (mem_univ v))).symm) univ
  have h2 : (weightedProductSum w fun p h x => f p h x * indicator2 (∀ b, p ∈ S' b → c b p x = ζ b h)) =
      fun x => indicator2 (∀ b ∈ univ, ConstantOnCoordinates (S' b) (c b) x) * weightedProductSum w f x := funext fun x => by
    simp only [mem_univ, true_implies]
    exact agreement_product_sum_eq w hS hTripleNormLimit hf x
  rwa [h2]

omit [DecidableEq P] [∀ p, Fintype (X p)] [Fintype M] in
theorem ne_zero_of_agreement_sum_ne_zero [Fintype H] {w : H → ℚ} {f : ∀ p, H → X p → ℚ}
    {c : B → ∀ p, X p → M} {S S' : B → Finset P} {ζ : B → H → M} (hS : ∀ b, (S b).Nonempty)
    (hTripleNormLimit : ∀ b, S b ⊆ S' b) (hf : ∀ b, ∀ u ∈ S b, ∀ h x, f u h x ≠ 0 → c b u x = ζ b h)
    (h0 : (weightedProductSum w fun p h x => f p h x * indicator2 (∀ b, p ∈ S' b → c b p x = ζ b h)) ≠ 0) :
    weightedProductSum w f ≠ 0 := by
  intro h
  refine h0 (funext fun x => ?_)
  rw [agreement_product_sum_eq w hS hTripleNormLimit hf x, h]
  simp

end AuxiliaryTheory.PlanarValuation.TensorGrowth
