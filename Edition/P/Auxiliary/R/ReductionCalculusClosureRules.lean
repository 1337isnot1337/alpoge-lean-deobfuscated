/- Reading edition
Defines a reduction relation between polynomial-valued functions via bounded auxiliary
sums and proves closure under monotonicity, congruence, composition, retargeting,
multiplication, summation and finite products.
-/

module

public import P.Auxiliary.B.BoxSimulationBudgetsAndReductions

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ReductionCalculus
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.empty2

variable {ι ι' κ κ' μ : Type} {s s' a a' : ℕ}

def Reduces (s a : ℕ) (f : (ι → F) → LaurentPoly) (g : (κ → F) → LaurentPoly) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (L : (ι ⊕ A → F) → LaurentPoly) (r : (ι ⊕ A → F) → κ → F), card A ≤ a ∧
    hasPlainSizeBound s L ∧ (∀ x, IsSign (L x)) ∧ (∀ k, DependsOnOneCoord (r · k)) ∧
    ∀ x, f x = ∑ u : A → F, L (Sum.elim x u) * g (r (Sum.elim x u))

def GraphReduces (s a : ℕ) (φ : (ι → F) → μ → F) (g : (κ → F) → LaurentPoly) : Prop :=
  Reduces s a (fun x : ι ⊕ μ → F => indicator2 ((fun k => x (.inr k)) = φ fun i => x (.inl i))) g

def pair2 (f : (ι → F) → LaurentPoly) (g : (κ → F) → LaurentPoly) (x : ι ⊕ κ → F) : LaurentPoly :=
  f (fun i => x (.inl i)) * g fun i => x (.inr i)

def productCopies (Q : Type) [Fintype Q] (f : (ι → F) → LaurentPoly) (x : Q × ι → F) : LaurentPoly := ∏ q, f fun i => x (q, i)

lemma depends_on_one_coord_comp {f : (κ → F) → F} (hf : DependsOnOneCoord f) {r : (ι → F) → κ → F} (hr : ∀ k, DependsOnOneCoord (r · k)) :
    DependsOnOneCoord fun x => f (r x) :=
  let ⟨k, φ, e⟩ := hf; let ⟨i, ψ, e'⟩ := (hr k).map φ; ⟨i, ψ, fun x => (e _).trans (e' x)⟩

namespace Reduces
variable {f f' : (ι → F) → LaurentPoly} {g : (κ → F) → LaurentPoly} {g' : (κ' → F) → LaurentPoly}

lemma mono (H : Reduces s a f g) (h1 : s ≤ s') (h2 : a ≤ a') : Reduces s' a' f g :=
  let ⟨A, i, L, r, hA, hL, R⟩ := H; ⟨A, i, L, r, hA.trans h2, of_size_le hL h1, R⟩

lemma congr (H : Reduces s a f g) (e : ∀ x, f' x = f x) : Reduces s a f' g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, h⟩ := H; ⟨A, i, L, r, hA, hL, hs, hr, fun x => (e x).trans (h x)⟩

lemma of_dist_le2 [IsEmpty κ] (H : hasPlainSizeBound s f) (hf : ∀ x, IsSign (f x)) (hg : ∀ y, g y = 1) : Reduces s 0 f g := by
  refine ⟨Empty, inferInstance, fun x => f fun i => x (.inl i), fun _ => isEmptyElim, by simp,
    reindex_vars H Sum.inl, fun _ => hf _, isEmptyElim, fun x => ?_⟩
  simp [hg]

lemma comp (H : Reduces s a f g) (ρ : (ι' → F) → ι → F) (hρ : ∀ i, DependsOnOneCoord (ρ · i)) :
    Reduces s a (fun x => f (ρ x)) g :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  have hσ : ∀ j, DependsOnOneCoord fun y : ι' ⊕ A → F => Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr) j := by
    rintro (i | b)
    exacts [(hρ i).reindex2 _, .coord3 _]
  ⟨A, _, fun y => L (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)),
    fun y => r (Sum.elim (ρ (y ∘ .inl)) (y ∘ .inr)), hA, hasSizeBound.comp hL hσ,
    fun _ => hs _, fun k => depends_on_one_coord_comp (hr k) hσ, fun x => e (ρ x)⟩

lemma target (H : Reduces s a f g) (ρ : (κ → F) → κ' → F) (hρ : ∀ k, DependsOnOneCoord (ρ · k))
    (e' : ∀ y, g y = g' (ρ y)) :
    Reduces s a f g' :=
  let ⟨A, i, L, r, hA, hL, hs, hr, e⟩ := H
  ⟨A, i, L, fun x => ρ (r x), hA, hL, hs, fun k => depends_on_one_coord_comp (hρ k) hr,
    fun x => by simp [e, e']⟩

lemma mul (H : Reduces s a f g) (H' : Reduces s' a' f' g') :
    Reduces (s + s') (a + a') (fun x => f x * f' x) (pair2 g g') := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  obtain ⟨A', _, L', r', hA', hL', hs', hr', e'⟩ := H'
  refine ⟨A ⊕ A', inferInstance, fun y => L (y ∘ Sum.map id .inl) * L' (y ∘ Sum.map id .inr),
    fun y => Sum.elim (r (y ∘ Sum.map id .inl)) (r' (y ∘ Sum.map id .inr)),
    by simp; omega, hasSizeBound.mul (reindex_vars hL _) (reindex_vars hL' _),
    fun y => (hs _).mul (hs' _), ?_, fun x => ?_⟩
  · rintro (k | k)
    exacts [(hr k).reindex2 _, (hr' k).reindex2 _]
  · dsimp only
    rw [e, e', sum_mul_sum, sum_sum_type_fun]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp [Sum.elim_comp_map, pair2]
    ring

lemma sum2 [Fintype μ] {f : (ι ⊕ μ → F) → LaurentPoly} (H : Reduces s a f g) :
    Reduces s (card μ + a) (fun x => ∑ b, f (Sum.elim x b)) g := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  have h (x : ι → F) b u : (fun j => Sum.elim x (Sum.elim b u) (Equiv.sumAssoc ι μ A j))
      = Sum.elim (Sum.elim x b) u := by
    funext j; rcases j with (_ | _) | _ <;> rfl
  refine ⟨μ ⊕ A, inferInstance, fun y => L fun j => y (Equiv.sumAssoc ι μ A j),
    fun y => r fun j => y (Equiv.sumAssoc ι μ A j), by simp; omega,
    reindex_vars hL (Equiv.sumAssoc ι μ A), fun _ => hs _, fun k => (hr k).reindex2 (Equiv.sumAssoc ι μ A),
    fun x => ?_⟩
  simp only [e, sum_sum_type_fun, h]

lemma abelianProd (Q : Type) [Fintype Q] (H : Reduces s a f g) :
    Reduces (card Q * s) (card Q * a) (productCopies Q f) (productCopies Q g) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨Q × A, inferInstance, fun y => ∏ q, L (y ∘ Sum.map (q, ·) (q, ·)),
    fun y p => r (y ∘ Sum.map (p.1, ·) (p.1, ·)) p.2,
    by simpa using Nat.mul_le_mul_left _ hA,
    prod_uniform fun q => reindex_vars hL (Sum.map (q, ·) (q, ·)), fun _ => IsSign.abelianProd fun _ => hs _,
    fun p => (hr p.2).reindex2 (Sum.map (p.1, ·) (p.1, ·)), fun x => ?_⟩
  simp only [productCopies, e, Sum.elim_comp_map, ← prod_mul_distrib]
  rw [← sum_prod_pi, ← sum_uncurry]
  rfl

lemma lift_translation (T : ℕ) (H : Reduces s a f g) :
    ExactReduction s 0 a (fun x : BinaryVector T → ι → F => ∏ c, f (x c)) fun y => ∏ c, g (y c) := by
  obtain ⟨A, _, L, r, hA, hL, hs, hr, e⟩ := H
  refine ⟨A, _, fun x => ∏ c, L (x c), r, hA, hasFamilySizeWithAdvice.compare_of_coordinate_dependence hL, fun _ => IsSign.abelianProd fun _ => hs _, hr,
    fun x => ?_⟩
  simp only [e, ← sum_prod_pi, prod_mul_distrib]

lemma comp_extra_coord (H : Reduces s a f g) (ρ : (ι' ⊕ Unit → F) → ι → F) (hρ : ∀ i, DependsOnOneCoord (ρ · i)) :
    Reduces (1 + s) (1 + a) (fun x => f (ρ (Sum.elim x 0))) g := by
  have v : DependsOnOneCoord fun y : ι' ⊕ Unit → F => y (.inr ()) := .coord3 _
  have Z : Reduces 1 0 (fun y : ι' ⊕ Unit → F => indicator2 (y (.inr ()) = 0))
      fun _ : Empty → F => (1 : LaurentPoly) :=
    of_dist_le2 (atom_relation v v v fun b _ _ => b = 0) (fun _ => IsSign.indicator2 _) fun _ => rfl
  refine ((((Z.mul (H.comp ρ hρ)).sum2).target (fun y k => y (.inr k)) (fun k => .coord3 _)
    fun y => by simp [pair2]).mono le_rfl (by simp)).congr fun x => (sum_indicator_eq_mul_right (0 : Unit → F)
    fun b => f (ρ (Sum.elim x b))).symm.trans
    (sum_congr rfl fun b _ => ?_)
  rw [funext_iff, Unique.forall_iff]
  rfl

lemma pair_assoc_left {Extra : Type} {g'' : (Extra → F) → LaurentPoly} (H : Reduces s a f (pair2 g (pair2 g' g''))) :
    Reduces s a f (pair2 (pair2 g g') g'') :=
  H.target (fun y j => y (Equiv.sumAssoc κ κ' Extra j)) (fun _ => DependsOnOneCoord.coord3 _) fun y => by
    simp [pair2, mul_assoc]

lemma product_copies_succ {r : ℕ} (H : Reduces s a f (pair2 g (productCopies (Fin r) g))) :
    Reduces s a f (productCopies (Fin (r + 1)) g) :=
  H.target (fun y p => y (if h : p.1 = 0 then .inl p.2 else .inr (p.1.pred h, p.2)))
    (fun _ => .coord3 _) fun y => by simp [pair2, productCopies, Fin.prod_univ_succ]
end Reduces

lemma GraphReduces.use [Fintype μ] {φ : (ι → F) → μ → F} {f : (μ → F) → LaurentPoly} {g : (κ → F) → LaurentPoly}
    {g' : (κ' → F) → LaurentPoly} (H : GraphReduces s a φ g) (H' : Reduces s' a' f g') :
    Reduces (s + s') (card μ + (a + a')) (fun x => f (φ x)) (pair2 g g') :=
  (Reduces.sum2 (Reduces.mul H (H'.comp (fun x k => x (Sum.inr k)) fun k => .coord3 _))).congr
    fun x => (sum_indicator_eq_mul_right (φ x) f).symm

end
end AuxiliaryTheory.SignedSumProduct.ReductionCalculus
