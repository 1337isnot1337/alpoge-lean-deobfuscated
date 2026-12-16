/- Reading edition
Defines batchedBoxRep for weighted IsSplitGadget expansions with counted TriState
branches, proves product and sum closure via hasCountedExpansion, and under Flat,
AdmissibleScale, and c+m+u*(p.m+2)+s <= h' gives a branch-truncated kernelApprox.
-/

module

public import P.Auxiliary.C.ControlledApproximationOfKernelChains
import P.Auxiliary.W.WeightedExpansionsByBranchCounts

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section

def batchedBoxRep (D i : ℕ) (p : GadgetParams) (u m : ℕ) {X A : Type} [Fintype A] (f : X → LaurentPoly) (f' : X → A → LaurentPoly)
    (n : X → A → Bool → ℕ) : Prop :=
  ∀ x, ∃ (Y U : Type) (_ : Fintype Y) (_ : Fintype U) (L : Y → LaurentPoly) (I : Y → U → Prop) (g : Y → U → TriState → LaurentPoly),
    card U ≤ u ∧ (∀ y, VarsInRange 0 i (L y)) ∧ ∑ y, weightedCoeffNorm D (L y) ≤ 2 ^ m ∧ (∀ y v, IsSplitGadget D i p (I y v) (g y v)) ∧
    f x = ∑ y, L y * ∏ v, indicator2 (I y v) ∧
    ∀ k : Bool → ℕ, ∑ y, L y * ∑ st : U → TriState, indicator2 (∀ c, #{v | st v = some c} = k c) * ∏ v, g y v (st v) =
      ∑ a, indicator2 (n x a = k) * f' x a

namespace batchedBoxRep
variable {D i u u' m m' : ℕ} {p : GadgetParams} {X X' A A' B J : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype J]
  {f : X → LaurentPoly} {f' : X → A → LaurentPoly} {n : X → A → Bool → ℕ}

private lemma has_counted_expansion (h : batchedBoxRep D i p u m f f' n) (x : X) : hasCountedExpansion D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, hg, hf, hk⟩ := h x
  refine hasCountedExpansion.fin (U := U) ⟨Y, iY, L, I, g, hL, hn, hg, hf, fun G => ?_⟩ hU
  have hWeightedProduct : equalFiberWeights (fun t : Y × (U → TriState) => branchCounts t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v))
      (n x) (f' x) := by
    intro k
    rw [← hk, ← weighted_branch_sum_eq_sum_pairs L g fun c => indicator2 (c = k)]
    simp only [funext_iff, branchCounts]
  rw [weighted_branch_sum_eq_sum_pairs, hWeightedProduct.sum_mul_eq G]
private lemma of_uniform_box {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, hasCountedExpansion D i p U m (f x) (f' x) (n x)) :
    batchedBoxRep D i p u m f f' n := by
  intro x
  obtain ⟨Y, iY, L, I, g, hL, hn, hg, hf, hG⟩ := h x
  refine ⟨Y, U, iY, inferInstance, L, I, g, hU, hL, hn, hg, hf, fun k => ?_⟩
  rw [← hG fun c => indicator2 (c = k)]
  simp only [funext_iff, branchCounts]

lemma mono (h : batchedBoxRep D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : batchedBoxRep D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, g, hU, hL, hn, hRepresentation⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), hRepresentation⟩
lemma congr (h : batchedBoxRep D i p u m f f' n) {g : X → LaurentPoly} {g' : X → A' → LaurentPoly} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, indicator2 (n' x a = k) * g' x a = ∑ a, indicator2 (n x a = k) * f' x a) : batchedBoxRep D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, hf, hk⟩ := h x
  exact ⟨Y, U, iY, iU, L, I, t, hU, hL, hn, ht, (e x).trans hf, fun k => (hk k).trans (e' x k).symm⟩
lemma single_gadget {I : X → Prop} {g : X → TriState → LaurentPoly} (h : ∀ x, IsSplitGadget D i p (I x) (g x)) :
    batchedBoxRep D i p 1 0 (fun x => indicator2 (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine of_uniform_box (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => IsSign.one2.varsInRange, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit TriState) _ _ fun st => ?_
  have count : branchCounts st = fun c => if st default = some c then 1 else 0 :=
    funext fun c => by rw [branchCounts, card_filter, Fintype.sum_unique]
  rw [Fintype.prod_unique, count]
  rfl
lemma const (he : ∀ x, VarsInRange 0 i (f x)) (hn : ∀ x, weightedCoeffNorm D (f x) ≤ 2 ^ m) :
    batchedBoxRep D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine of_uniform_box (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, nofun, nofun,
    fun _ => he x, by simpa using hn x, nofun, by simp, fun G => ?_⟩
  have none (st : Empty → TriState) : branchCounts st = fun _ => 0 := funext fun c => by simp [branchCounts]
  simp [none, mul_comm]
lemma indexed_product {f : J → X → LaurentPoly} {f' : J → X → A → LaurentPoly} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, batchedBoxRep D i p u m (f j) (f' j) (n j)) :
    batchedBoxRep D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  refine of_uniform_box (U := J × Fin u) (by simp) fun x => ?_
  convert hasCountedExpansion.indexed_product fun j => (h j).has_counted_expansion x using 2
  funext c
  rw [Finset.sum_apply]
lemma weighted_sum2 (h : batchedBoxRep D i p u m f f' n) (M : X' → B → LaurentPoly) (r : X' → B → X) (he : ∀ x b, VarsInRange 0 i (M x b))
    (hn : ∀ x, ∑ b, weightedCoeffNorm D (M x b) ≤ 2 ^ m') : batchedBoxRep D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  of_uniform_box (U := Fin u) (by simp) fun x => hasCountedExpansion.weighted_sum2 (fun b => h.has_counted_expansion (r x b)) (M x) (he x) (hn x)
theorem rw {Frame2 : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → LaurentPoly}
    {f' : Z × T × T → A → LaurentPoly} {n} (H : batchedBoxRep Frame2.D i p u m f f' n) (hF : Frame2.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + Frame2.s ≤ h') (hp : p.AdmissibleScale h' u σ) :
    kernelApprox Frame2 h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, indicator2 (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  choose Y iY L I g hL hn hg hf hG using H.has_counted_expansion
  have fibre {K : Type} [AddCommMonoid K] (x : Z × T × T) (Φ : (Σ x, Y x) → K) (h0 : ∀ y, y.1 ≠ x → Φ y = 0) :
      ∑ y, Φ y = ∑ y, Φ ⟨x, y⟩ := by
    rw [Fintype.sum_sigma]
    exact Fintype.sum_eq_single x fun x' e => sum_eq_zero fun y _ => h0 ⟨x', y⟩ e
  refine (kernelApprox.split_gadget_step (Y := Σ x, Y x) (U := Fin u) (m := m) hF (fun z a b y => indicator2 (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => (IsSign.indicator2 _).varsInRange.mul (hL _ _))
    (fun z a b => ?_) (fun z a b y v => hg _ _ _) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · rw [fibre (z, a, b) _ fun y e => by rw [bool_indicator_of_false e, zero_mul, norm_zero]]
    simpa using hn (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [bool_indicator_of_false e, zero_mul, zero_mul]]
    simpa using hf (z, a, b)
  · rw [fibre (z, a, b) _ fun y e => by rw [bool_indicator_of_false e, zero_mul, zero_mul],
      ← hG (z, a, b) fun k => indicator2 (∀ c, k c ≤ σ)]
    simp only [boolIndicator_true, one_mul, boundedBranchCounts, branchCounts]
end batchedBoxRep

end
end AuxiliaryTheory.SignedSumProduct
