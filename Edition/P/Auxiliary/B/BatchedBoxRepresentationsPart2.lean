/- Reading edition
Defines pointwise batched representations by gadget products with prescribed branch
counts, proves monotonicity, congruence, constant, product and linear-combination closure,
and converts them into one-step kernel approximations under admissible parameters.
-/

module
public import P.Auxiliary.K.KernelContractionControlledApprox
import P.Auxiliary.F.FiberWeightsAndCountedExpansions

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section

def batchedBoxRep (D i : ℕ) (p : GadgetParams) (u m : ℕ) {X A : Type} [Fintype A] (f : X → LaurentPoly) (f' : X → A → LaurentPoly)
    (n : X → A → Bool → ℕ) : Prop :=
  ∀ x, ∃ (Y U : Type) (_ : Fintype Y) (_ : Fintype U) (L : Y → LaurentPoly) (I : Y → U → Prop) (g : Y → U → TriState → LaurentPoly),
    card U ≤ u ∧ (∀ y, VarsInRange 0 i (L y)) ∧ ∑ y, norm2 D (L y) ≤ 2 ^ m ∧ (∀ y v, IsSplitGadget D i p (I y v) (g y v)) ∧
    f x = ∑ y, L y * ∏ v, indicator2 (I y v) ∧
    ∀ k : Bool → ℕ, ∑ y, L y * ∑ st : U → TriState, indicator2 (∀ c, #{v | st v = some c} = k c) * ∏ v, g y v (st v) =
      ∑ a, indicator2 (n x a = k) * f' x a

namespace batchedBoxRep
variable {D i u u' m m' : ℕ} {p : GadgetParams} {X X' A A' B J : Type} [Fintype A] [Fintype A'] [Fintype B] [Fintype J]
  {f : X → LaurentPoly} {f' : X → A → LaurentPoly} {n : X → A → Bool → ℕ}

private lemma boolIndicator_branchCounts_eq {U : Type} [Fintype U] (st : U → TriState) (k : Bool → ℕ) :
    (indicator2 (branchCounts st = k) : LaurentPoly) = indicator2 (∀ c, #{v | st v = some c} = k c) :=
  bool_indicator_congr funext_iff

private lemma sum_sigma_indicator_fst_eq {K Q : Type} [CommRing K] [Fintype Q] {Y : Q → Type} [∀ q, Fintype (Y q)] (q : Q)
    (F : ∀ q, Y q → K) : ∑ y : (Σ q, Y q), indicator2 (y.1 = q) * F y.1 y.2 = ∑ y, F q y := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single q]
  · simp
  · intro q' _ hq; simp [bool_indicator_of_false hq]
  · simp

private lemma norm_from_zero_bool_indicator_mul (P : Prop) (w : LaurentPoly) : norm2 D (indicator2 P * w) = indicator2 P * norm2 D w := by
  by_cases hP : P <;> simp [bool_indicator_of_true, bool_indicator_of_false, hP]

private lemma has_counted_expansion (h : batchedBoxRep D i p u m f f' n) (x : X) : hasCountedExpansion D i p (Fin u) m (f x) (f' x) (n x) := by
  obtain ⟨Y, U, _, _, L, I, g, hU, h1, h2, h3, h4, h5⟩ := h x
  refine hasCountedExpansion.fin ⟨Y, inferInstance, L, I, g, h1, h2, h3, h4, fun G => ?_⟩ hU
  have hT : equalFiberWeights (fun t : Y × (U → TriState) => branchCounts t.2) (fun t => L t.1 * ∏ v, g t.1 v (t.2 v)) (n x) (f' x) := by
    intro k
    have e := weighted_branch_sum_eq_sum_pairs L g fun h => indicator2 (h = k)
    beta_reduce at e
    rw [← h5 k, ← e]
    simp only [boolIndicator_branchCounts_eq]
  rw [weighted_branch_sum_eq_sum_pairs, hT.sum_mul_eq]
private lemma of_uniform_box {U : Type} [Fintype U] (hU : card U ≤ u) (h : ∀ x, hasCountedExpansion D i p U m (f x) (f' x) (n x)) :
    batchedBoxRep D i p u m f f' n := by
  intro x
  obtain ⟨Y, _, L, I, g, h1, h2, h3, h4, h5⟩ := h x
  refine ⟨Y, U, inferInstance, inferInstance, L, I, g, hU, h1, h2, h3, h4, fun k => ?_⟩
  simpa only [boolIndicator_branchCounts_eq] using h5 fun h => indicator2 (h = k)

lemma mono (h : batchedBoxRep D i p u m f f' n) (h1 : u ≤ u') (h2 : m ≤ m') : batchedBoxRep D i p u' m' f f' n := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU.trans h1, hL, hn.trans (pow_le_pow_right₀ one_le_two h2), hg, he, hk⟩
lemma congr (h : batchedBoxRep D i p u m f f' n) {g : X → LaurentPoly} {g' : X → A' → LaurentPoly} {n'} (e : ∀ x, g x = f x)
    (e' : ∀ x k, ∑ a, indicator2 (n' x a = k) * g' x a = ∑ a, indicator2 (n x a = k) * f' x a) : batchedBoxRep D i p u m g g' n' := by
  intro x
  obtain ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, he, hk⟩ := h x
  exact ⟨Y, U, _, _, L, I, g, hU, hL, hn, hg, (e x).trans he, fun k => (hk k).trans (e' x k).symm⟩
lemma one2 {I : X → Prop} {g : X → TriState → LaurentPoly} (h : ∀ x, IsSplitGadget D i p (I x) (g x)) :
    batchedBoxRep D i p 1 0 (fun x => indicator2 (I x)) g fun _ s c => if s = some c then 1 else 0 := by
  refine of_uniform_box (U := Unit) (by simp) fun x => ⟨Unit, inferInstance, fun _ => 1, fun _ _ => I x, fun _ _ => g x,
    fun _ => by simpa using VarsInRange.intCast2 (lo := 0) (hi := i) 1, by simp, fun _ _ => h x, by simp, fun G => ?_⟩
  rw [Fintype.sum_unique, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique Unit TriState) _ _ fun st => ?_
  simp only [Fintype.prod_unique, Equiv.funUnique_apply]
  congr 2
  funext c
  simp only [branchCounts, Finset.univ_unique, PUnit.default_eq_unit, Finset.filter_singleton]
  split_ifs <;> rfl
lemma const (he : ∀ x, VarsInRange 0 i (f x)) (hn : ∀ x, norm2 D (f x) ≤ 2 ^ m) :
    batchedBoxRep D i p 0 m f (fun x (_ : Unit) => f x) fun _ _ _ => 0 := by
  refine of_uniform_box (U := Empty) (by simp) fun x => ⟨Unit, inferInstance, fun _ => f x, fun _ v => v.elim,
    fun _ v => v.elim, fun _ => he x, by simpa using hn x, fun _ v => v.elim, by simp, fun G => ?_⟩
  have e : ∀ st : Empty → TriState, branchCounts st = fun _ => 0 := fun st => funext fun c => by simp [branchCounts]
  simp [e, mul_comm]
lemma abelianProd {f : J → X → LaurentPoly} {f' : J → X → A → LaurentPoly} {n : J → X → A → Bool → ℕ}
    (h : ∀ j, batchedBoxRep D i p u m (f j) (f' j) (n j)) :
    batchedBoxRep D i p (card J * u) (card J * m) (fun x => ∏ j, f j x) (fun x (a : J → A) => ∏ j, f' j x (a j))
      fun x a c => ∑ j, n j x (a j) c := by
  have e : (fun x (a : J → A) (c : Bool) => ∑ j, n j x (a j) c) = fun x a => ∑ j, n j x (a j) := by
    funext x a c; simp [Finset.sum_apply]
  rw [e]
  exact of_uniform_box (U := J × Fin u) (by simp) fun x => hasCountedExpansion.abelianProd fun j => has_counted_expansion (h j) x
lemma weighted_sum2 (h : batchedBoxRep D i p u m f f' n) (M : X' → B → LaurentPoly) (r : X' → B → X) (he : ∀ x b, VarsInRange 0 i (M x b))
    (hn : ∀ x, ∑ b, norm2 D (M x b) ≤ 2 ^ m') : batchedBoxRep D i p u (m' + m) (fun x => ∑ b, M x b * f (r x b))
      (fun x (a : B × A) => M x a.1 * f' (r x a.1) a.2) fun x a => n (r x a.1) a.2 :=
  of_uniform_box (U := Fin u) (by simp) fun x => hasCountedExpansion.weighted_sum2 (fun b => has_counted_expansion h (r x b)) (M x) (he x) (hn x)
theorem rw {Frame2 : Frame} {Z T : Type} [Fintype Z] [Fintype T] {h h' c σ : ℕ} {f : Z × T × T → LaurentPoly}
    {f' : Z × T × T → A → LaurentPoly} {n} (H : batchedBoxRep Frame2.D i p u m f f' n) (hF : Frame2.Flat i (i + 1) h')
    (hc : c + m + u * (p.m + 2) + Frame2.s ≤ h') (hp : p.AdmissibleScale h' u σ) :
    kernelApprox Frame2 h i 1 c (fun z a b => f (z, a, b))
      fun z a b => ∑ y, indicator2 (∀ c, n (z, a, b) y c ≤ σ) * f' (z, a, b) y := by
  have hN := fun q => has_counted_expansion H q
  unfold hasCountedExpansion at hN
  choose Y iY L I g hL hn hg he hG using hN
  refine (kernelApprox.split_gadget_step (Y := Σ q, Y q) (U := Fin u) hF (fun z a b y => indicator2 (y.1 = (z, a, b)) * L y.1 y.2)
    (fun _ _ _ y => I y.1 y.2) (fun _ _ _ y => g y.1 y.2) (fun z a b y => ?_) (fun z a b => ?_)
    (fun _ _ _ y v => hg y.1 y.2 v) (by simp) hc hp).congr (fun z a b => ?_) fun z a b => ?_
  · by_cases hy : y.1 = (z, a, b)
    · simpa [bool_indicator_of_true hy] using hL y.1 y.2
    · simpa [bool_indicator_of_false hy] using (VarsInRange.topPath : VarsInRange 0 i 0)
  · simp only [norm_from_zero_bool_indicator_mul]
    exact (sum_sigma_indicator_fst_eq (z, a, b) fun q y => norm2 Frame2.D (L q y)).trans_le (hn _)
  · simp only [mul_assoc]
    exact (he _).trans (sum_sigma_indicator_fst_eq (z, a, b) fun q y => L q y * ∏ v, indicator2 (I q y v)).symm
  · have h1 := hG (z, a, b) fun k => indicator2 (∀ c, k c ≤ σ)
    have h2 := sum_sigma_indicator_fst_eq (z, a, b) fun q y => L q y * ∑ st : Fin u → TriState, indicator2 (boundedBranchCounts σ st) * ∏ v, g q y v (st v)
    simp only [mul_assoc]
    exact h1.symm.trans h2.symm
end batchedBoxRep

end
end AuxiliaryTheory.SignedSumProduct
