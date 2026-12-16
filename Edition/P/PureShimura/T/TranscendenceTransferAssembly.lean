/- Reading edition
Combines adjoint pair, operator and tensor inputs to derive a transcendence transfer
statement between analytic data.
-/

import P.PureShimura.Z.ZilberPinkReductionStatements
import P.PureShimura.S.SpecialisationAndTranscendenceDimension

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords.stepFiber
open MvPolynomial Set
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (ImportedModel coordForm hSegment embed2 gradingPoly transcendenceRank2 indepModIdeal)

theorem eval2 : RelativeBasisReduction := by
  intro hAdjointPairs hkAddTwo tensor A A' B κ κ' _ _ X X' Y j θ θ' η 𝒯 familyPrime M M' o h Z W z w s
  obtain ⟨𝒮, N⟩ := stateAt M M' o h
  have hMemProd : ∀ x y, j x y ∈ W → x ∈ X ∧ y ∈ X' := fun x y u => (h x y).1.1 (w.1.choose_spec.2.le u).1
  obtain ⟨z₀, hz0Mem⟩ := w.2.1
  obtain ⟨x₀, y₀, rfl⟩ := o z₀
  obtain ⟨⟨a, b⟩, habNe⟩ := Function.ne_iff.1 (N.ne _ ((h _ _).1.2 (hMemProd _ _ hz0Mem)))
  obtain ⟨p, e, -⟩ := ((hkAddTwo _ _ Y η 𝒮 N).2 (a, b)).1 W w ⟨_, hz0Mem, habNe⟩
  have hExistsNe : ∃ x ∈ Z, θ x a ≠ 0 := ⟨x₀, s _ _ hz0Mem, left_ne_zero_of_mul (((h _ _).2 _).symm.trans_ne habNe)⟩
  rw [(tensor _ _ Y η 𝒮 N).2 W _ w ⟨_, hz0Mem, habNe⟩, (tensor _ _ X θ 𝒯 M).2 Z a z hExistsNe]
  have hEmbedMul : ∀ x y, embed2 η (a, b) (j x y) = fun p => embed2 θ a x p.1 * embed2 θ' b y p.2 := fun x y => funext fun p => by
    simp only [embed2, (h x y).2, mul_div_mul_comm]
  have mp : ∀ G, G ∈ hSegment η (a, b) W ↔ ∀ x y, j x y ∈ W → θ x a ≠ 0 ∧ θ' y b ≠ 0 →
      aeval (fun p : κ × κ' => embed2 θ a x p.1 * embed2 θ' b y p.2) G = 0 := fun G => ⟨fun u x y v t => hEmbedMul x y ▸ u _ ⟨_, ⟨v, ((h x y).2 _).trans_ne
    (mul_ne_zero_iff.2 t)⟩, rfl⟩, fun u => forall_mem_image.2 fun τ v => by
      obtain ⟨x, y, rfl⟩ := o τ
      exact hEmbedMul x y ▸ u x y v.1 (mul_ne_zero_iff.1 (((h x y).2 _).symm.trans_ne v.2))⟩
  generalize hSegment η (a, b) W = P at p e mp
  have r1 : ∀ x, θ x a ≠ 0 → embed2 θ a x a = 1 := fun _ t => div_self t
  have r2 : ∀ y, θ' y b ≠ 0 → embed2 θ' b y b = 1 := fun _ t => div_self t
  obtain ⟨r, m, c, i, D, hDenom, c1, c2, hFinBranch, slotLabels⟩ := exists_product_ideal_fibre_bound hAdjointPairs p (a := a) (b := b) fun p => (mp _).2 fun x y _ t => by
    simp only [map_sub, map_mul, aeval_X, r1 x t.1, r2 y t.2, mul_one, one_mul, sub_self]
  obtain ⟨n, H, H1, H2⟩ := exists_homogeneous_nonvanishing D (a, b)
  replace H2 : ∀ x y, eval (η (j x y)) H ≠ 0 ↔ (θ x a ≠ 0 ∧ θ' y b ≠ 0) ∧
      aeval (fun p : κ × κ' => embed2 θ a x p.1 * embed2 θ' b y p.2) D ≠ 0 := fun x y => by rw [H2, ← hEmbedMul, (h x y).2, mul_ne_zero_iff, ← (h x y).2 (a, b)]; rfl
  have ev := fun x y (u : j x y ∈ W \ {τ ∈ Y | eval (η τ) H = 0}) => (H2 x y).1 fun v => u.2 ⟨(h _ _).1.2 (hMemProd _ _ u.1), v⟩
  refine ⟨m, c, {τ ∈ Y | eval (η τ) H = 0}, ⟨{fun τ => eval (η τ) H}, singleton_subset_iff.2 ⟨n, H, H1, fun _ => trivial, rfl⟩, by simp⟩,
    fun u => hDenom ((mp D).2 fun x y v t => not_not.1 fun d => (H2 x y).2 ⟨t, d⟩ (u v).2), c2.trans (Nat.add_le_add_right
      (((hAdjointPairs _ _ (((hkAddTwo _ _ X θ 𝒯 M).2 a).1 Z z hExistsNe).1).1 r).2 ⟨i, fun Q u => c1 Q ((mp _).2 fun x y v t => ?_)⟩) m), fun x y u => ?_,
    fun m0 x S u v => ?_⟩
  · have := u _ ⟨x, ⟨s x y v, t.1⟩, rfl⟩
    rw [aeval_rename] at this ⊢
    simpa only [Function.comp_def, r2 y t.2, mul_one] using this
  · obtain ⟨t, d⟩ := ev x y u
    obtain ⟨P', p', hBoundedDefinable, hScalarsFormula, hDeltaLe⟩ := hFinBranch _ (fun G v => (mp G).1 v x y u.1 t) d
    simp only [r1 x t.1, r2 y t.2, mul_one, one_mul] at hScalarsFormula hDeltaLe
    obtain ⟨f1, f2, hfSpec⟩ := prime_ideal_subvariety_dim hkAddTwo tensor M' p' (hMemProd x y u.1).2 t.2 (fun Q v => by
      rw [← (aeval_rename_slice Q a (r1 x t.1)).1]
      refine hDeltaLe _ ((mp _).2 fun x' y' v' t' => ?_)
      rw [(aeval_rename_slice Q a (r1 x' t'.1)).2]
      exact v _ ⟨y', ⟨(hMemProd x' y' v').2, t'.2⟩, rfl⟩) hScalarsFormula
    refine ⟨_, f1, f2, fun τ v => e.le ⟨(h _ _).1.2 ⟨(hMemProd x y u.1).1, v.1⟩, fun G g k g' => ?_⟩, hBoundedDefinable.trans hfSpec.ge⟩
    rw [funext (h x τ).2]
    exact (homogeneous_specialize g' (θ x) t.1).2 _ (v.2 _ (hDeltaLe G g) _ (homogeneous_specialize g' (θ x) t.1).1)
  · have t := fun y : S => ev x y (u y.2)
    rw [← Fintype.card_coe]
    refine slotLabels m0 S (fun y p => embed2 θ a x p.1 * embed2 θ' b y p.2) (fun y y' g => Subtype.ext (v _ y.2 _ y'.2 (orthogonal_of_ratio_eq (t y).1.2 (t y').1.2
      fun k => ?_))) (fun y G g => (mp G).1 g x y (u y.2).1 (t y).1) (fun y y' i => ?_) fun y => (t y).2
    · exact mul_left_cancel₀ ((r1 x (t y).1.1).trans_ne one_ne_zero) (congrFun g (a, k))
    · simp only [r2 _ (t _).1.2]
end PureShimura2.FiniteCoords.stepFiber
