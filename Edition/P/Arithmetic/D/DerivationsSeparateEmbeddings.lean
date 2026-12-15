/- Reading edition
Computes the canonical order at a place from a unit derivative, descends places along
embeddings, and proves distinct embeddings of curve function fields are separated by some
compatible derivation.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

private theorem canonical_order_of_unit_derivative (cl : FunctionFieldInputs) (hD : LocalDerivationBehavior) {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]
    (Y : Frame k F) (R : Place5 k F) {t : F} (ht : Y.D t = 1) (h : R.order3 t ≠ 0) : Y.K R = R.order3 t - 1 := by
  have hz := R.order_uniformizer cl.valNeZero
  obtain ⟨h0, hK⟩ := Y.canonical_order_eq_neg_order_deriv cl.valZero cl.valMul2 cl.valInv cl.valSub2 R hz
  have := (((hD k F Y R _ hz).1 0 _ (goodApprox_zero_restrictScalars ((Y.D R.uniformizer5)⁻¹ • Y.D))).2.2 (by simp [h0])
    (by simp [h0, R.order_one13 cl.existence3]) t h).2
  rw [hK, ← R.valuation_order_inv cl.existence3 h0, ← this]
  simp [ht]

private theorem exists_place_restricting_order (cl : FunctionFieldInputs) {k F E : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field E]
    [Algebra k E] [IsCurveFunctionField k E] {x : F} (hx : ∀ c, x ≠ algebraMap k F c) (i : F →ₐ[k] E) (w : Place5 k E) :
    ∃ y : Place5 k F, (∀ f, w.OrderAtLeast3 0 (i f) ↔ y.OrderAtLeast3 0 f) ∧ ∀ f, y.OrderAtLeast3 1 f → w.OrderAtLeast3 1 (i f) := by
  have hNonzero : w.R.comap i.toRingHom ≠ ⊤ := fun h => by
    have all : ∀ f, w.OrderAtLeast3 0 (i f) := fun f =>
      (cl.hMemIff k E w _).1 (ValuationSubring.mem_comap.1 (h ▸ ValuationSubring.mem_top f))
    have h0 : i (x - algebraMap k F (w.val (i x))) ≠ 0 := (map_ne_zero i).2 (sub_ne_zero.2 (hx _))
    have h1 := w.sub_val_upperTail_one cl (all x)
    have h2 := all (x - algebraMap k F (w.val (i x)))⁻¹
    rw [← i.commutes, ← map_sub, w.upperTail_iff_of_ne_zero h0] at h1
    rw [map_inv₀, w.upperTail_iff_of_ne_zero (inv_ne_zero h0), w.valuation_order_inv cl.existence3 h0] at h2
    omega
  let y : Place5 k F := ⟨_, fun c => ValuationSubring.mem_comap.2 (by simpa using w.algebraMapMem c), hNonzero⟩
  have up : ∀ f, w.OrderAtLeast3 0 (i f) ↔ y.OrderAtLeast3 0 f := fun f => by
    rw [← cl.hMemIff, ← cl.hMemIff]
    rfl
  refine ⟨y, up, fun f hf => ?_⟩
  by_cases h0 : f = 0
  · exact Or.inl (by simp [h0])
  have h1 : i f ≠ 0 := by simpa using h0
  have := (up f⁻¹).not
  rw [map_inv₀, w.upperTail_iff_of_ne_zero (inv_ne_zero h1), y.upperTail_iff_of_ne_zero (inv_ne_zero h0), w.valuation_order_inv cl.existence3 h1,
    y.valuation_order_inv cl.existence3 h0] at this
  rw [y.upperTail_iff_of_ne_zero h0] at hf
  exact Or.inr (by omega)

theorem embeddings_separated_by_derivation : EmbeddingSeparationStep := by
  intro cl hD k F _ _ _ _ X E _ _ _ i θ hNonzero
  have hx : ∀ c, X.x ≠ algebraMap k F c := fun c h => by
    have := X.hD
    rw [h] at this
    simp at this
  have hx' : ∀ c, θ X.x ≠ algebraMap k E c := fun c h => hx c (θ.injective (h.trans (θ.commutes c).symm))
  obtain ⟨f, hf⟩ := DFunLike.ne_iff.1 hNonzero
  have hifNeZero : i f ≠ 0 := by
    rw [map_ne_zero]
    rintro rfl
    simp at hf
  obtain ⟨D, hD1⟩ := cl.valMul2 k E _ hx'
  let Y : Frame k E := ⟨θ X.x, D, hD1⟩
  have := cl.liftExt k E
  obtain ⟨w, hw⟩ := ((Y.K.support.finite_toSet.union (cl.finiteSupport2 k E _ (by simpa using hx' 0 : θ X.x ≠ 0))).union
    ((cl.finiteSupport2 k E _ hifNeZero).union (cl.finiteSupport2 k E _ (sub_ne_zero.2 hf)))).exists_notMem
  simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_setOf_eq, not_or, not_not] at hw
  obtain ⟨⟨hwFst, hwSnd⟩, hwMid, hwTail⟩ := hw
  obtain ⟨y, hyCond, hySpec⟩ := exists_place_restricting_order cl hx i w
  obtain ⟨y', hyPrimeCond, hyPrimeSpec⟩ := exists_place_restricting_order cl hx θ w
  refine ⟨y, fun d a a' ⟨hl, hp, hreg⟩ hi hθ => ?_⟩
  have hyPrimeNe : y' ≠ y := by
    rintro rfl
    have h := y'.sub_val_upperTail_one cl ((hyCond f).1 (Or.inr hwMid.ge))
    have := w.bounded_sub8 cl.existence3 cl.dualSpan (hySpec _ h) (hyPrimeSpec _ h)
    simp only [map_sub, AlgHom.commutes, sub_sub_sub_cancel_right, w.upperTail_iff_of_ne_zero (sub_ne_zero.2 hf)] at this
    omega
  have hl' : ExtendsDerivation d a' := fun c => by rw [← i.commutes, hi, hl c, i.commutes]
  have h1 := (w.upperTail_iff_of_ne_zero (sub_ne_zero.2 (hx' _))).1 (w.sub_val_upperTail_one cl (Or.inr hwSnd.ge))
  have h2 := canonical_order_of_unit_derivative cl hD Y w (t := θ X.x - algebraMap k E (w.val (θ X.x))) (by simp [Y, hD1]) (by omega)
  have h3 : y'.OrderAtLeast3 0 (a X.x) := ((hD k F X y' _ (y'.order_uniformizer cl.valNeZero)).1 d a hl).2.1 (hreg y' hyPrimeNe) _
    ((hyPrimeCond _).1 (Or.inr hwSnd.ge))
  have h4 := ((hD k E Y w (θ X.x - algebraMap k E (w.val (θ X.x))) (by omega)).1 d a' hl').2.1 (by
    rw [map_sub, hθ, hl']
    exact w.bounded_sub8 cl.existence3 cl.dualSpan ((hyPrimeCond _).2 h3) (w.ordGe_zero_algebraMap cl.valZero _)) (i y.uniformizer5)
    ((hyCond _).2 (Or.inr (by rw [y.order_uniformizer cl.valNeZero]; norm_num)))
  rw [hi, hyCond] at h4
  rcases h4 with h | h
  · rw [h, y.valuation_order_zero] at hp
    omega
  · omega

end ArithmeticCore.ValuedFunctionFields.riemannRoch
