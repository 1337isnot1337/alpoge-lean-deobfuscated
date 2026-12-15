/- Reading edition
Proves an input statement for derivation frames using vanishing order multiplicativity,
additive valuation, the value at zero and further valuation facts from the standing
context.
-/

import P.Arithmetic.D.DerivedImageProgramStatements
import P.Arithmetic.T.TensorBoxesOrthonormalFramesAndDivisorWeights

namespace ArithmeticCore.ValuedFunctionFields.riemannRoch

open Module TensorProduct
open scoped NNReal Classical

theorem derivation_frame_input_holds : PlaceComparisonStep := by
  intro hc hD k F _ _ _ _ X hg Q
  have hM := hc.existence3
  have hA := hc.dualSpan
  have hC := hc.valZero
  have hV := hc.valMul
  have hjInj : Function.Injective Q.j := Q.j.toRingHom.injective
  have derivation_det_ne_zero : ∀ f : F, f ≠ 0 → Q.j f ≠ 0 := fun f hf h => hf (hjInj (h.trans (map_zero Q.j).symm))
  have hRationalPair : ∀ P' P, Q.LiesOverPlace P' P → Q.Y.K P' = X.K P ∧ ¬Q.IsRegularOnSecondFactor P' ∧
      ∀ f, P.OrderAtLeast3 0 f → P'.val (Q.j f) = algebraMap k Q.Φ (P.val f) := by
    intro P' P hab
    have hab' : ∀ f, P'.order3 (Q.j f) = P.order3 f := hab
    have hz := P.order_uniformizer hc.valNeZero
    have hFiberAux := P.uniformizer_ne_zero4 hc.valNeZero
    have hz' : P'.order3 (Q.j P.uniformizer5) = 1 := (hab' _).trans hz
    refine ⟨?_, ?_, ?_⟩
    · rw [hc.valSub2 _ _ Q.Y P' _ hz', Q.frame.2, hab', hc.valSub2 k F X P _ hz]
    · intro hm
      have hm' : ∀ f, P'.OrderAtLeast3 0 (Q.j f) := hm
      have h1 := hm' P.uniformizer5⁻¹
      have h2 : P'.order3 (Q.j P.uniformizer5⁻¹) = -1 := by rw [hab', P.valuation_order_inv hM hFiberAux, hz]
      rcases h1 with h1 | h1
      · exact derivation_det_ne_zero _ (inv_ne_zero hFiberAux) h1
      · omega
    · intro f hf
      apply P'.val_eq_measure hM hA hC hV
      have h1 := P.sub_val_upperTail hV hf
      have he : Q.j f - algebraMap Q.Φ Q.G (algebraMap k Q.Φ (P.val f)) =
          Q.j (f - algebraMap k F (P.val f)) := by
        rw [map_sub, AlgHom.commutes, IsScalarTower.algebraMap_apply k Q.Φ Q.G]
      rw [he]
      rcases h1 with h1 | h1
      · left; rw [h1, map_zero]
      · right; rw [hab']; exact h1
  have hSquarefreeVanish : ∀ P', Q.IsRegularOnSecondFactor P' → ∀ f, P'.order3 (Q.j f) = 0 := by
    intro P' hm f
    have hm' : ∀ f, P'.OrderAtLeast3 0 (Q.j f) := hm
    by_cases hf : f = 0
    · rw [hf, map_zero, P'.valuation_order_zero]
    · have h1 := (P'.upperTail_iff_of_ne_zero (derivation_det_ne_zero f hf)).1 (hm' f)
      have h2 := (P'.upperTail_iff_of_ne_zero (derivation_det_ne_zero _ (inv_ne_zero hf))).1 (hm' f⁻¹)
      rw [map_inv₀, P'.valuation_order_inv hM (derivation_det_ne_zero f hf)] at h2
      omega
  have hKNonneg4 : ∀ P', Q.IsRegularOnSecondFactor P' → 0 ≤ Q.Y.K P' := by
    intro P' hm
    have hm' : ∀ f, P'.OrderAtLeast3 0 (Q.j f) := hm
    have hz := P'.order_uniformizer hc.valNeZero
    have hDz := Frame.derivation_ne_zero_of_order_one3 hC hc.valMul2 hc.valInv Q.Y P' hz
    have hx : P'.OrderAtLeast3 0 Q.Y.x := by rw [Q.frame.1]; exact hm' X.x
    have h1 := ((hD Q.Φ Q.G Q.Y P' _ hz).2 Q.Y.x hx).1 1
    have h2 : ((Q.Y.D P'.uniformizer5)⁻¹ • Q.Y.D)^[1] Q.Y.x = (Q.Y.D P'.uniformizer5)⁻¹ := by
      rw [Function.iterate_one, Derivation.smul_apply, Q.Y.hD, smul_eq_mul, mul_one]
    rw [h2, P'.upperTail_iff_of_ne_zero (inv_ne_zero hDz), P'.valuation_order_inv hM hDz] at h1
    rw [hc.valSub2 _ _ Q.Y P' _ hz]
    omega
  obtain ⟨up, hUp⟩ : ∃ up : Place5 k F → Place5 Q.Φ Q.G, ∀ P, Q.LiesOverPlace (up P) P :=
    ⟨fun P => Classical.choose (Q.above P).exists, fun P => Classical.choose_spec (Q.above P).exists⟩
  have upperSet_chartData_eq_closure : ∀ P P', Q.LiesOverPlace P' P → P' = up P := fun P P' h => (Q.above P).unique h (hUp P)
  have restrictPlace_tower_eq : ∀ P' P₁ P₂, Q.LiesOverPlace P' P₁ → Q.LiesOverPlace P' P₂ → P₁ = P₂ := by
    intro P' P₁ P₂ h₁ h₂
    have h₁' : ∀ f, P'.order3 (Q.j f) = P₁.order3 f := h₁
    have h₂' : ∀ f, P'.order3 (Q.j f) = P₂.order3 f := h₂
    apply Place5.ext_of_valuation_subring_eq
    ext f
    rw [hc.hMemIff k F P₁ f, hc.hMemIff k F P₂ f]
    unfold Place5.OrderAtLeast3
    rw [← h₁' f, ← h₂' f]
  have hKZero : ∀ P', Q.IsRegularOnSecondFactor P' → Q.Y.K P' = 0 := by
    have hDegEq : Q.Y.K.indexWeight = X.K.indexWeight := by
      rw [hc.degreeAdd _ _ Q.Y, hc.degreeAdd k F X, Q.genus_eq]
    have hsplit := Finset.sum_filter_add_sum_filter_not Q.Y.K.support (fun P' => ∃ P, Q.LiesOverPlace P' P)
      (fun P' => Q.Y.K P')
    have hFilterEq : Q.Y.K.support.filter (fun P' => ∃ P, Q.LiesOverPlace P' P) = X.K.support.image up := by
      ext P'
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_image]
      constructor
      · rintro ⟨h0, P, hP⟩
        refine ⟨P, ?_, (upperSet_chartData_eq_closure P P' hP).symm⟩
        rwa [← (hRationalPair P' P hP).1]
      · rintro ⟨P, hP, rfl⟩
        exact ⟨by rwa [(hRationalPair _ P (hUp P)).1], P, hUp P⟩
    have hDegX : X.K.indexWeight = ∑ P ∈ X.K.support, X.K P := rfl
    have hDegY : Q.Y.K.indexWeight = ∑ P' ∈ Q.Y.K.support, Q.Y.K P' := rfl
    have hsum : ∑ P' ∈ X.K.support.image up, Q.Y.K P' = X.K.indexWeight := by
      rw [Finset.sum_image (fun P₁ _ P₂ _ h => restrictPlace_tower_eq _ P₁ P₂ (hUp P₁) (by rw [h]; exact hUp P₂)), hDegX]
      exact Finset.sum_congr rfl fun P _ => (hRationalPair _ P (hUp P)).1
    have hRestZero : ∑ P' ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.LiesOverPlace P' P), Q.Y.K P' = 0 := by
      rw [hFilterEq, hsum] at hsplit
      linarith
    have hnn : ∀ x ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.LiesOverPlace P' P), 0 ≤ Q.Y.K x := by
      intro x hx
      have hx' := (Finset.mem_filter.1 hx).2
      rcases Q.slot_optional_label_card_le x with ⟨P, hP⟩ | h
      · exact absurd ⟨P, hP⟩ hx'
      · exact hKNonneg4 x h
    intro P' hm
    by_contra hNonzero
    have hnot : ¬∃ P, Q.LiesOverPlace P' P := fun ⟨P, hP⟩ => (hRationalPair P' P hP).2.1 hm
    have hmem : P' ∈ Q.Y.K.support.filter (fun P' => ¬∃ P, Q.LiesOverPlace P' P) :=
      Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hNonzero, hnot⟩
    exact hNonzero ((Finset.sum_eq_zero_iff_of_nonneg hnn).1 hRestZero P' hmem)
  refine ⟨hRationalPair, fun P' hm => ⟨hKZero P' hm, ?_, hSquarefreeVanish P' hm, ?_⟩⟩
  · have hm' : ∀ f, P'.OrderAtLeast3 0 (Q.j f) := hm
    have hz := P'.order_uniformizer hc.valNeZero
    have hDz := Frame.derivation_ne_zero_of_order_one3 hC hc.valMul2 hc.valInv Q.Y P' hz
    have hx : P'.OrderAtLeast3 0 Q.Y.x := by rw [Q.frame.1]; exact hm' X.x
    obtain ⟨w, hw⟩ : ∃ w, w = Q.Y.x - algebraMap Q.Φ Q.G (P'.val Q.Y.x) := ⟨_, rfl⟩
    rw [← hw]
    have hw1 : P'.OrderAtLeast3 1 w := hw ▸ P'.sub_val_upperTail hV hx
    have hDw : Q.Y.D w = 1 := by rw [hw, map_sub, Q.Y.hD, Derivation.map_algebraMap, sub_zero]
    have hw0 : w ≠ 0 := fun h => by rw [h, map_zero] at hDw; exact zero_ne_one hDw
    have hwo : 1 ≤ P'.order3 w := (P'.upperTail_iff_of_ne_zero hw0).1 hw1
    have hDNorm : (((Q.Y.D P'.uniformizer5)⁻¹ • Q.Y.D).restrictScalars ℤ) P'.uniformizer5 = 1 := by
      show (Q.Y.D P'.uniformizer5)⁻¹ • Q.Y.D P'.uniformizer5 = 1
      rw [smul_eq_mul, inv_mul_cancel₀ hDz]
    have haw : (((Q.Y.D P'.uniformizer5)⁻¹ • Q.Y.D).restrictScalars ℤ) w = (Q.Y.D P'.uniformizer5)⁻¹ := by
      show (Q.Y.D P'.uniformizer5)⁻¹ • Q.Y.D w = _
      rw [hDw, smul_eq_mul, mul_one]
    have h3 := (((hD Q.Φ Q.G Q.Y P' _ hz).1 0 _ (goodApprox_zero_restrictScalars _)).2.2 (by rw [hDNorm]; exact one_ne_zero)
      (by rw [hDNorm, P'.order_one13 hM]) w (by omega)).2
    rw [haw, P'.valuation_order_inv hM hDz, ← hc.valSub2 _ _ Q.Y P' _ hz, hKZero P' hm] at h3
    omega
  · have hm' : ∀ f, P'.OrderAtLeast3 0 (Q.j f) := hm
    refine ⟨{ toFun := fun f => P'.val (Q.j f)
              map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_, commutes' := ?_ },
      fun f => rfl⟩
    · show P'.val (Q.j 1) = 1
      rw [map_one, ← map_one (algebraMap Q.Φ Q.G), P'.valuation_algebraMap_eq_one3 hM hA hC hV]
    · intro a b
      show P'.val (Q.j (a * b)) = P'.val (Q.j a) * P'.val (Q.j b)
      rw [map_mul, P'.val_mul50 hM hA hC hV (hm' a) (hm' b)]
    · show P'.val (Q.j 0) = 0
      rw [map_zero, ← map_zero (algebraMap Q.Φ Q.G), P'.valuation_algebraMap_eq_one3 hM hA hC hV]
    · intro a b
      show P'.val (Q.j (a + b)) = P'.val (Q.j a) + P'.val (Q.j b)
      rw [map_add, P'.val_add16 hM hA hC hV (hm' a) (hm' b)]
    · intro c
      show P'.val (Q.j (algebraMap k F c)) = algebraMap k Q.Φ c
      rw [AlgHom.commutes, IsScalarTower.algebraMap_apply k Q.Φ Q.G, P'.valuation_algebraMap_eq_one3 hM hA hC hV]

end ArithmeticCore.ValuedFunctionFields.riemannRoch
