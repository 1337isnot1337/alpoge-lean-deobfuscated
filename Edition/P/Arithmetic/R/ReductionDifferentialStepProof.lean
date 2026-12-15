/- Reading edition
Proves that reduction commutes with differentials on reduction models, together with the
companion vertex property. Both parts are derived from the ground structure and its
auxiliary hypothesis.
-/

import P.Arithmetic.L.LocalModelSkeletonStatements
import P.Arithmetic.R.ResidueOrdersAndOrderSums
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.LocalData

open Module
open scoped NNReal Classical

theorem reduction_differential_holds : ReductionDifferentialStep := by
  intro G hG
  constructor
  · intro L Ω F _ _ _ _ _ _ t hB X b S M hM i
    have hV := hM.toIsReductionModel
    obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
    obtain ⟨hz, le⟩ := h1 _ _ (h2 S _ hV i).1
    choose up hValLe33 hReductionBound using hV.evaluate3 i
    have key : ∀ f, M.v i f ≤ 1 → M.red i (X.D (up (M.red i f)) / X.D (M.z i)) = M.red i (X.D f / X.D (M.z i)) :=
      fun f hf => by
        rw [hV.red_eq_red_iff ((le _).trans (hValLe33 _)) ((le _).trans hf), ← sub_div, ← map_sub]
        exact (le _).trans_lt ((hV.red_eq_red_iff (hValLe33 _) hf).1 (hReductionBound _))
    have int : ∀ y, M.v i (X.D (up y) / X.D (M.z i)) ≤ 1 := fun y => (le _).trans (hValLe33 y)
    let δ : Derivation L (S.K i) (S.K i) := Derivation.mk'
      { toFun := fun y => M.red i (X.D (up y) / X.D (M.z i))
        map_add' := fun y y' => by
          have := key _ (hV.val_add_le_one2 (hValLe33 y) (hValLe33 y'))
          rwa [hV.mulLe _ _ _ (hValLe33 y) (hValLe33 y'), hReductionBound, hReductionBound, map_add, add_div,
            hV.mulLe _ _ _ (int y) (int y')] at this
        map_smul' := fun c y => by
          have := key (algebraMap L Ω c • up y) (by rw [hV.val_smul3]; exact mul_le_one' (b.valuation_algebra_map_le_one12 c) (hValLe33 y))
          rwa [hV.reduce_algebraMap_smul (b.valuation_algebra_map_le_one12 c) (hValLe33 y), hReductionBound, Derivation.map_smul, smul_div_assoc,
            hV.reduce_algebraMap_smul (b.valuation_algebra_map_le_one12 c) (int y), ← Algebra.smul_def, ← Algebra.smul_def] at this }
      fun y y' => by
        have := key _ (hV.val_mul_le_one2 (hValLe33 y) (hValLe33 y'))
        rwa [hV.addLe _ _ _ (hValLe33 y) (hValLe33 y'), hReductionBound, hReductionBound, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div,
          mul_div_assoc, mul_div_assoc, hV.mulLe _ _ _ (hV.val_mul_le_one2 (hValLe33 y) (int y')) (hV.val_mul_le_one2 (hValLe33 y') (int y)),
          hV.addLe _ _ _ (hValLe33 y) (int y'), hV.addLe _ _ _ (hValLe33 y') (int y), hReductionBound, hReductionBound] at this
    have hx : δ (S.X i).x = 1 := by
      have := key _ (hV.frame i).1
      rwa [(hV.frame i).2, div_self hz, hV.red_one] at this
    have e := G.saturated_of_lift_base.valInv L _ (S.X i).D δ _ (S.X i).hD
    rw [hx, one_smul] at e
    intro f hf
    rw [← e, GaussianRayAgreement.reduceQuotientByDerivPow, zpow_one]
    exact (key f hf).symm
  · intro L Ω F _ _ _ _ _ _ t hB X b S M hM i
    obtain ⟨h1, h2⟩ := hG L Ω F t hB X b
    obtain ⟨g, -, hgSpec⟩ := h2 S _ hM.toIsReductionModel i
    refine ⟨fun f hf hn => ⟨hgSpec f hf hn, ?_⟩, g, (h1 _ _ g).1⟩
    have le : ∀ z f, IsGaussValuation2 b.1 (M.v i) z → M.v i f ≤ 1 → M.v i (X.D f) ≤ M.v i (X.D z) := fun z f hz hf => by
      have := ((h1 _ _ hz).2 f).trans hf
      rwa [map_div₀, div_le_one₀ (by simpa [pos_iff_ne_zero] using (h1 _ _ hz).1)] at this
    exact le_antisymm (le _ _ g hf) (le _ _ (hgSpec f hf hn) g.apply_eq_one.le)

end ArithmeticCore.ValuedFunctionFields.LocalData
