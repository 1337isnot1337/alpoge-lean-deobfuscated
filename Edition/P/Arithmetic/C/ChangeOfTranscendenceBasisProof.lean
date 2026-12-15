/- Reading edition
Shows an algebraically independent family of the same length is a transcendence basis and
that bounded size transfers to a new basis of bounded elements with one growth step.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
public import P.Arithmetic.E.EffectiveValuationAndModelConditions
public import P.Arithmetic.C.ChangeOfTranscendenceBasis

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

namespace ChangeOfTranscendenceBasis

theorem is_transcendence_basis_of_same_card {K : Type} [Field K] [CharZero K] {n : ℕ} {z z' : Fin n → K} (hz : IsTranscendenceBasis ℚ z)
    (hz' : AlgebraicIndependent ℚ z') : IsTranscendenceBasis ℚ z' :=
  hz'.isTranscendenceBasis_of_trdeg_le_of_finite hz.cardinalMk_eq_trdeg.symm.le

theorem algOfSize_change_base {a : ℕ} {G : ℕ → ℕ} (hG : ShiftChainCondition a G) {K : Type} [Field K] [CharZero K] {n : ℕ}
    {z y : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) (hy : IsTranscendenceBasis ℚ y) {g : ℕ}
    (hyg : ∀ l, AlgOfSize2 g z (y l)) {x : K} (hx : AlgOfSize2 g z x) : AlgOfSize2 (G g) y x := by
  haveI := hy.isAlgebraic
  exact (hG.field K n z hz hn).base g (Fin n) y x hy.1 hyg hx (Algebra.IsAlgebraic.isAlgebraic x)

end ChangeOfTranscendenceBasis

theorem change_of_transcendence_basis : ChangeOfTranscendenceBasis := by
  intro a G G' hChainData g K _ _ n z z' hSpan hz' hzExtra
  have hG : ShiftChainCondition a G := hChainData.1
  obtain ⟨hz, hn, s, hs, w, hw, hgen⟩ := hSpan
  have hb : IsTranscendenceBasis ℚ z' := ChangeOfTranscendenceBasis.is_transcendence_basis_of_same_card hz hz'
  have hb' : IsTranscendenceBasis ℚ z := hz
  have fwd : ∀ h, g ≤ h → ∀ x, AlgOfSize2 h z x → AlgOfSize2 (G h) z' x := fun h hgh x hx =>
    ChangeOfTranscendenceBasis.algOfSize_change_base hG hz hn hb (fun l => alg_of_size_mono2 hgh (hzExtra l)) hx
  have hzRel : ∀ l, AlgOfSize2 (G (g + 1)) z' (z l) := fun l =>
    fwd (g + 1) (by omega) (z l) (alg_of_size_mono2 (by omega) (ProofSteps.ChangeOfTranscendenceBasis.algOfSize_self z l))
  have one : ∀ h, G h ≤ G' h := fun h => show G^[1] h ≤ G' h from hChainData.le (by norm_num) le_rfl
  refine ⟨⟨hb, hn, s, hs, w, fun l => alg_of_size_mono2 (one g) (fwd g le_rfl (w l) (hw l)), hgen⟩,
    fun h hh x => ⟨fun hx => alg_of_size_mono2 (one h) (fwd h hh x hx), fun hx => ?_⟩⟩
  have hSuccLeG : h + 1 ≤ G (h + 1) := hG.le_growth_iterate 1 (h + 1)
  have hSizeGG : AlgOfSize2 (G (G (h + 1))) z x :=
    ChangeOfTranscendenceBasis.algOfSize_change_base hG hb hn hb' (g := G (h + 1))
      (fun l => alg_of_size_mono2 (hG.mono (by omega)) (hzRel l)) (alg_of_size_mono2 (by omega) hx)
  have hSuccLeGh : h + 1 ≤ G h := by have := hG.val_add_le h; omega
  exact alg_of_size_mono2 ((hG.mono (hG.mono hSuccLeGh)).trans (show G^[3] h ≤ G' h from hChainData.le (by norm_num) le_rfl))
    hSizeGG

end ArithmeticCore.EffectiveTranscendence
