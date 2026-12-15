/- Reading edition
Proves additivity of relative indices along nested images. Shows adding repeated nodes
enlarges form spans and the ℓ-adic relative index of evaluated images is at least a
valuation times the dimension gain.
-/

module
public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.ZeroEstimates.P.PadicValuationWeightsFromLocalDefect

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section

namespace ZetaTheory.Probabilistic.FormSpanRelative

open AuxiliaryTheory AuxiliaryTheory.LocalModels

theorem rel_map_eq {A : ArithmeticModel} (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ)
    {X Y Z : A.M.Sub ι} (hXY : X ≤ Y) (hYZ : Y ≤ Z) :
    (A.pl ℓ).T.rel ((A.placeImage ℓ Z).map t) ((A.placeImage ℓ X).map t) =
      (A.pl ℓ).T.rel ((A.placeImage ℓ Z).map t) ((A.placeImage ℓ Y).map t) +
        (A.pl ℓ).T.rel ((A.placeImage ℓ Y).map t) ((A.placeImage ℓ X).map t) := by
  have hb01 := (A.placeImage ℓ).monotone hYZ
  have hMono := (A.placeImage ℓ).monotone hXY
  have hsplit := MeasuredSystem.rel_eq_rel_sup_add_rel_inf (A.pl ℓ).T.toMeasuredSystem
    (SubmoduleModel.Sub.map_mono2 t (hMono.trans hb01)) ((A.placeImage ℓ Y).map t)
  rw [sup_eq_left.2 (SubmoduleModel.Sub.map_mono2 _ hb01), sup_eq_right.2 (SubmoduleModel.Sub.map_mono2 _ hMono),
    inf_eq_right.2 (SubmoduleModel.Sub.map_mono2 _ hb01), inf_eq_left.2 (SubmoduleModel.Sub.map_mono2 _ hMono)] at hsplit
  exact hsplit

theorem formSpan_mono_and_rel_lower {A : ArithmeticModel} {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : E.IsAdapted (intPairToRat p)) (ℓ : Nat.Primes) (d : ℕ) (v : Fin k) (m : Multiset (Fin k)) (r : ℕ) :
    ZeroEstimates.formSpan2 E.toData2 (d + 1) m (d + 1) ≤
        ZeroEstimates.formSpan2 E.toData2 (d + 1) (m + Multiset.replicate r v) (d + 1) ∧
      ENNReal.ofReal (padicValInt ℓ (E.u v p) *
          (FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 (d + 1) (m + Multiset.replicate r v) (d + 1)) -
            FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 (d + 1) m (d + 1)))) ≤
        (A.pl ℓ).T.rel ((A.placeImage ℓ (ZeroEstimates.formSpan2 E.toData2 (d + 1) (m + Multiset.replicate r v) (d + 1))).map
            (evalRow p (d + 1)))
          ((A.placeImage ℓ (ZeroEstimates.formSpan2 E.toData2 (d + 1) m (d + 1))).map (evalRow p (d + 1))) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨hle, hrel⟩ := ih
    have hcons : m + Multiset.replicate (r + 1) v = v ::ₘ (m + Multiset.replicate r v) := by
      rw [Multiset.replicate_succ, Multiset.add_cons]
    rw [hcons]
    have hRankLe : ZeroEstimates.formSpan2 E.toData2 (d + 1) (m + Multiset.replicate r v) (d + 1) ≤
        ZeroEstimates.formSpan2 E.toData2 (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1) :=
      ZeroEstimates.formSpan_le_cons E.toData2 (by omega) v
    refine ⟨hle.trans hRankLe, ?_⟩
    have hFieldStep := ZeroEstimates.padicVal_mul_dim_step_le_rel_evalRow E hp hoff ℓ d v (m + Multiset.replicate r v)
    rw [rel_map_eq ℓ (evalRow p (d + 1)) hle hRankLe]
    have e1 : (padicValInt ℓ (E.u v p) : ℝ) *
        (FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1)) -
          FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 (d + 1) m (d + 1))) =
        padicValInt ℓ (E.u v p) *
          (FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 (d + 1) (v ::ₘ (m + Multiset.replicate r v)) (d + 1)) -
            FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 (d + 1) (m + Multiset.replicate r v) (d + 1))) +
        padicValInt ℓ (E.u v p) *
          (FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 (d + 1) (m + Multiset.replicate r v) (d + 1)) -
            FiniteRankModel.size2 (ZeroEstimates.formSpan2 E.toData2 (d + 1) m (d + 1))) := by ring
    rw [e1]
    exact ENNReal.ofReal_add_le.trans (add_le_add hFieldStep hrel)

end ZetaTheory.Probabilistic.FormSpanRelative
