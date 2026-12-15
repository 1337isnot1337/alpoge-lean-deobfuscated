/- Reading edition
Combines the function field property of the ultraproduct core with pointwise valuation
transfer to construct the required local data.
-/

import P.Arithmetic.P.PointValuationsOnUltraproductCores

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V Module Filter WithZero
open SmoothCurveData SmoothCurveData.WeightedCopyFamily Localization5
open scoped Classical
open UltraproductPointValuations

theorem local_data_of_point_valuation_transfer (h : WithUltraproductCore) : CurveHeightHypotheses.FieldProperties := by
  intro 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hl hc _ _ _ _ g hg M hM
  have := hM.fn
  choose π val using exists_refinement4 h.hCombination4 he hl hc hg hM
  have reg : ∀ P (z : M) w, z = ℓ w → ((π P).1 z ≤ 1 ↔ ∀ᶠ k in 𝒰, (P k).1 (w k) ≤ 1) := fun P z w => val P z w 0
  have surj : Function.Surjective π := fun Q => by
    obtain ⟨R, r1, r2⟩ := h.existsPoint 𝒰 E L K Ω e ℓ he hl hc inferInstance inferInstance M hM.fn
      Q.1.valuationSubring fun a => valuation_constant_le_one Q a
    have ex : ∀ k, ∃ P : Place2 (E k) (L k), R k ≠ ⊤ → ∀ f, f ∈ R k ↔ P.1 f ≤ 1 := fun k => by
      by_cases c : R k = ⊤
      · exact ⟨Classical.arbitrary _, fun a => (a c).elim⟩
      · exact (exists_place_of_valuation_subring (R k) c (r1 k)).imp fun _ a _ => a
    choose P hP using ex
    obtain ⟨u, hu⟩ := hl.1 (Q.u⁻¹ : M)
    have ne : ∀ᶠ k in 𝒰, u k ∉ R k := Ultrafilter.eventually_not.2 fun a => by
      have := r2 _ _ hu.symm a
      rw [Valuation.mem_valuationSubring_iff, map_inv₀, valuation_uniformizer, ← exp_neg, ← exp_zero, exp_le_exp] at this
      omega
    refine ⟨P, place_eq_of_valuation_subring_le fun z a => ?_⟩
    obtain ⟨w, hw⟩ := hl.1 z
    exact r2 z w hw.symm ((ne.and ((reg P z w hw.symm).1 a)).mono fun k c =>
      (hP k (fun t => c.1 (t ▸ trivial)) _).2 c.2)
  have inj : ∀ P P', π P = π P' ↔ ∀ᶠ k in 𝒰, P k = P' k := fun P P' => by
    refine ⟨fun a => by_contra fun c => ?_, fun a => place_eq_of_valuation_subring_le fun z b => ?_⟩
    · choose b hPoleBound b2 using fun k => exists_mem_exact_pole h.hCombination4 (P k) (n := 2 * g + 1) (by rw [hg]; omega)
      have := (reg P' ⟨_, mem_core_of_single_pole_bound hM hPoleBound⟩ b rfl).2 ((Ultrafilter.eventually_not.2 c).mono fun k d => by
        simpa [Finsupp.single_eq_of_ne' d] using mem_riemann_roch_iff_valuation_le.1 (hPoleBound k) (P' k))
      obtain ⟨k, d⟩ := ((reg P _ b rfl).1 (a ▸ this)).exists
      rw [b2, ← exp_zero, exp_le_exp] at d
      omega
    · obtain ⟨w, hw⟩ := hl.1 z
      exact (reg P' z w hw.symm).2 ((a.and ((reg P z w hw.symm).1 b)).mono fun k c => c.1 ▸ c.2)
  refine ⟨π, surj, inj, val, fun P z w hz => ?_, fun P z w n hz => ?_⟩
  · by_cases c : (π P).1 z ≤ 1
    · refine Place2.ev_eq_of_residue _ (DivisorTheory.lt_one_iff_le_exp_neg_one.2 ((val P _ (w - fun k => algebraMap _ _ ((P k).ev (w k))) _ ?_).2
        (((reg P z w hz).1 c).mono fun k a => DivisorTheory.lt_one_iff_le_exp_neg_one.1 ((P k).valuation_sub_ev_lt_one a))))
      rw [map_sub, ← hc, ← hz]
      rfl
    · rw [Place2.ev_eq_zero_of_one_lt _ (not_le.1 c), eq_comm, he.2]
      exact (Ultrafilter.eventually_not.2 fun a => c ((reg P z w hz).2 a)).mono fun k a => Place2.ev_eq_zero_of_one_lt _ (not_le.1 a)
  · have key : ∀ P', (π P').1 z ≤ exp ((n • point2 (π P)) (π P')) ↔
        ∀ᶠ k in 𝒰, (P' k).1 (w k) ≤ exp ((n • point2 (P k)) (P' k)) := fun P' => by
      refine (val P' z w _ hz).trans (eventually_congr ?_)
      by_cases c : π P = π P'
      · exact ((inj _ _).1 c).mono fun k a => by simp [c, a]
      · exact (Ultrafilter.eventually_not.2 fun a => c ((inj _ _).2 a)).mono fun k a => by
          simp [Finsupp.single_eq_of_ne' c, Finsupp.single_eq_of_ne' a]
    refine ⟨fun a => ?_, fun a => mem_riemann_roch_iff_valuation_le.2 fun Q => ?_⟩
    · have ex : ∀ k, ∃ P' : Place2 (E k) (L k), P'.1 (w k) ≤ exp ((n • point2 (P k)) P') → w k ∈ combinedStageValue (n • point2 (P k)) :=
        fun k => by
          by_cases c : w k ∈ combinedStageValue (n • point2 (P k))
          · exact ⟨P k, fun _ => c⟩
          · exact (not_forall.1 (mt mem_riemann_roch_iff_valuation_le.2 c)).imp fun _ b d => (b d).elim
      choose P' hP' using ex
      exact ((key P').1 (mem_riemann_roch_iff_valuation_le.1 a _)).mono hP'
    · obtain ⟨P', rfl⟩ := surj Q
      exact (key P').2 (a.mono fun k b => mem_riemann_roch_iff_valuation_le.1 b _)

end ArithmeticCore.Pipeline.CurveHeightHypotheses
