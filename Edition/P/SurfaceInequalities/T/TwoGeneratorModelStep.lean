/- Reading edition
Derives a further structural statement from the arithmetic inputs and an integral model
hypothesis by extracting two generators with compatibility properties for padded section
tuples.
-/

import P.SurfaceInequalities.M.MultiplicativeLogFunctions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem two_generator_step : GaugeGeneratorStep := by
  intro k l hG L Ω F _ _ _ _ _ _ t ht X b S M hM ι _ s Φ hs hΦ n φ hφ
  obtain ⟨g1, g2, hgLeft, hgRight, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  obtain ⟨p1, p2, hProd⟩ := ((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n
  obtain ⟨-, hThreeLePow, hOneLeCo, hKCoLe, hCubicLe, -⟩ := l.one L Ω F t ht X b S M hM _ p1
  have hL : φ ∈ riemannRochSpace2 Ω (negativeWeightDivisor M (branchGenerator2 M s ^ (n : ℤ))) := by rwa [p2, g2, natCast_zsmul]
  have up : ∀ c : Ω, c ≠ 0 → normalizedSectionSize M (branchGenerator2 M s ^ (n : ℤ)) φ ≤ b.1 c →
      ∀ V, IsUnitBounded b.1 V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n) := fun c hc h V hV => by
    obtain ⟨β, hβ⟩ := l.centre L Ω F t ht X b S M hM V hV
    obtain ⟨i, hi⟩ := (hgLeft β).1
    have := (hKCoLe (c⁻¹ • φ)).2 ⟨Submodule.smul_mem _ _ hL, by
      rwa [hCubicLe, map_inv₀, inv_mul_le_iff₀ (pos_iff_ne_zero.2 ((map_ne_zero _).2 hc)), mul_one]⟩ β
    refine ⟨i, _, hβ _ this, ?_⟩
    rw [hi, Pi.pow_apply, zpow_natCast, div_mul_cancel₀ _ (pow_ne_zero n (g1.ne β)), smul_inv_smul₀ hc]
  have down : ∀ c : Ω, (∀ V, IsUnitBounded b.1 V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)) →
      normalizedSectionSize M (branchGenerator2 M s ^ (n : ℤ)) φ ≤ b.1 c := fun c h => Finset.sup_le fun i _ => by
    obtain ⟨e, a, ha, rfl⟩ := h (M.v i).valuationSubring fun a ha => by
      rwa [Valuation.mem_valuationSubring_iff, hM.ext]
    rw [div_le_iff₀ (pos_iff_ne_zero.2 (hOneLeCo i)), hM.toIsReductionModel.val_smul3, map_mul, map_pow, (hProd i).2.2, (hgRight i).2,
      zpow_natCast]
    exact mul_le_mul_right ((mul_le_of_le_one_left' ha).trans (pow_le_pow_left₀ zero_le'
      (Finset.le_sup (f := fun e => M.v i (s e)) (Finset.mem_univ e)) n)) _
  rcases eq_or_ne φ 0 with rfl | h0
  · have h1 : normalizedSectionSize M (branchGenerator2 M s ^ (n : ℤ)) (0 : F) = 0 := by simp [normalizedSectionSize]
    refine ⟨h1 ▸ le_antisymm (le_of_forall_gt_imp_ge_of_dense      fun r hr => ?_) zero_le', fun h => (h rfl).elim⟩
    obtain ⟨c, hc, hr'⟩ := (k.scaledPoint_property ht b).exists_small2 r hr
    exact le_trans (csInf_le (OrderBot.bddBelow _) (by exact ⟨c,   hc, rfl, up c hc (h1 ▸ zero_le')⟩)) hr'.le
  have := S.pos
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun i => M.v i φ / componentGeneratorSize M (branchGenerator2 M s ^ (n : ℤ)) i
  obtain ⟨P⟩ := (k.saturated_of_lift_base.liftExt L (S.K i)).nonempty
  obtain ⟨c, hc⟩ := ((k.underlying_model_of_model ht hM).valuationCondition i).2 (φ / (branchGenerator2 M s ^ (n : ℤ)) ⟨i, P⟩)
  have hc0 : c ≠ 0 := (map_ne_zero b.1).1 (hc ▸ (map_ne_zero _).2 (div_ne_zero h0 (p1.ne _)))
  have h1 : normalizedSectionSize M (branchGenerator2 M s ^ (n : ℤ)) φ = b.1 c := by
    rw [← hc, map_div₀, ← (hThreeLePow ⟨i, P⟩).2.2.1]
    exact hi
  have h2 : sectionGauge s n b.1 φ = b.1 c := IsLeast.csInf_eq ⟨⟨c, hc0, rfl, up c hc0 h1.le⟩, by
    rintro _ ⟨c', -, rfl, h⟩
    exact h1 ▸ down c' h⟩
  exact ⟨h2.trans h1.symm, fun _ => ⟨c, hc0, h2.symm, up c hc0 h1.le⟩⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
