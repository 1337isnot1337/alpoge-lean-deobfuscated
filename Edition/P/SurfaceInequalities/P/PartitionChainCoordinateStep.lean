/- Reading edition
Derives a further statement from the arithmetic inputs, integral model, and generator data
by choosing partition chain coordinates for a nonzero section tuple.
-/

import P.SurfaceInequalities.M.MultiplicativeLogFunctions

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Inter

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem partition_chain_step : SectionGaugeStep := by
  intro k l hF hG hN L Ω F _ _ _ _ _ _ t ht ι _ s hs0 b
  have hC := k.saturated_of_lift_base
  obtain ⟨X⟩ := k.nonempty_frame3 (Ω := Ω) (F := F)
  obtain ⟨Φ, hs⟩ := exists_finset_containing_section_ratios hs0
  obtain ⟨S, M, hM', hΦ, -⟩ := l.pairWitness L Ω F t ht X b Φ
  have hM := hM'.pre
  obtain ⟨f1, -, hF1, -⟩ := hF L Ω F t ht ι s hs0
  obtain ⟨g1, -, -, hBasisSpec11, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have n1 := hN L Ω F t ht X b S M hM ι s Φ hs hΦ
  refine ⟨fun c => ?_, fun n => ⟨?_, fun φ hφ => ⟨(n1 n φ hφ).2, fun x => ?_, fun Φ σ hs hσ => ?_⟩⟩⟩
  · rw [(n1 1 _ (by simpa using hF1 c)).1]
    refine Finset.sup_le fun i _ => div_le_one_of_le₀ ?_ zero_le'
    simp only [Nat.cast_one, zpow_one, (hBasisSpec11 i).2]
    refine (M.v i).map_sum_le fun e _ => ?_
    rw [map_mul, hM.ext]
    exact (mul_le_of_le_one_left' (b.valuation_algebra_map_le_one12 _)).trans
      (Finset.le_sup (f := fun e => M.v i (s e)) (Finset.mem_univ e))
  · exact ((l.one L Ω F t ht X b S M hM _ (((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n).1).2.2.2.2.2 _
      (hC.finiteDim Ω F _)).congr fun φ hφ => (n1 n φ hφ).1.symm
  · rcases eq_or_ne φ 0 with rfl | h0
    · have := x.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul 0
      rw [map_zero] at this
      simp [this]
    obtain ⟨c, -, c2, hC2⟩ := (n1 n φ hφ).2 h0
    obtain ⟨r1, r2, -⟩ := (l.rings L Ω F t ht X b S M hM).1 x
    obtain ⟨i, a, ha, e⟩ := hC2 _ r2
    obtain ⟨a1, a2⟩ := (r1 a).1 ha
    have hp := x.uniformizer_ne_zero4 hC.valNeZero
    have a3 : x.OrderAtLeast3 0 (s i / x.uniformizer5 ^ low s x) := by
      have := x.bounded_mul67 hC.existence3 ((f1 x).2.1 i) (b := x.uniformizer5 ^ (-low s x)) (m := -low s x) (Or.inr (by
        rw [x.order_zpow2 hC.existence3 hp, x.order_uniformizer hC.valNeZero, mul_one]))
      rwa [add_neg_cancel, zpow_neg, ← div_eq_mul_inv] at this
    have hDeg := x.regular_pow3 hC a3 n
    rw [← c2, show φ / x.uniformizer5 ^ (n * low s x) = c • (a * (s i / x.uniformizer5 ^ low s x) ^ n) by
      rw [e, mul_comm (n : ℤ), zpow_mul, zpow_natCast, div_pow, smul_div_assoc, mul_div_assoc],
      x.val_smul2 hC c (by simpa using x.bounded_mul67 hC.existence3 a1 hDeg),
      x.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul a1 hDeg, x.val_pow2 hC a3, map_mul, map_mul, map_pow]
    exact mul_le_mul_right ((mul_le_of_le_one_left' a2).trans (pow_le_pow_left₀ zero_le'
      (Finset.le_sup (f := fun e => b.1 (x.val (s e / x.uniformizer5 ^ low s x))) (Finset.mem_univ i)) n)) _
  · obtain ⟨S, M, r, hM, hΦ, hr⟩ := hσ.2.2 b
    obtain ⟨g1, -, -, hBasisSpec11, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
    have n1 := hN L Ω F t ht X b S M hM ι s Φ hs hΦ
    have p := fun n i => ((((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n).2.2 i).2.2
    have hOne := (l.one L Ω F t ht X b S M hM _ g1).2.2.1
    have hr' : ∀ i, M.v i σ / componentGeneratorSize M (branchGenerator2 M s) i = r := fun i => by
      rw [hr i, ← (hBasisSpec11 i).2, mul_div_cancel_right₀ _ (hOne i)]
    have := S.pos
    have hm : σ * φ ∈ riemannRochSpace2 Ω ((n + 1) • poleDivisor Ω s) := (hC.spaceMono Ω F _ _).2 fun x => by
      have := x.bounded_mul67 hC.existence3 ((hC.spaceMono Ω F _ _).1 hσ.2.1 x) ((hC.spaceMono Ω F _ _).1 hφ x)
      rwa [succ_nsmul', Finsupp.add_apply, neg_add]
    rw [(n1 _ _ hm).1, (n1 1 σ (by simpa using hσ.2.1)).1, (n1 n φ hφ).1]
    simp only [normalizedSectionSize, p]
    simp only [zpow_natCast, pow_one, hr', Finset.sup_const Finset.univ_nonempty, NNReal.mul_finset_sup,
      map_mul, pow_succ' _ n, mul_div_mul_comm]

end ArithmeticCore.BogomolovMiyaokaYauTheory.Inter
