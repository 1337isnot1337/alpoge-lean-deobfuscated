/- Reading edition
Proves a compatibility statement for function fields and derivations after base change to
complex embeddings. The argument combines given bounds and generator hypotheses, and the
exact meaning depends on undefined predicates.
-/

import P.SurfaceInequalities.E.EmbeddingCompatibilityProductFormula
noncomputable section
namespace ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
open Module NumberField KaehlerDifferential SmoothCurveData
open Scheme (IsRegular3)
open scoped ENNReal NNReal
open embedding_compatibility_proof
theorem embedding_compatibility_proof : MatrixDescentInput := by
  intro hB hG hU E K _ _ _ _ hK d t m ht d1 hd hm L K' _ _ _ _ _ _ _ _ _ d' ha hd' hD' h hV n s γ γ' hs h1 h2 h3
  obtain ⟨⟨hK', ht'⟩, hFirst, hSecond⟩ := hU E K hK d t m ht d1 hd hm L K' d' ha hd' hD'
  have hdT : d' (algebraMap K K' t) = 1 := by rw [hd', d1, map_one]
  obtain ⟨f, hf, hsum⟩ := le_ack_five_factorial_add hB E L
  obtain ⟨hfin, hsum⟩ := hsum _ h3
  have key := hV n _ (fun w => (γ (w.comap (algebraMap E L))).map (algebraMap E L))
    (fun w => (γ' (f w)).map (algebraMap E L)) ((hSecond n s).1 hs)
    (fun w => ⟨by rw [det_map_eq]; exact (_root_.map_ne_zero _).2 (h1 _).1, fun i τ hτ => by
      rw [← (hG L K' hK' d' _ m ht' hdT hD' hm τ n _).1, (hSecond n s).2]
      refine ((hG E K hK d t m ht d1 hd hm (τ.comp (algebraMap E L)) n s).1 _).trans_le ((h1 _).2 i _ ?_)
      rw [← hτ, InfinitePlace.comap_mk]⟩)
    (fun w => ⟨by rw [det_map_eq]; exact (_root_.map_ne_zero _).2 (h2 _).1, fun i => by
      simp only [Matrix.map_apply, sum_algebra_map_smul_eq_algebra_map_sum]
      exact hFirst _ _ (hf w ▸ (h2 _).2 i)⟩) (by simpa only [det_map_eq] using hfin)
  simp only [det_map_eq] at key
  have e := TangentFrame.infinite_place_sum_holds E L fun v => Real.log (v (γ v).det)
  have : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite ℚ E L
  have hpos : (0 : ℝ) < finrank E L := by exact_mod_cast finrank_pos
  rw [hsum] at key
  refine le_of_mul_le_mul_left ?_ hpos
  rw [mul_add, ← e]
  exact key
end ArithmeticCore.BogomolovMiyaokaYauTheory.SchemeSetting2
