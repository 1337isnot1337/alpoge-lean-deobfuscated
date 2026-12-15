/- Reading edition
Bounds the sum of logarithmic ideal norms over finite places where a nonzero element is
smaller than a selected coordinate power.
-/

module
public import P.Consequences.L.LogFormGenericityAndHeightStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.HomogeneousGenericPoints
open NumberField MvPolynomial GeneratedCotangent2 IsDedekindDomain

private theorem finite_place_lt_iff_valuation_lt2 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (a c : F) :
    FinitePlace.mk v a < FinitePlace.mk v c ↔ v.valuation F a < v.valuation F c := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal := HeightOneSpectrum.one_lt_absNorm_nnreal v
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding',
    FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hN).lt_iff_lt

open Classical in
theorem sum_log_norm_le_log_numerator_support {F : Type} [Field F] [NumberField F] {r : ℕ} (z : Fin (r + 1) → F) {t : F} (ht : t ≠ 0)
    (e : ℕ) (S : Finset (FinitePlace F)) (c : FinitePlace F → Fin (r + 1)) (hS : ∀ w ∈ S, w t < w (z (c w)) ^ e) :
    ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ logCoordinateRadical z t e := by
  have hLogNormNonneg : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
    fun w => Real.log_nonneg <| by
      exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le
  set g : FinitePlace F → ℝ := fun w =>
    if ∃ b, w t < w (z b) ^ e then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0 with hg
  have hProdFormula : logCoordinateRadical z t e = ∑ᶠ w, g w := by
    let E : FinitePlace F ≃ HeightOneSpectrum (𝓞 F) :=
      ⟨FinitePlace.maximalIdeal, FinitePlace.mk, FinitePlace.mk_maximalIdeal,
        FinitePlace.maximalIdeal_mk⟩
    unfold logCoordinateRadical
    rw [← finsum_comp_equiv E]
    refine finsum_congr fun w => ?_
    have hw : FinitePlace.mk (E w) = w := FinitePlace.mk_maximalIdeal w
    have hc : (∃ b, (E w).valuation F t < (E w).valuation F (z b) ^ e) ↔ ∃ b, w t < w (z b) ^ e := by
      refine exists_congr fun b => ?_
      rw [← map_pow, ← finite_place_lt_iff_valuation_lt2, hw, map_pow]
    rw [finsum_eq_if]
    simp only [hg, hc]
    rfl
  have hsupp : (Function.support g).Finite := by
    have hT : ({w : FinitePlace F | w t ≠ 1} ∪
        ⋃ b ∈ {b | z b ≠ 0}, {w : FinitePlace F | w (z b) ≠ 1}).Finite :=
      (FinitePlace.hasFiniteMulSupport ht).union
        (Set.Finite.biUnion (Set.toFinite _) fun b hb => FinitePlace.hasFiniteMulSupport hb)
    refine hT.subset fun w hw => ?_
    obtain ⟨b, hb⟩ : ∃ b, w t < w (z b) ^ e := by
      by_contra h
      exact hw (if_neg h)
    by_contra hn
    simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_iUnion] at hn
    push_neg at hn
    obtain ⟨h1, h2⟩ := hn
    rw [h1] at hb
    by_cases hz : z b = 0
    · rw [hz, map_zero] at hb
      rcases Nat.eq_zero_or_pos e with he | he
      · rw [he, pow_zero] at hb
        exact lt_irrefl _ hb
      · rw [zero_pow he.ne'] at hb
        exact absurd hb (by norm_num)
    · rw [h2 b hz, one_pow] at hb
      exact lt_irrefl _ hb
  have hS' : ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) = ∑ w ∈ S, g w :=
    Finset.sum_congr rfl fun w hw => (if_pos ⟨c w, hS w hw⟩).symm
  rw [hProdFormula, hS', finsum_eq_sum_of_support_subset (s := S ∪ hsupp.toFinset) g
    (fun w hw => Finset.mem_coe.2 (Finset.mem_union_right _ (hsupp.mem_toFinset.2 hw)))]
  refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun w _ _ => ?_
  rw [hg]
  dsimp only
  split_ifs
  · exact hLogNormNonneg w
  · exact le_rfl

end ArithmeticResults.LogCotangent2.HomogeneousGenericPoints
