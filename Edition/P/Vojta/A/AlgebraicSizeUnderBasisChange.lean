/- Reading edition
Bounds the cardinality of an algebraically independent family algebraic over another
independent family and derives a change of basis size estimate from a transcendence bound.
-/

module
public import P.Vojta.E.EffectiveSpanBoundReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

namespace ScalarExtensionEquiv

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hgg : g ≤ g')
    (h : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hdeg, hsum⟩, hRealization⟩ := h
  exact ⟨H, hH, ⟨hdeg.trans hgg, hsum.trans (Nat.pow_le_pow_right two_pos hgg)⟩, hRealization⟩

theorem is_algebraic_adjoin_of_alg_of_size8 {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {x : K} {g : ℕ} (h : AlgOfSize2 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, hRealization⟩ := h
  by_contra hx
  have hind := (hy.option_iff_transcendental x).mpr hx
  have hMapEq12 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := by
    apply hind
    rw [map_zero, aeval_map_algebraMap]
    exact hRealization
  exact hH (map_injective _ (algebraMap ℤ ℚ).injective_int (hMapEq12.trans (map_zero _).symm))

theorem card_le_of_independent_algebraic {τ ι K : Type} [Fintype τ] [Fintype ι] [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {z : ι → K} (hz : AlgebraicIndependent ℚ z)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) (z i)) : Fintype.card ι ≤ Fintype.card τ := by
  have hsub : Set.range z ⊆ (AlgebraicIndependent.matroid ℚ K).closure (Set.range y) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact halg i
  have hle := (AlgebraicIndependent.matroid_indep_iff.mpr hz.to_subtype_range).encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq, hz.injective.encard_range] at hle
  have hle' := hle.trans ((AlgebraicIndependent.matroid ℚ K).eRk_le_encard _)
  rw [hy.injective.encard_range, ENat.card_eq_coe_fintype_card, ENat.card_eq_coe_fintype_card] at hle'
  exact_mod_cast hle'

end ScalarExtensionEquiv

open ScalarExtensionEquiv in
theorem change_of_transcendence_basis2 : ScalarExtensionEquivOfTranscendenceBound := by
  intro G hG E g τ' _ y' x hcard hFrameCond hx
  obtain ⟨hτ, hτ', hy'⟩ := hFrameCond
  refine hG E (g + 1) (Option τ') (fun o => o.elim x y') ⟨by omega, by simp; omega, ?_⟩ ?_
  · rintro (_ | i)
    · exact alg_of_size_mono2 (Nat.le_succ g) hx
    · exact alg_of_size_mono2 (Nat.le_succ g) (hy' i)
  · intro hind
    have h := card_le_of_independent_algebraic E.indep hind (by
      rintro (_ | i)
      · exact is_algebraic_adjoin_of_alg_of_size8 E.indep hx
      · exact is_algebraic_adjoin_of_alg_of_size8 E.indep (hy' i))
    simp only [Fintype.card_option] at h
    omega

end ArithmeticCore.V.Vojta.Size2
