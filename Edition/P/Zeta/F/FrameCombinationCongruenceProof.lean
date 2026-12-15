/- Reading edition
Proves tagged rows vanish at zero, recover entries at tags, stay primitive for frames, and
respect congruence modulo p^(m+1), concluding that frame combinations depend only on the
matrix modulo p^(m+1).
-/

module

public import P.Zeta.F.FrameCombinationLawStatements
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels

namespace RealizedCombinationCongruence

variable {p : ℕ} [Fact p.Prime]

theorem tagged_witt_row_apply2 {A : Type} [Fintype A] (r : A → WittRing2 p) (l : ℕ) :
    embedWittRow r l = ∑ k, if positiveIndexEmbedding A k = l then r k else 0 := by
  unfold embedWittRow
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem tagged_witt_row_zero2 {A : Type} [Fintype A] (r : A → WittRing2 p) : embedWittRow r 0 = 0 := by
  rw [tagged_witt_row_apply2]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : positiveIndexEmbedding A k ≠ 0 := by simp [positiveIndexEmbedding]
  simp [this]

theorem tagged_witt_row_tag_node3 {A : Type} [Fintype A] (r : A → WittRing2 p) (k : A) : embedWittRow r (positiveIndexEmbedding A k) = r k := by
  rw [tagged_witt_row_apply2, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(positiveIndexEmbedding A).injective.ne hb]
  · simp

theorem tagged_witt_row_congr_of_pow_dvd_sub {A : Type} [Fintype A] (n : ℕ) (r r' : A → WittRing2 p)
    (h : ∀ k, (p : WittRing2 p) ^ n ∣ r k - r' k) : (embedWittRow r).CompatibleOrder n (embedWittRow r') := by
  intro l
  rw [tagged_witt_row_apply2, tagged_witt_row_apply2, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem is_primitive_tagged_witt_row_of_frame3 {A σ : Type} [Fintype A] {w : Matrix σ A (WittRing2 p)} (hw : HasIndependentResidueRows w) (α : σ) :
    (embedWittRow (w α)).IsPrimitive3 := by
  have hConstCoeffNeZero : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hConstCoeffNeZero
  exact ⟨positiveIndexEmbedding A l, by rw [tagged_witt_row_tag_node3]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end RealizedCombinationCongruence

open RealizedCombinationCongruence in
theorem realized_combination_congr : RealizedCombinationCongruence := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have hLineSuccEq : ∀ α (j : Fin (m + 1)), R.Λ.line (embedWittRow (w α)) ((j : ℕ) + 1) =
      R.Λ.line (embedWittRow (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (tagged_witt_row_zero2 _) (tagged_witt_row_zero2 _) (is_primitive_tagged_witt_row_of_frame3 hw α) (by omega)
      (tagged_witt_row_congr_of_pow_dvd_sub _ _ _ (hc α))
  unfold realizedCombination
  simp only [hLineSuccEq]

end ZetaTheory.WittFrameConstruction.WittCoordinates2
