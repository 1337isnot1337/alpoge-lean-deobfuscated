/- Reading edition
Enumerates roots of bounded integer polynomials after specializing their parameters,
characterizes the resulting set for algebraically independent parameters, and bounds its
cardinality.
-/

module
public import P.Consequences.A.AbsoluteValueBoundsForSpecializedRoots
public import P.Consequences.P.PolynomialDetectingExceptionalTuples

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta CoordinateHeightReduction.ExceptionalPolynomialBox

namespace BoundedAlgebraicSizeCount

variable {K τ : Type} [Field K]

def specialise2 (y : τ → K) (H : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ τ H).map (aeval y).toRingHom

theorem eval_specialise (y : τ → K) (H : MvPolynomial (Option τ) ℤ) (a : K) :
    (specialise2 y H).eval a = aeval (fun o : Option τ => o.elim a y) H := by
  induction H using MvPolynomial.induction_on with
  | C n => simp [specialise2, optionEquivLeft_C]
  | add p q hp hq =>
    simp only [specialise2, map_add, Polynomial.map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p o hp =>
    simp only [specialise2, map_mul, Polynomial.map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem specialise_ne_zero_of_independent [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial (Option τ) ℤ}
    (hH : H ≠ 0) : specialise2 y H ≠ 0 := by
  have h0 : optionEquivLeft ℤ τ H ≠ 0 := fun h =>
    hH ((optionEquivLeft ℤ τ).injective (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ : ∃ k, (optionEquivLeft ℤ τ H).coeff k ≠ 0 := by
    by_contra h
    push_neg at h
    exact h0 (Polynomial.ext fun k => by rw [h k, Polynomial.coeff_zero])
  intro hs
  apply hk
  have h1 : aeval y ((optionEquivLeft ℤ τ H).coeff k) = 0 := by
    have := congrArg (fun p => Polynomial.coeff p k) hs
    simpa [specialise2, Polynomial.coeff_map] using this
  rw [← aeval_map_algebraMap ℚ] at h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [hy.eq_zero_of_aeval_eq_zero _ h1, map_zero])

open Classical in
def boundedRootSet [Fintype τ] (y : τ → K) (g : ℕ) : Finset K :=
  ((polynomialBox (Option τ) g).filter fun H => H ≠ 0 ∧ Bounded2 g H).biUnion fun H => (specialise2 y H).roots.toFinset

theorem mem_boundedRootSet_of_alg_of_size [CharZero K] [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {a : K}
    (ha : AlgOfSize2 g y a) : a ∈ boundedRootSet y g := by
  classical
  obtain ⟨H, hHNonneg, hErrorBound, hHLocal⟩ := ha
  unfold boundedRootSet
  refine Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨mem_polynomial_box_of_bounded hErrorBound, hHNonneg, hErrorBound⟩, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (specialise_ne_zero_of_independent hy hHNonneg), Polynomial.IsRoot, eval_specialise]
  exact hHLocal

theorem alg_of_size_of_mem_boundedRootSet [Fintype τ] {y : τ → K} {g : ℕ} {a : K} (ha : a ∈ boundedRootSet y g) : AlgOfSize2 g y a := by
  classical
  unfold boundedRootSet at ha
  obtain ⟨H, hH, ha⟩ := Finset.mem_biUnion.1 ha
  obtain ⟨-, hHNonneg, hErrorBound⟩ := Finset.mem_filter.1 hH
  rw [Multiset.mem_toFinset, Polynomial.mem_roots', Polynomial.IsRoot, eval_specialise] at ha
  exact ⟨H, hHNonneg, hErrorBound, ha.2⟩

theorem card_boundedRootSet_le [Fintype τ] (y : τ → K) (g : ℕ) :
    (boundedRootSet y g).card ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (Fintype.card τ + 1) * g := by
  classical
  unfold boundedRootSet
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ H ∈ (polynomialBox (Option τ) g).filter (fun H => H ≠ 0 ∧ Bounded2 g H), (specialise2 y H).roots.toFinset.card
      ≤ ∑ _H ∈ (polynomialBox (Option τ) g).filter (fun H => H ≠ 0 ∧ Bounded2 g H), g := by
        refine Finset.sum_le_sum fun H hH => ?_
        have hErrorBound := (Finset.mem_filter.1 hH).2.2
        refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ?_)
        refine Polynomial.natDegree_map_le.trans ?_
        rw [natDegree_optionEquivLeft]
        exact (degreeOf_le_totalDegree H none).trans hErrorBound.1
    _ ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (Fintype.card τ + 1) * g := by
        rw [Finset.sum_const, smul_eq_mul]
        refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
        simpa using polynomial_box_card_le (σ := Option τ) (e := g)

end BoundedAlgebraicSizeCount

open BoundedAlgebraicSizeCount SpecializedRootBound in
theorem bounded_algebraic_size_count : BoundedAlgebraicSizeCount := by
  classical
  intro G G' hIndexJ hT E g ι _ w hw hgen
  have hG := hIndexJ.1
  have hGrowthAux3 : Size2.BoxEstimates G := hT.1
  have two_le : ∀ x, 2 * x + 2 ≤ G x := fun x => by
    have h1 : (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 x
    nlinarith
  set S := boundedRootSet E.y g with hS
  set 𝒢 := S ∪ S.image (fun x : E.K => x⁻¹) with h𝒢
  have hgm : g ≤ G^[5] g := (Nat.le_add_right g 5).trans (add_le_iterate hG g 5)
  have hGAux2 : G g ≤ G^[5] g := by simpa using iterate_le_iterate_of_le5 hG g (show 1 ≤ 5 by norm_num)
  have hcard : 𝒢.card ≤ G^[5] g := by
    have h1 : S.card ≤ G^[4] g := by
      refine (card_boundedRootSet_le E.y g).trans ((polynomial_count_mul_le_iterate hG g _).trans ?_)
      rw [show G^[4] g = G^[3] (G g) from Function.iterate_succ_apply G 3 g]
      refine (hG.1.iterate 3) ?_
      have := hw.1
      have := two_le g
      omega
    have h2 : 2 * G^[4] g ≤ G^[5] g := by
      have := two_le (G^[4] g)
      rw [show G^[5] g = G (G^[4] g) from Function.iterate_succ_apply' G 4 g]
      omega
    calc 𝒢.card ≤ S.card + (S.image fun x : E.K => x⁻¹).card := Finset.card_union_le _ _
      _ ≤ S.card + S.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ G^[5] g := by omega
  have hFew : ∀ x ∈ 𝒢, AlgOfSize2 (G^[5] g) E.y x := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · exact alg_of_size_mono2 (alg_of_size_of_mem_boundedRootSet hx) hgm
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have haLe4 := alg_of_size_of_mem_boundedRootSet ha
      exact alg_of_size_mono2 (hGrowthAux3.1 E g a a haLe4 haLe4).2.2.2.1 hGAux2
  have hw2 : E.StructuralData (G^[5] g) w := ⟨hw.1.trans hgm, hw.2.1.trans hgm, fun l => alg_of_size_mono2 (hw.2.2 l) hgm⟩
  obtain ⟨h, hBoundAux5, hhNonneg2, hPoint4⟩ := hT.2.2.1 E (G^[5] g) ι w 𝒢 hw2 hgen ⟨hcard, hFew⟩
  have hGSixEstimate : G (G^[5] g) ≤ G' g := by
    have := iterate_le_lift_of_le_99 hIndexJ g (n := 6) (by norm_num)
    rwa [Function.iterate_succ_apply'] at this
  refine ⟨h, bounded_mono23 hBoundAux5 hGSixEstimate, hhNonneg2, fun F _ w' hs hw' => ?_⟩
  obtain ⟨z, hGeneratorsMem2, hzw⟩ := hPoint4 F w' hs hw'
  refine ⟨z, fun a ha => ?_, fun l => (hzw l).2⟩
  have haS : a ∈ S := mem_boundedRootSet_of_alg_of_size E.indep ha
  have hAbsLe : a ∈ z.A := hGeneratorsMem2 a (Finset.mem_union_left _ haS)
  refine ⟨hAbsLe, fun h0 hWitness => ?_⟩
  have hiAux : a⁻¹ ∈ z.A := hGeneratorsMem2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ haS))
  have hφ : z.φ ⟨a, hAbsLe⟩ * z.φ ⟨a⁻¹, hiAux⟩ = 1 := by
    rw [← map_mul, ← map_one z.φ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ h0)
  have hva : z.val a = z.φ ⟨a, hAbsLe⟩ := by simp [ArithmeticCore.V.RationalPoint2.val, hAbsLe]
  rw [hva] at hWitness
  rw [hWitness, zero_mul] at hφ
  exact zero_ne_one hφ

end ArithmeticResults.LogCotangent2
