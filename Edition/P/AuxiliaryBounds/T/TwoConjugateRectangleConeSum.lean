/- Reading edition
Reduces a finite cone sum for two conjugate rectangles to the binary sum of band and
truncated difference contributions, including the identity automorphism case.
-/

module
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.I.IntervalAndTowerStepRepresentations
public import P.AuxiliaryBounds.D.DecreasingProfileListSums
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.TwoConjugateConeSum
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem foldr_boxAdd_of_two_support {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type} [DecidableEq ι] (u : ι → X) {a b : ι}
    (hab : a ≠ b) : ∀ l : List ι, l.Nodup → (∀ i ∈ l, i ≠ a → i ≠ b → u i = 0) →
      (l.map u).foldr (· ⊞₂ ·) 0 = (if a ∈ l then u a else 0) ⊞₂ (if b ∈ l then u b else 0) := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons i l ih =>
    intro hnd hz
    have hni : i ∉ l := (List.nodup_cons.1 hnd).1
    rw [List.map_cons, List.foldr_cons, ih (List.nodup_cons.1 hnd).2 fun j hj => hz j (List.mem_cons_of_mem _ hj)]
    by_cases hia : i = a
    · subst hia
      simp [hni, hab, Ne.symm hab]
    · by_cases hib : i = b
      · subst hib
        simp only [hni, if_false, box_zero, List.mem_cons, true_or, if_true]
        by_cases ha' : a ∈ l
        · simp only [ha', or_true, if_true]
          exact box_comm _ _
        · simp only [ha', hab, or_false, if_false]
          exact box_comm _ _
      · rw [hz i List.mem_cons_self hia hib, zero_box]
        simp [List.mem_cons, Ne.symm hia, Ne.symm hib]

theorem finsetBoxSum_univ_of_two_support {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → X)
    {a b : ι} (hab : a ≠ b) (hz : ∀ i, i ≠ a → i ≠ b → u i = 0) : coneSum Finset.univ u = u a ⊞₂ u b := by
  unfold coneSum
  rw [foldr_boxAdd_of_two_support u hab _ (Finset.nodup_toList _) fun i _ => hz i]
  simp [Finset.mem_toList]

theorem prime_power_weight_zero (W : ZeroEstimates.Setup2) (P : Nat.Primes) (n : ℕ) {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    W.cone2 P n 0 E = 0 := by
  have h0 : (0 : ℕ → ℝ → ℝ≥0) = fun m μ =>
      ∑ i ∈ (∅ : Finset Unit), (fun _ => (1 : ℝ≥0)) i * (fun _ => (0 : ℕ → ℝ → ℝ≥0)) i m μ := by
    funext m μ
    simp
  rw [h0, W.cone_finset_weighted_sum P ∅ _ _ (by simp) hE]
  simp [coneSum]

theorem two_rect_step_zero_of_ne {g : ExtendedGridPoint} (σ : L ≃ₐ[ℚ] L) (A B : RectangleRepresentation g) {τ : L ≃ₐ[ℚ] L} (h1 : τ ≠ 1)
    (hσ : τ ≠ σ) : (twoConjugateRectangles σ A B τ).toBoundedStep = 0 := by
  funext m μ
  simp [RectangleRepresentation.toBoundedStep, twoConjugateRectangles, h1, hσ]

theorem two_rect_step_one_eq_add (g : ExtendedGridPoint) {Lp : ℕ} (hConstants2 : TowerConstants2 g Lp) (iA tA : ℕ) :
    (twoConjugateRectangles (1 : L ≃ₐ[ℚ] L) (g.intervalRect iA tA) (hConstants2.towerRect iA) 1).toBoundedStep =
      (g.intervalRect iA tA).toBoundedStep + (hConstants2.towerRect iA).toBoundedStep := by
  funext m μ
  simp only [RectangleRepresentation.toBoundedStep, twoConjugateRectangles, ExtendedGridPoint.intervalRect, TowerConstants2.towerRect, if_true, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i < iA
  · have hn : ¬ (iA ≤ i ∧ i < tA) := fun h' => absurd h'.1 (not_le.2 h)
    simp [h, hn]
  · simp [h]

theorem two_rect_cone_sum_eq_boxAdd (P : Nat.Primes) (n : ℕ) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) {Lp : ℕ} (hConstants2 : TowerConstants2 g Lp)
    (iA tA : ℕ) (hiALeTA : iA ≤ tA) (htA : tA ≤ g.K) (hA : IsDecreasingProfile n (g.bandIndicatorProfile iA tA))
    (hB : IsDecreasingProfile n (hConstants2.truncatedDifferenceProfile iA)) (E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hE : ∀ i, Uniform2 (E i)) :
    (coneSum Finset.univ fun i : Unit × (L ≃ₐ[ℚ] L) =>
        w.toBase5.cone2 P n (twoConjugateRectangles σ (g.intervalRect iA tA) (hConstants2.towerRect iA) i.2).toBoundedStep (E i)) =
      w.toBase5.cone2 P n (g.bandIndicatorProfile iA tA) (E ((), 1)) ⊞₂ w.toBase5.cone2 P n (hConstants2.truncatedDifferenceProfile iA) (E ((), σ)) := by
  classical
  have hiALeK : iA ≤ g.K := hiALeTA.trans htA
  by_cases hσ : σ = 1
  · subst hσ
    rw [DigitPartitions.finsetBoxSum_eq_single (a := ((), 1)) (Finset.mem_univ _) fun i _ hi => ?_]
    · show w.toBase5.cone2 P n (twoConjugateRectangles 1 (g.intervalRect iA tA) (hConstants2.towerRect iA) 1).toBoundedStep (E ((), 1)) = _
      rw [two_rect_step_one_eq_add, ExtendedGridPoint.intervalRect_toBoundedStep g htA, TowerConstants2.towerRect_toBoundedStep hConstants2 hiALeK]
      have hsum : g.bandIndicatorProfile iA tA + hConstants2.truncatedDifferenceProfile iA = fun m μ =>
          ∑ i ∈ (Finset.univ : Finset (Fin 2)), (fun _ => (1 : ℝ≥0)) i *
            (![g.bandIndicatorProfile iA tA, hConstants2.truncatedDifferenceProfile iA] : Fin 2 → ℕ → ℝ → ℝ≥0) i m μ := by
        funext m μ
        simp [Fin.sum_univ_two]
      rw [hsum, w.toBase5.cone_finset_weighted_sum P Finset.univ _ _ (fun i _ => by fin_cases i <;> simpa) (hE _),
        DigitPartitions.finsetBoxSum_split_pair]
      simp
    · have h1 : i.2 ≠ 1 := fun h => hi (Prod.ext rfl h)
      show w.toBase5.cone2 P n (twoConjugateRectangles 1 (g.intervalRect iA tA) (hConstants2.towerRect iA) i.2).toBoundedStep (E i) = 0
      rw [two_rect_step_zero_of_ne _ _ _ h1 h1]
      exact prime_power_weight_zero _ P n (hE i)
  · have hab : ((), (1 : L ≃ₐ[ℚ] L)) ≠ ((), σ) := fun h => hσ (congrArg Prod.snd h).symm
    rw [finsetBoxSum_univ_of_two_support _ hab fun i h1 h2 => ?_]
    · have e1 : (twoConjugateRectangles σ (g.intervalRect iA tA) (hConstants2.towerRect iA) 1).toBoundedStep = (g.intervalRect iA tA).toBoundedStep := by
        funext m μ
        simp [RectangleRepresentation.toBoundedStep, twoConjugateRectangles, ExtendedGridPoint.intervalRect, Ne.symm hσ]
      have e2 : (twoConjugateRectangles σ (g.intervalRect iA tA) (hConstants2.towerRect iA) σ).toBoundedStep = (hConstants2.towerRect iA).toBoundedStep := by
        funext m μ
        simp [RectangleRepresentation.toBoundedStep, twoConjugateRectangles, TowerConstants2.towerRect, hσ]
      show w.toBase5.cone2 P n (twoConjugateRectangles σ (g.intervalRect iA tA) (hConstants2.towerRect iA) 1).toBoundedStep (E ((), 1)) ⊞₂
          w.toBase5.cone2 P n (twoConjugateRectangles σ (g.intervalRect iA tA) (hConstants2.towerRect iA) σ).toBoundedStep (E ((), σ)) = _
      rw [e1, e2, ExtendedGridPoint.intervalRect_toBoundedStep g htA, TowerConstants2.towerRect_toBoundedStep hConstants2 hiALeK]
    · have ha : i.2 ≠ 1 := fun h => h1 (Prod.ext rfl h)
      have hb : i.2 ≠ σ := fun h => h2 (Prod.ext rfl h)
      show w.toBase5.cone2 P n (twoConjugateRectangles σ (g.intervalRect iA tA) (hConstants2.towerRect iA) i.2).toBoundedStep (E i) = 0
      rw [two_rect_step_zero_of_ne _ _ _ ha hb]
      exact prime_power_weight_zero _ P n (hE i)

end ZeroEstimates.Field.Quantitative2.TwoConjugateConeSum
