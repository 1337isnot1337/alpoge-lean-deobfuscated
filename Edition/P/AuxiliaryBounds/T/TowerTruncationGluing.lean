/- Reading edition
Integer analogue showing truncated tower weights are decreasing and vanish at depth zero,
with digit slot bijections and assembly of approximants into a good combined point.
-/

module
public import P.AuxiliaryBounds.I.IntegerLevelCoordinatePerturbations
public import P.AuxiliaryBounds.I.IntegerValuedGoodCombinedPoints

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem RectangleRepresentation.admissible_to_bounded_step {g : ExtendedGridPoint} (S : RectangleRepresentation g) {n : ℕ} (hf : ∀ i, S.f i ≤ n) : IsDecreasingProfile n S.toBoundedStep := by
  refine ⟨fun m => ?_, ⟨g.K, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold RectangleRepresentation.toBoundedStep
    refine Finset.measurable_sum _ fun i _ => ?_
    split_ifs
    · exact (measurable_const.indicator measurableSet_Ioc).const_mul _
    · exact measurable_const
  · unfold RectangleRepresentation.toBoundedStep
    calc _ ≤ ∑ _i ∈ Finset.range g.K, (1 : ℝ≥0) := Finset.sum_le_sum fun i _ => by
          split_ifs
          · calc S.φ i * (g.windowBand i).indicator 1 μ ≤ 1 * 1 :=
                mul_le_mul' (S.mono_le i) (Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
              _ = 1 := one_mul 1
          · exact zero_le_one
      _ = g.K := by simp
  · unfold RectangleRepresentation.toBoundedStep
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : m + 1 < S.f i
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h]
      exact bot_le
  · funext μ
    unfold RectangleRepresentation.toBoundedStep
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hf i
    rw [if_neg (by omega)]

variable {g : ExtendedGridPoint} {Lp : ℕ}

theorem TowerConstants2.trunc_isDecreasingProfile (t : TowerConstants2 g Lp) {r n : ℕ} (hr : r ≤ n) : IsDecreasingProfile n (t.trunc r).toBoundedStep :=
  (t.trunc r).admissible_to_bounded_step fun i => (t.trunc_apply_le_level r i).trans hr

theorem TowerConstants2.trunc_zero_weight (t : TowerConstants2 g Lp) : (t.trunc 0).toBoundedStep = 0 := by
  funext m μ
  unfold RectangleRepresentation.toBoundedStep
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [t.trunc_zero_apply i, if_neg (by omega)]

namespace LevelData
variable (L : LevelData)

def digitIndex (r : ℕ) (hr : r < L.n) (j : ℕ) : Option (Fin r ⊕ Fin (L.n - r)) :=
  if h : j < r then some (.inl ⟨j, h⟩) else if j = r then none
  else if h' : j - r - 1 < L.n - r then some (.inr ⟨j - r - 1, h'⟩) else some (.inr ⟨L.n - r - 1, by omega⟩)

theorem indexMap_insertIndex_eq {r : ℕ} (hr : r < L.n) {j : ℕ} (hj : j ≤ L.n) : L.levelIndex4 r (L.digitIndex r hr j) = j := by
  unfold digitIndex
  split_ifs with h1 h2 h3 <;> simp [levelIndex4] <;> omega

theorem boundedStep_insertIndex_eq_trunc (t : TowerConstants2 g Lp) {r : ℕ} (hr : r < L.n) (j : ℕ) :
    L.levelProfiles t r (L.digitIndex r hr j) = (t.trunc (L.n - j)).toBoundedStep := by
  unfold levelProfiles
  by_cases hj : j ≤ L.n
  · rw [L.indexMap_insertIndex_eq hr hj]
  · have h : L.levelIndex4 r (L.digitIndex r hr j) = L.n := by
      unfold digitIndex
      split_ifs with h1 h2 h3 <;> simp [levelIndex4] <;> omega
    rw [h, Nat.sub_self, show L.n - j = 0 by omega]

theorem digitIndex_injective_iff {r : ℕ} (hr : r < L.n) {i j : ℕ} (hi : i ≤ L.n) (hj : j ≤ L.n) (h : L.digitIndex r hr i = L.digitIndex r hr j) :
    i = j := by
  rw [← L.indexMap_insertIndex_eq hr hi, ← L.indexMap_insertIndex_eq hr hj, h]

theorem insertIndex_indexMap_eq {r : ℕ} (hr : r < L.n) (α : Option (Fin r ⊕ Fin (L.n - r))) (hα : L.levelIndex4 r α < L.n) :
    L.digitIndex r hr (L.levelIndex4 r α) = α := by
  rcases α with _ | a | b
  · simp [levelIndex4, digitIndex]
  · have := a.2
    simp [levelIndex4, digitIndex, a.2]
  · have := b.2
    simp only [levelIndex4] at hα ⊢
    unfold digitIndex
    rw [dif_neg (by omega), if_neg (by omega), dif_pos (by omega)]
    exact congrArg (fun x => some (Sum.inr x)) (Fin.ext (by rw [Fin.val_mk]; omega))

theorem cast_fibre_Y_eq {w : Setup2} {ω : PrimeWeights2} {q : ℕ} [NeZero q] {n : ℕ} {a a' : ℕ → ℝ → ℝ≥0}
    {R B e τ ε : ℝ} (h : a = a') (J : w.RationalApproximantFamily ω q n a R B e τ ε) :
    (cast (congrArg (fun b => w.RationalApproximantFamily ω q n b R B e τ ε) h) J).Y = J.Y := by
  subst h
  rfl

theorem covered_finsetBoxSum_of_cover (w : Setup2) {sc : InfiniteDepthScaling} (t : TowerConstants2 g Lp) {r : ℕ} (hr : r < L.n) (hn : L.n ≤ sc.n)
    {G₀ e₀ ε₀ : ℝ} {ι : Type} (s : Finset ι) (cd : ι → ℕ) (hcd : ∀ i ∈ s, cd i < L.n)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, cd i = cd j → i = j) (hcov : ∀ j < L.n, ∃ i ∈ s, cd i = j)
    (q : ι → ℕ) [∀ i, NeZero (q i)]
    (J : ∀ i, w.RationalApproximantFamily sc.ω (q i) sc.n (t.trunc (L.n - cd i)).toBoundedStep G₀ G₀ e₀ sc.τ ε₀)
    (Z : ∀ i, SampleDomain → ZMod (q i)) (hDataZ : ∀ i ∈ s, Uniform2 (Z i)) (V : Option (Fin r ⊕ Fin (L.n - r)) → SampleDomain → ℤ)
    (hV : ∀ i ∈ s, V (L.digitIndex r hr (cd i)) = lift2 (Z i)) (he₀ : 0 < e₀)
    (hε : ((L.n : ℝ) + 1) * ε₀ + sc.e / 2 ≤ 1 / 10) (he : 60 * ((L.n : ℝ) + 1) * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀)
    (hLogRatioLeT : Real.log (G₀ / e₀) ≤ sc.T) (hN : (L.n : ℝ) + 1 ≤ Real.exp sc.T)
    (hG : 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T * G₀ ≤ sc.G) :
    w.IsGoodCombinedPoint sc (L.levelProfiles t r) V (coneSum s fun i => (J i).Y (Z i)) := by
  classical
  obtain ⟨i₀, hi₀, -⟩ := hcov 0 (by omega)
  have hε₀ : 0 ≤ ε₀ :=
    le_trans (Finset.sum_nonneg fun P _ => sc.ω.nonneg P) ((J i₀).names (Z i₀) (hDataZ i₀ hi₀))
  let J' : ∀ i, w.RationalApproximantFamily sc.ω (q i) sc.n (L.levelProfiles t r (L.digitIndex r hr (cd i))) G₀ G₀ e₀ sc.τ ε₀ := fun i =>
    cast (congrArg (fun b => w.RationalApproximantFamily sc.ω (q i) sc.n b G₀ G₀ e₀ sc.τ ε₀) (L.boundedStep_insertIndex_eq_trunc t hr (cd i)).symm) (J i)
  have hY : ∀ i, (J' i).Y = (J i).Y := fun i => cast_fibre_Y_eq (L.boundedStep_insertIndex_eq_trunc t hr (cd i)).symm (J i)
  have hcard : s.card ≤ L.n + 1 := by
    have : s.card ≤ (Finset.range L.n).card :=
      Finset.card_le_card_of_injOn cd (fun i hi => Finset.mem_coe.2 (Finset.mem_range.2 (hcd i hi)))
        fun i hi j hj h => hinj i hi j hj h
    rw [Finset.card_range] at this
    omega
  have hDigitIndexInjOn : ∀ i ∈ s, ∀ j ∈ s, L.digitIndex r hr (cd i) = L.digitIndex r hr (cd j) → i = j := fun i hi j hj h =>
    hinj i hi j hj (L.digitIndex_injective_iff hr (hcd i hi).le (hcd j hj).le h)
  have ha0 : ∀ α, (∀ i ∈ s, L.digitIndex r hr (cd i) ≠ α) → L.levelProfiles t r α = 0 := by
    intro α hα
    by_cases h : L.levelIndex4 r α < L.n
    · obtain ⟨i, hi, hci⟩ := hcov _ h
      exact absurd (by rw [hci, L.insertIndex_indexMap_eq hr α h]) (hα i hi)
    · unfold levelProfiles
      rw [show L.n - L.levelIndex4 r α = 0 by omega]
      exact t.trunc_zero_weight
  have ha : ∀ α, IsDecreasingProfile sc.n (L.levelProfiles t r α) := fun α =>
    t.trunc_isDecreasingProfile ((Nat.sub_le _ _).trans hn)
  have key := w.finset_box_sum_of_injective_family (sc := sc) s hcard (by omega) (fun i => L.digitIndex r hr (cd i)) hDigitIndexInjOn
    (L.levelProfiles t r) ha0 ha J' hε₀ Z hDataZ V hV he₀ (by push_cast; linarith) (by push_cast; linarith) hG₀ hLogRatioLeT
    (by push_cast; linarith) (by push_cast; linarith)
  simpa only [hY] using key

theorem nondegenerate_X3 {k : ℕ} (hk : k < L.n) : Uniform2 (L.X k) := by
  have h1 := Locality.nondegenerate_fst_of_pair (E := fun ω (k : Fin L.n) => L.X k ω)
    (E' := fun ω => (L.Z ω, L.R ω, fun j : Fin L.N => (L.modulus5 j ω, L.baseCondition3 j ω))) L.exists_uniform_multiplier_of_lifts
  exact (nondegenerate_family_iff.1 h1).1 ⟨k, hk⟩

end LevelData
end ZeroEstimates
