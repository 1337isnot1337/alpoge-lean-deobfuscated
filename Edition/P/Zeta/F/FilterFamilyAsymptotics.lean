/- Reading edition
Distance between cone sums is at most the sum of the termwise distances. The approximation
error bound `hKBound6 τ a` is monotone in `a` for `0 ≤ τ`. The filter family satisfies
`AsympMonotone` with parameters `S`, `2 * m`, and `0` when `Real.log (Fintype.card Γ) ≤ S`.

Warning: the namespace component `BlockIndex3` states no block index. The contents are the
three results above.
-/

module
public import P.Zeta.N.NodeFilterFamilies
public import P.Zeta.G.GradedFamilyChartAveraging
import P.ZeroEstimates.E.EntropyBoundsForPartitionPerturbations
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply.FilterFamilyAsymptotics

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private theorem dist_foldr_le_sum2 {w : ZeroEstimates.Setup2} {ι : Type} (l : List ι) (u v : ι → w.A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_finset_box_sum_le_sum_dist {w : ZeroEstimates.Setup2} {ι : Type} (s : Finset ι) (u v : ι → w.A.M.F) :
    dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  exact dist_foldr_le_sum2 _ _ _

private theorem approximationError_mono2 {τ a b : ℝ} (hτ : 0 ≤ τ) (hab : a ≤ b) : hKBound6 τ a ≤ hKBound6 τ b := by
  unfold hKBound6
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hab hτ]

theorem filterFamily_asymp_monotone {w : ZeroEstimates.Setup2} {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : IntegralProjectivePoint)
    (T : Γ → Φ × Fin (m + 1) → ℤ) {S : ℝ} (hS : Real.log (Fintype.card Γ) ≤ S) :
    TransferCertificate.AsympMonotone (filterFamily (w := w) m v T) S (2 * m) 0 := by
  intro X X' hX hX' τ h0 h1 hτ
  show dist (coneSum (Finset.range m) fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X o)))
    (coneSum (Finset.range m) fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X' o))) ≤ 0 + 2 * m * hKBound6 τ S
  have hN : ∀ (i : ℕ) (Z : SampleDomain → Γ), (Set.range fun o => prefixRows v i (T (Z o))).ncard ≤ Fintype.card Γ := by
    intro i Z
    have hsub : (Set.range fun o => prefixRows v i (T (Z o))) ⊆ (fun g => prefixRows v i (T g)) '' Set.univ := by
      rintro _ ⟨o, rfl⟩
      exact ⟨Z o, Set.mem_univ _, rfl⟩
    calc _ ≤ ((fun g => prefixRows v i (T g)) '' Set.univ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Set.univ : Set Γ).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = Fintype.card Γ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have hb : ∀ i, dist (partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X o)))
      (partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X' o))) ≤ 2 * hKBound6 τ S := by
    intro i
    have hp : (prob fun o => prefixRows v i (T (X o)) ≠ prefixRows v i (T (X' o))) ≤ τ := by
      refine le_trans (FiniteProbability.prob_mono fun o ho => ?_) hτ
      intro hc
      exact ho (by rw [hc])
    have b := dist_partitionElement_le_of_prob_ne w.A.toEquivariantModel (Loc.comp hX.1 fun g => prefixRows v i (T g))
      (Loc.comp hX'.1 fun g => prefixRows v i (T g)) (hN i X) (hN i X') h0 h1 hp
    exact b.trans (mul_le_mul_of_nonneg_left (approximationError_mono2 h0 hS) (by norm_num))
  refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ?_
  calc ∑ i ∈ Finset.range m, dist (partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X o)))
        (partitionValue w.A.toEquivariantModel fun o => prefixRows v i (T (X' o))) ≤ ∑ _i ∈ Finset.range m, 2 * hKBound6 τ S :=
        Finset.sum_le_sum fun i _ => hb i
    _ = 0 + 2 * m * hKBound6 τ S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end ZetaTheory.BlockIndex3.Supply.FilterFamilyAsymptotics
