/- Reading edition
Bounds distances between finite box sums by summed pointwise distances and derives
explicit approximation bounds for stacks of identical graded families.
-/

module
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.ZeroEstimates.R.RationalApproximationOfBoxSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TransferCertificate.RepeatedStack

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone

variable {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ]

theorem dist_box_sum_le_sum_dist {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

theorem witt_inputs_stack_const {S S₁ δ : ℝ} (hS : 100 ≤ S) (hS₁ : 10 ^ 9 ≤ S₁) (hScaleLe7 : S₁ ≤ S) (hδ : 1 / S₁ ≤ δ)
    (hδ₁ : δ ≤ 1) (ω : PrimeWeights2) (hΛ : S ^ 140 ≤ ω.Λ) {N : ℕ} (hN : 1 ≤ N) {y : StructuralData w Γ} {R D o : ℝ}
    (hR : N * (R + 1) ≤ S₁) (hD : N * D + N * S₁ ^ 6 * Real.log S ≤ S) (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (StructuralData.stack fun _ : Fin N => y) (N * (R + δ)) (N * D + N * S₁ ^ 6 * Real.log S) (N * (o + δ)) := by
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1Pos : (0 : ℝ) < S₁ := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hDeltaNonneg : 0 ≤ δ := le_trans (by positivity) hδ
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  intro X hX
  have hNondeg : ∀ i : Fin N, Uniform2 fun o => X o i := fun i =>
    ((nondegenerate_family_iff (E := fun i o => X o i)).1 hX).1 i
  have h' : ∀ i : Fin N, ∃ v, IsRat w.d v R D ∧ dist v (y.Y fun o => X o i) ≤ o := fun i => h _ (hNondeg i)
  choose u hu hdu using h'
  have hRNonneg : 0 ≤ R := (hu ⟨0, by omega⟩).range.radius_nonneg2 (mass_sub_eq_one w.A)
  have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) ≤ S := by
    rw [Finset.card_univ, Fintype.card_fin]; nlinarith
  have hRS : R ≤ S := by nlinarith
  have hDLeS : D ≤ S := by
    have hProdNonneg : 0 ≤ (N : ℝ) * S₁ ^ 6 * Real.log S := by positivity
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith
    · linarith
  have hInvSLe : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le hS1Pos hScaleLe7) hδ
  have hSPowSeventyLeLambda : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, hvProp, hvBound, -⟩ := exists_rational_finset_sum w.additionLawsExistIff ω hS hInvSLe hδ₁ Finset.univ hcard (u := u)
    (R := fun _ => R) (B := fun _ => D) (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => hDLeS) hSPowSeventyLeLambda
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hvProp hvBound
  have h5 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
  have hS1Large : (N : ℝ) * R + 1 ≤ S₁ := by nlinarith
  have hS1Pow : 2 * 10 ^ 5 * ((N : ℝ) * R + 1) ≤ S₁ ^ 6 := by
    calc 2 * 10 ^ 5 * ((N : ℝ) * R + 1) ≤ S₁ ^ 5 * S₁ :=
          mul_le_mul h5 hS1Large (by positivity) (by positivity)
      _ = S₁ ^ 6 := by ring
  refine ⟨v, hvProp.mono ?_ ?_, ?_⟩
  · nlinarith
  · have := mul_le_mul_of_nonneg_left hS1Pow (mul_nonneg (by positivity : (0 : ℝ) ≤ N) hLogSNonneg)
    nlinarith
  · have hsum : dist (coneSum Finset.univ u) (coneSum Finset.univ fun i : Fin N => y.Y fun o => X o i) ≤ N * o := by
      refine (dist_box_sum_le_sum_dist _ _ _).trans ?_
      calc ∑ i : Fin N, dist (u i) (y.Y fun o => X o i) ≤ ∑ _i : Fin N, o :=
            Finset.sum_le_sum fun i _ => hdu i
        _ = N * o := by simp
    have hTriangle := dist_triangle v (coneSum Finset.univ u) (coneSum Finset.univ fun i : Fin N => y.Y fun o => X o i)
    show dist v (coneSum Finset.univ fun i : Fin N => y.Y fun o => X o i) ≤ N * (o + δ)
    nlinarith

end ZetaTheory.TransferCertificate.RepeatedStack
