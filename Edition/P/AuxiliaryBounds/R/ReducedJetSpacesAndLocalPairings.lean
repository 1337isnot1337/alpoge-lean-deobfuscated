/- Reading edition
Constructs reduced jet spaces at projective residue points and combines dimension
estimates to bound a corrected local pairing by a reduced Gram pairing.
-/

module

public import P.AuxiliaryBounds.J.JetDefectsUnderChartMatrices
public import P.AuxiliaryBounds.P.ProjectiveInfinityMatrixAndPointSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

variable {A : ArithmeticModel} (P : Nat.Primes)

open Classical in
def reducedJetSpace (𝔟 : SaturatedFamily A.M) (y : A.M.F) (R : ℕ) (s : OnePoint (algClosureZMod P)) : (A.res P).M.Sub (Fin (2 * R)) :=
  if s = OnePoint.infty then jetStepSpace (A.restrictValue P y) R
  else ⨆ e, (reducedGradedFamily P 𝔟 e).map (truncInvSymPow (chartMatrix s) (2 * R) e)

theorem reduce_jet_step_space (y : A.M.F) (R : ℕ) : A.red P (jetStepSpace y R) = jetStepSpace (A.restrictValue P y) R := by
  simp only [jetStepSpace, ArithmeticModel.red_sigmaTensor, ArithmeticModel.step_reduce]

theorem reduce_inf_le_comap_reduced_jet {𝔟 : SaturatedFamily A.M} (y : A.M.F) (R m : ℕ) (s : OnePoint (algClosureZMod P)) :
    A.red P (𝔟.b m ⊓ (jetStepSpace y R).comap2 (truncInvSymPow (chartMatrix (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) ≤
      (reducedJetSpace P 𝔟 y R s).comap2 (truncInvSymPow (chartMatrix s) (2 * R) m) := by
  by_cases hs : s = OnePoint.infty
  · subst hs
    rw [infty_matrix_eq_integer_cast, infty_matrix_eq_integer_cast]
    unfold reducedJetSpace
    rw [ite_eq_left rfl, ← reduce_jet_step_space]
    exact (ArithmeticModel.red_inf_comap_le (P := P) (truncatedInfinityMatrix (2 * R) m) (𝔟.b m) (jetStepSpace y R)).trans inf_le_right
  · unfold reducedJetSpace
    rw [ite_eq_right hs]
    refine ((A.red P).monotone inf_le_left).trans ?_
    rw [← SubmoduleModel.Sub.map_le_iff_le_comap2]
    exact le_iSup (fun e => (reducedGradedFamily P 𝔟 e).map (truncInvSymPow (chartMatrix s) (2 * R) e)) m

theorem dim_jet_intersection_le {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (y : A.M.F) (R m : ℕ) :
    FiniteRankModel.size2 (M := A.M) (𝔟.b m ⊓ (jetStepSpace y R).comap2 (truncInvSymPow (chartMatrix (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) ≤
      FiniteRankModel.size2 (M := (A.res P).M) ((reducedSaturatedFamily P 𝔟).b m ⊓ ⨅ i : Fin (selectedProjectivePoints P).card,
        (reducedJetSpace P 𝔟 y R ((selectedProjectivePoints P).equivFin.symm i).1).comap2
          (truncInvSymPow (chartMatrix ((selectedProjectivePoints P).equivFin.symm i).1) (2 * R) m)) := by
  refine (A.dim_red P _).symm.le.trans (FiniteRankModel.dim_mono ?_)
  exact le_inf (((A.red P).monotone inf_le_left).trans ((reducedSaturated_finiteDegree P h).2.2.2 m))
    (le_iInf fun i => reduce_inf_le_comap_reduced_jet P y R m _)

theorem sum_reduced_jet_dim_le {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (y : A.M.F) (R : ℕ) :
    ∑ i : Fin (selectedProjectivePoints P).card, FiniteRankModel.size2 (M := (A.res P).M) ((reducedSaturatedFamily P 𝔟).jets
        (chartMatrix ((selectedProjectivePoints P).equivFin.symm i).1) (2 * R) ⊓ reducedJetSpace P 𝔟 y R ((selectedProjectivePoints P).equivFin.symm i).1) =
      (reducedSaturatedFamily P 𝔟).truncatedLocalPairing (chartMatrix OnePoint.infty) (A.restrictValue P y) R + R * 𝔟.growthRate +
        ∑ v : ZMod P, (2 * R * 𝔟.growthRate - localDefect2 P 𝔟 v (2 * R)) := by
  rw [sum_equiv_fin_symm_eq_sum (selectedProjectivePoints P) (fun s => FiniteRankModel.size2 (M := (A.res P).M)
    ((reducedSaturatedFamily P 𝔟).jets (chartMatrix s) (2 * R) ⊓ reducedJetSpace P 𝔟 y R s)), sum_selected_projective_points]
  congr 1
  · unfold reducedJetSpace
    rw [ite_eq_left rfl, SaturatedFamily.truncatedLocalPairing, (reducedSaturated_finiteDegree P h).2.1]
    ring
  · refine Finset.sum_congr rfl fun v _ => ?_
    unfold reducedJetSpace
    rw [ite_eq_right (selected_one_point_ne_infty P v)]
    change FiniteRankModel.size2 (M := (A.res P).M) ((reducedSaturatedFamily P 𝔟).jets (chartMatrix (selectedOnePoint P v)) (2 * R) ⊓ jetSpanSup P 𝔟 v (2 * R)) = _
    rw [inf_eq_right.2 (jetSpanSup_le_jets P h v (2 * R)), localDefect2]
    push_cast
    ring

theorem sum_projective_jet_lengths (R : ℕ) : ∑ _i : Fin (selectedProjectivePoints P).card, 2 * R = P * (2 * R) + 2 * R := by
  rw [sum_equiv_fin_symm_eq_sum (selectedProjectivePoints P) (fun _ => 2 * R), sum_selected_projective_points, Finset.sum_const, Finset.card_univ, ZMod.card,
    smul_eq_mul]
  ring

theorem local_pairing_add_orders_le_reduced {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (y : A.M.F) (R : ℕ) :
    𝔟.truncatedLocalPairing (chartMatrix OnePoint.infty) y R - 𝔟.degree4 + ∑ v : ZMod P, localDefect2 P 𝔟 v (2 * R) ≤
      (reducedSaturatedFamily P 𝔟).truncatedLocalPairing (chartMatrix OnePoint.infty) (A.restrictValue P y) R - (reducedSaturatedFamily P 𝔟).degree4 := by
  obtain ⟨hfd, hrk, -, -⟩ := reducedSaturated_finiteDegree P h
  have hDetNe20 : ∀ s : OnePoint ℚ, (chartMatrix s).det ≠ 0 := fun s => by rw [det_chartMatrix]; exact one_ne_zero
  have hDetNeZero15 : ∀ s : OnePoint (algClosureZMod P), (chartMatrix s).det ≠ 0 := fun s => by rw [det_chartMatrix]; exact one_ne_zero
  set intersectionDim : ℕ → ℝ := fun m => FiniteRankModel.size2 (M := A.M) (𝔟.b m ⊓ ⨅ _v : Fin 1,
    (jetStepSpace y R).comap2 (truncInvSymPow (chartMatrix (OnePoint.infty : OnePoint ℚ)) (2 * R) m)) with hOneLeF
  set restrictedIntersectionDim : ℕ → ℝ := fun m => FiniteRankModel.size2 (M := (A.res P).M) ((reducedSaturatedFamily P 𝔟).b m ⊓ ⨅ i : Fin (selectedProjectivePoints P).card,
    (reducedJetSpace P 𝔟 y R ((selectedProjectivePoints P).equivFin.symm i).1).comap2
      (truncInvSymPow (chartMatrix ((selectedProjectivePoints P).equivFin.symm i).1) (2 * R) m)) with hNormSq
  have hQ := 𝔟.tendsto_dim_distinct_jet_constraints (k := 1) (fun _ => chartMatrix OnePoint.infty) (fun _ => hDetNe20 _)
    (fun v w hvw => absurd (Subsingleton.elim v w) hvw) (fun _ => 2 * R) (fun _ => jetStepSpace y R)
  have hK := (reducedSaturatedFamily P 𝔟).tendsto_dim_distinct_jet_constraints (fun i => chartMatrix ((selectedProjectivePoints P).equivFin.symm i).1) (fun _ => hDetNeZero15 _)
    (AuxiliaryTheory.PrimeCoordinates.chart_first_row_cross_products_ne2 (selectedProjectivePoints P)) (fun _ => 2 * R)
    (fun i => reducedJetSpace P 𝔟 y R ((selectedProjectivePoints P).equivFin.symm i).1)
  have hS1 : ∑ _v : Fin 1, 2 * R = 2 * R := by simp
  have hQ' : Filter.Tendsto (fun e => intersectionDim (e + 2 * R) - FiniteRankModel.size2 (M := A.M) (𝔟.b e)) Filter.atTop
      (nhds (FiniteRankModel.size2 (M := A.M) (𝔟.jets (chartMatrix OnePoint.infty) (2 * R) ⊓ jetStepSpace y R))) := by
    have h1 : Filter.Tendsto (fun e => intersectionDim (e + ∑ _v : Fin 1, 2 * R) - FiniteRankModel.size2 (M := A.M) (𝔟.b e)) Filter.atTop
        (nhds (∑ _v : Fin 1, FiniteRankModel.size2 (M := A.M) (𝔟.jets (chartMatrix OnePoint.infty) (2 * R) ⊓ jetStepSpace y R))) := hQ
    rw [hS1, Fin.sum_univ_one] at h1
    exact h1
  set K' := P * (2 * R) with hK'
  have hSumTwoREq : ∑ _i : Fin (selectedProjectivePoints P).card, 2 * R = K' + 2 * R := sum_projective_jet_lengths P R
  have hK2 : Filter.Tendsto (fun e => restrictedIntersectionDim (e + (K' + 2 * R)) - FiniteRankModel.size2 (M := (A.res P).M) ((reducedSaturatedFamily P 𝔟).b e))
      Filter.atTop (nhds ((reducedSaturatedFamily P 𝔟).truncatedLocalPairing (chartMatrix OnePoint.infty) (A.restrictValue P y) R + R * 𝔟.growthRate +
        ∑ v : ZMod P, (2 * R * 𝔟.growthRate - localDefect2 P 𝔟 v (2 * R)))) := by
    have h2 : Filter.Tendsto (fun e => restrictedIntersectionDim (e + ∑ _i : Fin (selectedProjectivePoints P).card, 2 * R) -
        FiniteRankModel.size2 (M := (A.res P).M) ((reducedSaturatedFamily P 𝔟).b e)) Filter.atTop
        (nhds (∑ i : Fin (selectedProjectivePoints P).card, FiniteRankModel.size2 (M := (A.res P).M) ((reducedSaturatedFamily P 𝔟).jets
          (chartMatrix ((selectedProjectivePoints P).equivFin.symm i).1) (2 * R) ⊓
            reducedJetSpace P 𝔟 y R ((selectedProjectivePoints P).equivFin.symm i).1))) := hK
    rw [hSumTwoREq, sum_reduced_jet_dim_le P h y R] at h2
    exact h2
  have hA := hQ'.comp (Filter.tendsto_add_atTop_nat K')
  have hB := h.tendsto_pairing.comp (Filter.tendsto_add_atTop_nat K')
  have hD : Filter.Tendsto (fun e : ℕ => (e : ℝ) * 𝔟.growthRate - FiniteRankModel.size2 (M := (A.res P).M) ((reducedSaturatedFamily P 𝔟).b e))
      Filter.atTop (nhds (reducedSaturatedFamily P 𝔟).degree4) := by
    have := hfd.tendsto_pairing
    rwa [hrk] at this
  have hle : ∀ e : ℕ, ((fun e => intersectionDim (e + 2 * R) - FiniteRankModel.size2 (M := A.M) (𝔟.b e)) ∘ (fun a => a + K')) e -
      ((fun e : ℕ => (e : ℝ) * 𝔟.growthRate - FiniteRankModel.size2 (M := A.M) (𝔟.b e)) ∘ (fun a => a + K')) e + K' * 𝔟.growthRate ≤
      (restrictedIntersectionDim (e + (K' + 2 * R)) - FiniteRankModel.size2 (M := (A.res P).M) ((reducedSaturatedFamily P 𝔟).b e)) -
        ((e : ℝ) * 𝔟.growthRate - FiniteRankModel.size2 (M := (A.res P).M) ((reducedSaturatedFamily P 𝔟).b e)) := by
    intro e
    simp only [Function.comp]
    have hm : e + K' + 2 * R = e + (K' + 2 * R) := by omega
    have h12 : intersectionDim (e + (K' + 2 * R)) ≤ restrictedIntersectionDim (e + (K' + 2 * R)) := by
      simp only [hOneLeF, hNormSq, iInf_const]
      exact dim_jet_intersection_le P h y R _
    rw [hm]
    push_cast
    linarith
  have hlim := le_of_tendsto_of_tendsto' ((hA.sub hB).add_const ((K' : ℝ) * 𝔟.growthRate)) (hK2.sub hD) hle
  have hc : FiniteRankModel.size2 (M := A.M) (𝔟.jets (chartMatrix OnePoint.infty) (2 * R) ⊓ jetStepSpace y R) =
      𝔟.truncatedLocalPairing (chartMatrix OnePoint.infty) y R + R * 𝔟.growthRate := by
    rw [SaturatedFamily.truncatedLocalPairing]; ring
  rw [hc] at hlim
  have hsum : ∑ v : ZMod P, (2 * R * 𝔟.growthRate - localDefect2 P 𝔟 v (2 * R)) =
      (K' : ℝ) * 𝔟.growthRate - ∑ v : ZMod P, localDefect2 P 𝔟 v (2 * R) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hK']
    push_cast
    ring
  rw [hsum] at hlim
  linarith

theorem local_pairing_add_orders_le_gram {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) {y : A.M.F} {R : ℕ} (hy : IsIntegerStep y R) (q : ℕ)
    {p : algClosureZMod P × algClosureZMod P} (hp : p ≠ 0) :
    𝔟.truncatedLocalPairing (chartMatrix OnePoint.infty) y R - 𝔟.degree4 + ∑ v : ZMod P, localDefect2 P 𝔟 v q ≤
      pairing2 (Filtration2.indicator2 ((reducedSaturatedFamily P 𝔟).eval2 p)) (A.restrictValue P y) := by
  obtain ⟨hfd, -, -, -⟩ := reducedSaturated_finiteDegree P h
  set R' := max R q with hR'
  have hyR : IsIntegerStep y R' := hy.mono (le_max_left _ _)
  have hReducedYBound : IsIntegerStep (A.restrictValue P y) R' := ArithmeticModel.bounded_by_reduce P hyR
  have hDetNe20 : (chartMatrix (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  have hDetNeZero15 : (chartMatrix (OnePoint.infty : OnePoint (algClosureZMod P))).det ≠ 0 := by
    rw [det_chartMatrix]; exact one_ne_zero
  have hc : 𝔟.truncatedLocalPairing (chartMatrix OnePoint.infty) y R = 𝔟.truncatedLocalPairing (chartMatrix OnePoint.infty) y R' := by
    rw [← SaturatedFamily.localPairing_eq_truncated hDetNe20 𝔟 hy, SaturatedFamily.localPairing_eq_truncated hDetNe20 𝔟 hyR]
  have hJointSumLe : ∑ v : ZMod P, localDefect2 P 𝔟 v q ≤ ∑ v : ZMod P, localDefect2 P 𝔟 v (2 * R') :=
    Finset.sum_le_sum fun v _ => monotone_jetDefect P h v (by omega)
  have key := local_pairing_add_orders_le_reduced P h y R'
  let D : Data2 (A.res P).M 1 :=
    { g := fun _ => chartMatrix OnePoint.infty
      det := fun _ => hDetNeZero15
      pairwise_first_rows_independent := fun v w hvw => absurd (Subsingleton.elim v w) hvw
      z := fun _ => A.restrictValue P y
      R := fun _ => R'
      int := fun _ => hReducedYBound }
  have hD := D.familyScore_le_inner hfd hp
  rw [supportFiltration_eval_one D p hp] at hD
  have hRestrictedDiffEq : D.familyScore (reducedSaturatedFamily P 𝔟) =
      (reducedSaturatedFamily P 𝔟).truncatedLocalPairing (chartMatrix OnePoint.infty) (A.restrictValue P y) R' - (reducedSaturatedFamily P 𝔟).degree4 := by
    simp [Data2.familyScore, D]
  rw [hRestrictedDiffEq] at hD
  linarith

end ZeroEstimates
