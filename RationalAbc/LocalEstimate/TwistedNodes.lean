import RationalAbc.LocalEstimate.PrimeScaling
import RationalAbc.LocalEstimate.ValuedSubspaces

/-!
# Moving the nodes with the field map

At a fixed precision the field map changes the labels of the nodes
and the query. Reindex the constraint intersection and denominator
by the same injection. There are no multiplicities to correct.
The resulting jet step is the untwisted step on the image set.

The integral interpolation law now identifies the approximating
sequence in the jet limit even when none of the nodes is fixed.
-/

open Function Filter Topology RationalAbcReading.Lifts
open RationalAbcReading.LocalGeometry.LinearSystems
open LatticeFiltration
open scoped NNReal

noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

namespace JetSteps

-- Reindexing for P.M12300:85–90 using the unguarded output.
theorem output_reindexed (N : Finset (OnePoint K)) (τ : OnePoint K ↪ OnePoint K)
    (R : ℕ) (z : OnePoint K → ℝ → M.Sub Unit) (s : OnePoint K) (a : ℝ) :
    output N τ R ⊥ z s a =
      output (N.map τ) id R ⊥ (fun v => z (invFun τ v)) (τ s) a := by
  have den : denominator (N.map τ) id R = denominator N τ R := by
    simp [denominator]
  have same (e : ℕ) :
      constraints (N.map τ) id R ⊥ (fun v => z (invFun τ v)) e = constraints N τ R ⊥ z e := by
    unfold constraints
    apply le_antisymm
    · refine le_iInf fun v => iInf_le_of_le ⟨τ v, Finset.mem_map.2 ⟨v, v.property, rfl⟩⟩ ?_
      simp only [id_eq, leftInverse_invFun τ.injective _, le_refl]
    · refine le_iInf fun v => ?_
      obtain ⟨v, hv⟩ := v
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hv
      refine iInf_le_of_le ⟨u, hu⟩ ?_
      simp only [id_eq, leftInverse_invFun τ.injective _, le_refl]
  unfold output
  rw [Finset.card_map]
  unfold coefficients
  rw [Finset.card_map]
  simp only [span, den, same, id_eq]

end JetSteps

variable {Y : Type} [MetricSpace Y] [MetricCone Y]
  {J : ProjectiveInterpolation K M.UnitFiltration Y} {q : ℕ}
  {σ : ℕ → OnePoint K ↪ OnePoint K}

theorem HasJetLimits.reindexed_tendsto
    (h : J.HasJetLimits (M := M) ⊥ id q (fun f => σ f))
    (integral : J.IntegralJetSteps) (hq : 1 < q)
    (N : Finset (OnePoint K)) (z : OnePoint K → M.UnitFiltration) (s : OnePoint K) :
    Tendsto (fun f => ((q : ℝ≥0) ^ f)⁻¹ • J.interpolate (N.map (σ f))
      (fun v => integerInput q f (z (invFun (σ f) v))) (σ f s)) atTop (𝓝 (J.interpolate N z s)) := by
  obtain ⟨y, lim, step⟩ := h N z s
  refine lim.congr fun f => LatticeFiltration.ext (funext fun a => ?_)
  have pos : 0 < (q : ℝ≥0) ^ f := pow_pos (Nat.cast_pos.2 (zero_lt_one.trans hq)) f
  simp only [id_eq] at step
  rw [step, JetSteps.output_reindexed N (σ f), step_smul_of_ne_zero (inv_ne_zero pos.ne'),
    integral (N.map (σ f)) (fun v => integerInput q f (z (invFun (σ f) v)))
      (σ f s) (f * q ^ f) (fun _ _ => integral_clipRound _ _)]
  simp only [NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast, div_inv_eq_mul]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
