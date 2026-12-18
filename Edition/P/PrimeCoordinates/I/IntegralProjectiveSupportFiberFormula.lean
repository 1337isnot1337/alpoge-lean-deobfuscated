/- Reading edition
Computes support fiber limits in affine charts. For stable integer-step data, adding
even SL₂ orbit weights shifts the limit by an orbit scaled by the maximizing pair score.
-/

module

public import P.PrimeCoordinates.S.SupportFiltrationEvalShift
public import P.PrimeCoordinates.P.PrimeProjectiveTripleConditions
import P.PrimeCoordinates.P.ProjectivePairScoresUnderBaseChange

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveSupportFibers
open MetricCone LocalModels Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem isIntegerStep_unitAction (u : M.toSubmoduleModel.endomorphismAlgebraˣ) {x : M.F} {R : ℕ} (h : IsIntegerStep x R) : IsIntegerStep (unitAction u x) R := by
  refine ⟨fun a => by rw [unitAction_step, unitAction_step, ← h.1], ?_, ?_⟩
  · rw [unitAction_step, h.2.1]
    exact FiniteRankModel.eq_of_le_of_dim_le le_top (dim_endoMap_unit u _).ge
  · rw [unitAction_step, h.2.2, SubmoduleModel.Sub.endoMap_bot]

theorem isIntegerStep_even_smul_orbit {S : SL2GradedModel M} {m : ℕ} (hS : S.toIntegerGrading.boundedStepSet m) (n : ℕ) (l : OnePoint K) :
    IsIntegerStep (((2 * n : ℕ) : ℝ≥0) • S.pointFiltration l) (2 * n * m) := by
  rw [SL2GradedModel.pointFiltration, ← unitAction_smul]
  exact isIntegerStep_unitAction _ (hS.isIntegerStep_even_smul n)

theorem norm_orbit_eq_norm_filtration (S : SL2GradedModel M) (l : OnePoint K) : norm2 (S.pointFiltration l) = norm2 S.toIntegerGrading.filtration := by
  rw [← sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _), ← inner_self, ← inner_self, SL2GradedModel.pointFiltration, unitAction_gram]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem supportFiberLimit_eq_genericFiber [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = embed2 p v) (z : OnePoint K → UnitFiltration M)
    (D : Data2 M C.card) (hg : ∀ v, D.g v = chartMatrix (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (embed2 p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    supportFiberLimit p (C.map (embed2 p)) z (embed2 p s) = D.supportFiltration.eval2 (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • embed2 p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  rw [← supportFiberLimit_GL_invariant p _ z _ γ⁻¹, back]
  refine supportFiberLimit_eq_filtration p _ _ _ D (fun v => (b (C.equivFin.symm v) : OnePoint K)) (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨u, hu⟩, by rw [Equiv.symm_apply_apply, back]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm u).2, rfl⟩, back _⟩
  · simp [Data2.formValue, hg, chartMatrix, point2]
  · rw [hz, inv_inv, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem setup_exists (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → UnitFiltration M) (hz : ∀ v ∈ C, ∃ R, IsIntegerStep (z (embed2 p v)) R) : ∃ D : Data2 M C.card,
      (∀ v, D.g v = chartMatrix (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (embed2 p (C.equivFin.symm v)) := by
  choose R hR using fun v : Fin C.card => hz _ (C.equivFin.symm v).2
  refine ⟨⟨fun v => chartMatrix (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w h => ?_, _, R, hR⟩,
    fun _ => rfl, fun _ => rfl⟩
  · rw [det_chartMatrix]; exact one_ne_zero
  · simpa [chartMatrix, hb.eq_iff, Subtype.val_inj, eq_comm] using h

theorem supportFiberLimit_even_weights {S : SL2GradedModel M} {m : ℕ} (hS : S.toIntegerGrading.boundedStepSet m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (hMaxPair : IsMaximizingPair (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → UnitFiltration M} (int : ∀ v ∈ C, ∃ R, IsIntegerStep (z (embed2 p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.IsStableUnderGradedShifts ((z (embed2 p v)).step a))
    (hz : ∀ v ∈ C, z' (embed2 p v) = ((2 * n v : ℕ) : ℝ≥0) • S.pointFiltration (embed2 p v) ⊞₂ z (embed2 p v)) (s : OnePoint (ZMod p)) :
    supportFiberLimit p (C.map (embed2 p)) z' (embed2 p s) = ((diagonalPairScore (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.pointFiltration (embed2 p (projectivePairEval f g s)) ⊞₂ supportFiberLimit p (C.map (embed2 p)) z (embed2 p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := exists_affine_chart_for_finite_field (algebraMap (ZMod p) K)
  have inj : Function.Injective b := fun v w h => (embed2 (K := K) p).injective (by
    rw [← show γ • (b v : OnePoint K) = embed2 p v from hb v, h]; exact hb w)
  obtain ⟨F, G, co, hScoreEq, val, max⟩ := exists_maximizing_pair_in_chart (algebraMap (ZMod p) K) hMaxPair γ (fun v => b v) hb
  obtain ⟨D, hg, hD⟩ := setup_exists p C inj z int
  obtain ⟨D', hg', hD'⟩ := setup_exists p C inj z' fun v hv => by
    obtain ⟨R, hR⟩ := int v hv
    exact ⟨_, hz v hv ▸ (isIntegerStep_even_smul_orbit hS _ _).box hR⟩
  have idx := pairScore_reindex_equivFin (fun v => 2 * n v) C (fun v => (b v : OnePoint K)) (embed2 p)
  have := S.supportFiltration_eval_shift hS D D' (fun v => b (C.equivFin.symm v)) (fun v => embed2 p (C.equivFin.symm v))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v => hD v ▸ hy _ (C.equivFin.symm v).2) (fun v => by rw [hD, hD', hz _ (C.equivFin.symm v).2]) co
    (fun F' G' h => by rw [idx, idx]; exact (max F' G' h).trans hScoreEq.ge) (b s)
  rw [supportFiberLimit_eq_genericFiber p C hb z D hg hD, supportFiberLimit_eq_genericFiber p C hb z' D' hg' hD', this, idx, val]
  exact congrArg (fun t : ℤ => (t.toNat : ℝ≥0) • _ ⊞₂ _) hScoreEq

end AuxiliaryTheory.PrimeCoordinates.ProjectiveSupportFibers
