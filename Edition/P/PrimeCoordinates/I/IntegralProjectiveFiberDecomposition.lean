/- Reading edition
Realizes projective support fiber limits as generic fibers and derives a decomposition for
even integral point weights using maximizing polynomial pairs.
-/

module
public import P.PrimeCoordinates.P.PencilPairScoreFiberShift
public import P.PrimeCoordinates.P.ProjectiveTripleCompatibilityDefs
import P.PrimeCoordinates.P.ProjectivePairBaseChange

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiniteFieldDist
open MetricCone LocalModels Matrix
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem isIntegerStep_unitAction (u : M.toSubmoduleModel.endomorphismAlgebraˣ) {x : M.F} {R : ℕ} (h : IsIntegerStep x R) : IsIntegerStep (unitAction u x) R := by
  obtain ⟨hint, htop, hbot⟩ := h
  refine ⟨fun a => ?_, ?_, ?_⟩
  · rw [unitAction_step, unitAction_step, hint a]
  · rw [unitAction_step, htop]
    exact FiniteRankModel.eq_of_le_of_dim_le le_top (dim_endoMap_unit u _).ge
  · rw [unitAction_step, hbot, SubmoduleModel.Sub.endoMap_bot]

theorem isIntegerStep_even_smul_orbit {S : SL2GradedModel M} {m : ℕ} (hS : S.toIntegerGrading.boundedStepSet m) (n : ℕ) (l : OnePoint K) :
    IsIntegerStep (((2 * n : ℕ) : ℝ≥0) • S.pointFiltration l) (2 * n * m) := by
  rw [SL2GradedModel.pointFiltration, ← unitAction_smul]
  exact isIntegerStep_unitAction _ (hS.isIntegerStep_even_smul n)

theorem norm_orbit_eq_norm_filtration (S : SL2GradedModel M) (l : OnePoint K) : norm2 (S.pointFiltration l) = norm2 S.toIntegerGrading.filtration := by
  have h := unitAction_gram (S.ρ (weylOrUnipotent l)) S.toIntegerGrading.filtration S.toIntegerGrading.filtration
  rw [inner_self, inner_self] at h
  exact (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 h

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem supportFiberLimit_eq_genericFiber [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = embed2 p v) (z : OnePoint K → TriBits M)
    (D : Data2 M C.card) (hg : ∀ v, D.g v = chartMatrix (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (embed2 p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    supportFiberLimit p (C.map (embed2 p)) z (embed2 p s) = D.supportFiltration.eval2 (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • embed2 (K := K) p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  have key := supportFiberLimit_GL_invariant (p := p) (N := (C.map (embed2 p)).image (γ⁻¹ • ·)) (z := fun v => z (γ • v))
    (s := ((b s : K) : OnePoint K)) γ
  simp only [Finset.image_image, Function.comp_def, smul_inv_smul, Finset.image_id', hb] at key
  rw [key, supportFiberLimit_eq_filtration (p := p) (D := D) (nd := fun v => (b (C.equivFin.symm v) : OnePoint K))]
  · rfl
  · intro w
    simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨v, hWitness, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨v, hWitness⟩, by simp [back]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm i).2, rfl⟩, back _⟩
  · intro v
    simp [Data2.ratio_scalar_descends, hg, chartMatrix, point2]
  · intro v
    simp [hz, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem exists_data (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → TriBits M) (hz : ∀ v ∈ C, ∃ R, IsIntegerStep (z (embed2 p v)) R) : ∃ D : Data2 M C.card,
      (∀ v, D.g v = chartMatrix (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (embed2 p (C.equivFin.symm v)) := by
  choose! R hR using hz
  refine ⟨⟨fun v => chartMatrix (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w hvw => ?_,
    fun v => z (embed2 p (C.equivFin.symm v)), fun v => R (C.equivFin.symm v),
    fun v => hR _ (C.equivFin.symm v).2⟩, fun _ => rfl, fun _ => rfl⟩
  · simp [chartMatrix, Matrix.det_fin_two]
  · intro h
    apply hb.ne fun e => hvw (C.equivFin.symm.injective (Subtype.ext e))
    simpa [chartMatrix] using h.symm

theorem support_fiber_limit_add {S : SL2GradedModel M} {m : ℕ} (hS : S.toIntegerGrading.boundedStepSet m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (hWeightRelation2 : IsMaximizingPair (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → TriBits M} (int : ∀ v ∈ C, ∃ R, IsIntegerStep (z (embed2 p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.BoundedTensorSublattice ((z (embed2 p v)).step a))
    (hz : ∀ v ∈ C, z' (embed2 p v) = ((2 * n v : ℕ) : ℝ≥0) • S.pointFiltration (embed2 p v) ⊞₂ z (embed2 p v)) (s : OnePoint (ZMod p)) :
    supportFiberLimit p (C.map (embed2 p)) z' (embed2 p s) = ((diagonalPairScore (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.pointFiltration (embed2 p (projectivePairEval f g s)) ⊞₂ supportFiberLimit p (C.map (embed2 p)) z (embed2 p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := exists_affine_chart_for_finite_field (algebraMap (ZMod p) K)
  have hb' : ∀ v, γ • (b v : OnePoint K) = embed2 p v := hb
  have hbInjective : Function.Injective b := fun v w h => (embed2 p).injective (by rw [← hb', ← hb', h])
  have hEmbeddedBoundExists : ∀ v ∈ C, ∃ R, IsIntegerStep (z' (embed2 p v)) R := fun v hWitness => by
    obtain ⟨R, hR⟩ := int v hWitness
    rw [hz v hWitness]
    exact ⟨_, (isIntegerStep_even_smul_orbit hS (n v) _).box hR⟩
  obtain ⟨D, hg, hSetup⟩ := exists_data p C hbInjective z int
  obtain ⟨D', hg', hDualSetup⟩ := exists_data p C hbInjective z' hEmbeddedBoundExists
  obtain ⟨F, G, hFG, hGapLe, hVal, hLocal⟩ :=
    exists_maximizing_pair_in_chart (algebraMap (ZMod p) K) hWeightRelation2 γ (fun v => (b v : OnePoint K)) hb
  have hEmbeddingEqMap : ∀ v, embed2 (K := K) p v = v.map (algebraMap (ZMod p) K) := fun _ => rfl
  have reindexHom := fun F' G' : K[X] => pairScore_reindex_equivFin (fun v => 2 * n v) C (fun v => (b v : OnePoint K))
      (fun v => v.map (algebraMap (ZMod p) K)) F' G'
  have key := SL2GradedModel.supportFiltration_eval_shift S hS D D' (fun v => b (C.equivFin.symm v))
    (fun v => (C.equivFin.symm v : OnePoint (ZMod p)).map (algebraMap (ZMod p) K))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v a => by rw [hSetup]; exact hy _ (C.equivFin.symm v).2 a)
    (fun v => by rw [hDualSetup, hSetup, ← hEmbeddingEqMap]; exact hz _ (C.equivFin.symm v).2) hFG
    (fun f' g' h => by rw [reindexHom, reindexHom, hGapLe]; exact hLocal f' g' h) (b s)
  rw [supportFiberLimit_eq_genericFiber p C hb' z' D' hg' hDualSetup s, supportFiberLimit_eq_genericFiber p C hb' z D hg hSetup s, key, reindexHom, hGapLe, hVal, hEmbeddingEqMap]

end AuxiliaryTheory.PrimeCoordinates.FiniteFieldDist
