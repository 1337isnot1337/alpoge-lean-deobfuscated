/- Reading edition
When w is fixed by the reindexed group, proves that runningMeanLimit of the
coordinate-swap orbit is invariant under finitary GL. Also proves shifted invariance and,
with the extra fixed-point hypotheses, pairing2 Φ.shiftedVertexProduct u ≤ ε * norm2 u.
-/

module

public import P.PrimeCoordinates.E.EquivariantStepFiberTransport

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

section Central
variable {K : Type} [Field K] {G : Type} [Group G] {M : FiniteRankModel.{0} K} {a : GroupAction2 G M}

theorem GroupAction2.gram_toFiltration (a : GroupAction2 G M) (g : G) (x y : M.F) : pairing2 (a.toFiltration3 g x) (a.toFiltration3 g y) = pairing2 x y := gram_mapFiltration _ _ x y

theorem GroupAction2.gram_toFiltration_fixed {u : M.F} (hu : ∀ g, a.toFiltration3 g u = u) (g : G) (x : M.F) : pairing2 (a.toFiltration3 g x) u = pairing2 x u := by
  rw [← a.gram_toFiltration g x u, hu]

theorem HasUniversalOppositesForFixedPoints.exists_opposite_neg_gram_on (hc : HasUniversalOppositesForFixedPoints a) {u : M.F} (hu : ∀ g, a.toFiltration3 g u = u) :
    ∃ (N : FiniteRankModel.{0} K) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteRankModel.relativeDimension (M := N) (φ.app ι A) = FiniteRankModel.relativeDimension A) (n n' : N.F),
      Filtration2.IsOpposite n n' ∧ norm2 n = norm2 u ∧ (∀ x, Filtration2.CancelsOnSteps n n' (FiniteRankModel.mapFiltration φ (h Unit) x)) ∧
        ∀ x, pairing2 (FiniteRankModel.mapFiltration φ (h Unit) x) n = -pairing2 x u := by
  obtain ⟨N, φ, h, u', hOpp, eval_pairing_cancels⟩ := hc u hu
  refine ⟨N, φ, h, u', _, (box_comm _ _).trans hOpp, ?_, fun x t => (add_comm _ _).trans (eval_pairing_cancels x t), fun x => ?_⟩
  · rw [(norm_inner_dist_of_box_eq_zero hOpp).1, norm_mapFiltration]
  · have := (hOpp.compatible_iff_inner_add_eq_zero _).1 (eval_pairing_cancels x)
    rw [gram_mapFiltration] at this
    linarith

theorem HasUniversalOppositesForFixedPoints.gram_add_fixed_le (hc : HasUniversalOppositesForFixedPoints a) {u : M.F} (hu : ∀ g, a.toFiltration3 g u = u) (x y : M.F) :
    pairing2 (x ⊞₂ y) u ≤ pairing2 x u + pairing2 y u := by
  obtain ⟨N, φ, h, n, n', -, -, -, e⟩ := hc.exists_opposite_neg_gram_on hu
  have := inner_add_le_inner_box n (FiniteRankModel.mapFiltration φ (h Unit) x) (FiniteRankModel.mapFiltration φ (h Unit) y)
  simp only [← isoTransfer_add, inner_comm n, e] at this
  linarith

theorem HasUniversalOppositesForFixedPoints.sublevel_gram_fixed (hc : HasUniversalOppositesForFixedPoints a) {u : M.F} (hu : ∀ g, a.toFiltration3 g u = u) {t : ℝ} (ht : 0 ≤ t) :
    NonemptyClosedConvexSet {x | pairing2 x u ≤ t} := by
  refine ⟨isClosed_le (continuous_inner2.comp (continuous_id.prodMk continuous_const)) continuous_const,
    fun x hx y hy s hs => ?_, 0, by simpa using ht⟩
  have := hc.gram_add_fixed_le hu ((1 - s).toNNReal • x) (s.toNNReal • y)
  rw [← geodesic_eq_smul_box x y hs, inner_smul_left2, inner_smul_left2, Real.coe_toNNReal _ hs.1,
    Real.coe_toNNReal _ (sub_nonneg.2 hs.2)] at this
  have h₁ := mul_le_mul_of_nonneg_left (show pairing2 x u ≤ t from hx) (sub_nonneg.2 hs.2)
  have h₂ := mul_le_mul_of_nonneg_left (show pairing2 y u ≤ t from hy) hs.1
  change pairing2 (interp x y s) u ≤ t
  linarith
end Central

section PointedCurveExistence
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}

theorem swapGen_apply_basis (i j : ℕ) : (swapCoords p i j).1 (e p i) = e p j := by
  rw [swapCoords, ofFinitaryPerm_e, Equiv.swap_apply_left]

theorem swapGen_apply_dual (i j : ℕ) : dualAction (swapCoords p i j) (coordForm2 p i) = coordForm2 p j := by
  rw [swapCoords, dualAction_ofFinitaryPerm_coordForm, Equiv.swap_apply_left]

theorem EquivariantFiltrationPair.toFiltration_f (X : EquivariantFiltrationPair a) (n : ℕ) : a.toFiltration3 (swapCoords p 0 n) (X.f 0) = X.f n := by
  rw [X.F_equivariant _ _ (e_ne_zero2 0), swapGen_apply_basis]

theorem EquivariantFiltrationPair.toFiltration_h (X : EquivariantFiltrationPair a) (n : ℕ) : a.toFiltration3 (swapCoords p 0 n) (X.h 0) = X.h n := by
  rw [X.G_equivariant _ _ (admissible_coordForm 0)]
  exact congrArg X.H (swapGen_apply_dual 0 n)

theorem finitaryGL.exists_map_basis {v : CoordSpace p} (hvNe : v ≠ 0) : ∃ g : finitaryGL p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, h⟩ := exists_admissible_dual_forms (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 hvNe)
  obtain ⟨g, hg⟩ := finitaryGL.exists_map_dual_frame _ φ hφ h
  exact ⟨g, (hg 0).1⟩

theorem EquivariantFiltrationPair.gram_fixed_nonpos (X : EquivariantFiltrationPair a) {u : M.F} (hu : ∀ g, a.toFiltration3 g u = u) :
    (∀ v ≠ 0, pairing2 (X.F v) u ≤ 0) ∧ pairing2 (X.h 0) u ≤ 0 := by
  have norm := fun n => X.partialBoxSum_norm_sq (Function.Embedding.refl ℕ) n
  refine ⟨fun v hvNe => ?_, inner_lower_bound_nonpos_of_growth (x := X.h) (ξ := u) (fun n => (norm n).2.le) fun n => ?_⟩
  · obtain ⟨g, rfl⟩ := finitaryGL.exists_map_basis hvNe
    rw [← X.F_equivariant g _ (e_ne_zero2 0), GroupAction2.gram_toFiltration_fixed hu]
    refine inner_lower_bound_nonpos_of_growth (x := X.f) (ξ := u) (fun n => (norm n).1.le) fun n => ?_
    rw [← X.toFiltration_f n, GroupAction2.gram_toFiltration_fixed hu]
  · rw [← X.toFiltration_h n, GroupAction2.gram_toFiltration_fixed hu]

variable {w : M.F} (hw : ∀ g, a.toFiltration3 (reindexHom p succEmbedding g) w = w)
include hw

theorem action_eq_swap_of_basis_eq {g : finitaryGL p} {n : ℕ} (h : g.1 (e p 0) = e p n) (h' : dualAction g (coordForm2 p 0) = coordForm2 p n) :
    a.toFiltration3 g w = a.toFiltration3 (swapCoords p 0 n) w := by
  obtain ⟨g', e⟩ := exists_reindex_succ_of_fix_first ((swapCoords p 0 n)⁻¹ * g)
    ((swapCoords p 0 n).1.symm_apply_eq.2 (h.trans (swapGen_apply_basis 0 n).symm)) (LinearMap.ext fun v => by
      have h₁ := LinearMap.congr_fun h' ((swapCoords p 0 n).1 v)
      have h₂ := LinearMap.congr_fun (swapGen_apply_dual 0 n) ((swapCoords p 0 n).1 v)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h₁ h₂
      exact h₁.trans h₂.symm)
  rw [← mul_inv_cancel_left (swapCoords p 0 n) g, GroupAction2.act_mul, ← e, hw]

theorem action_comp_swap_eq {g : finitaryGL p} {m n : ℕ} (h : g.1 (e p m) = e p n) (h' : dualAction g (coordForm2 p m) = coordForm2 p n) :
    a.toFiltration3 g (a.toFiltration3 (swapCoords p 0 m) w) = a.toFiltration3 (swapCoords p 0 n) w := by
  rw [← GroupAction2.act_mul]
  exact action_eq_swap_of_basis_eq hw ((congrArg g.1 (swapGen_apply_basis 0 m)).trans h)
    ((congrArg (dualAction g) (swapGen_apply_dual 0 m)).trans h')

theorem isSwapSymmetric_swapOrbit : IsSwapSymmetric fun n => a.toFiltration3 (swapCoords p 0 n) w := fun i j =>
  ⟨a.toFiltration3 (swapCoords p i j), isometry_mapFiltration _ _, isoTransfer_smul _ _, fun n =>
    action_comp_swap_eq hw (ofFinitaryPerm_e _ _ n) (dualAction_ofFinitaryPerm_coordForm _ _ n)⟩

theorem vertexProduct_swapOrbit_invariant (g : finitaryGL p) :
    a.toFiltration3 g (runningMeanLimit fun n => a.toFiltration3 (swapCoords p 0 n) w) = runningMeanLimit fun n => a.toFiltration3 (swapCoords p 0 n) w := by
  refine (isSwapSymmetric_swapOrbit hw).limit_fixed_of_eventually_fixed (isometry_mapFiltration _ _) ?_
  filter_upwards [g.2, finitaryGL.eventually_fix_coordForm g] with n h h' using action_comp_swap_eq hw h h'

theorem gram_le_vertexProduct_of_fixed {z : M.F} (hz : ∀ g, a.toFiltration3 (reindexHom p succEmbedding g) z = z) :
    pairing2 z (a.toFiltration3 (swapCoords p 0 1) w) ≤ pairing2 z (runningMeanLimit fun n => a.toFiltration3 (swapCoords p 0 n) w) := by
  rw [inner_comm z (runningMeanLimit _)]
  refine (isSwapSymmetric_swapOrbit hw).le_inner_limit_of_eventually ((eventually_ge_atTop 1).mono fun n hn => le_of_eq ?_)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e : reindexHom p succEmbedding (swapCoords p 0 n) = swapCoords p 1 (n + 1) := reindexHom_swapCoords succEmbedding 0 n
  rw [← a.gram_toFiltration (swapCoords p 1 (n + 1)), action_comp_swap_eq hw (swapGen_apply_basis 1 _) (swapGen_apply_dual 1 _), ← e, hz, inner_comm]
end PointedCurveExistence

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X : EquivariantFiltrationPair a} {ε : ℝ} (Φ : EquivariantFamilyData X ε)

theorem EquivariantFamilyData.gram_shiftedVertexProduct_fixed_le (hc : HasUniversalOppositesForFixedPoints a) (hΦ : Φ.HasUniversalPairingLowerBound ε) {u : M.F} (hu : ∀ g, a.toFiltration3 g u = u) :
    pairing2 Φ.shiftedVertexProduct u ≤ ε * norm2 u := by
  obtain ⟨hF, hH⟩ := X.gram_fixed_nonpos hu
  have h₀ : pairing2 Φ.H₀ u ≤ ε * norm2 u := by
    obtain ⟨N, φ, h, n, n', hOpp, norm, eval_pairing_cancels, e⟩ := hc.exists_opposite_neg_gram_on hu
    have pos := hΦ N φ h n n' hOpp eval_pairing_cancels
    simp only [e, norm] at pos
    have : 0 ≤ ∑ s, -pairing2 (X.F (projectiveVector s)) u := Finset.sum_nonneg fun s _ => neg_nonneg.2 (hF _ (projectiveVector_ne_zero s))
    linarith
  have hb : pairing2 Φ.b u ≤ ε * norm2 u := by
    refine Φ.pairwise_H_basis.limit_mem_of_eventually_mem (hc.sublevel_gram_fixed hu (mul_nonneg ((abs_nonneg _).trans Φ.norm) (normOf_nonneg u)))
      (.of_forall fun n => ?_)
    have e : a.toFiltration3 (reindexHom p succEmbedding (swapCoords p 0 n)) Φ.H₀ = Φ.H (e p n) := by
      rw [Φ.G_equivariant _ _ (e_ne_zero2 0), swapGen_apply_basis]
    rwa [Set.mem_ofPred_eq, ← e, GroupAction2.gram_toFiltration_fixed hu]
  have := hc.gram_add_fixed_le hu Φ.b ((((p : ℝ≥0) + 1) / 2) • X.h 0)
  rw [inner_smul_left2] at this
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hH
  exact this.trans (by linarith)

theorem EquivariantFamilyData.shiftedVertexProduct_invariant {ε' : ℝ} (Ψ : EquivariantFamilyData X.dual ε') (g : finitaryGL p) : a.toFiltration3 (reindexHom p succEmbedding g) Ψ.shiftedVertexProduct = Ψ.shiftedVertexProduct := by
  have := Ψ.action_shiftedVertexProduct_eq (tau2 p g)
  rwa [GroupAction2.induced_comp, tau_reindexHom, tau_tau] at this

end AuxiliaryTheory.PrimeCoordinates
