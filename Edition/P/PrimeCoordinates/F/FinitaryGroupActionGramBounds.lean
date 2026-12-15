/- Reading edition
Proves that Gram pairings are invariant under group actions and bounded for vectors fixed
by stabilizers. Coordinate swaps in the finitary linear group act compatibly on basis
vectors and on equivariant filtration pairs.
-/

module

public import P.PrimeCoordinates.S.StepFiberDefectData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

section Central
variable {K : Type} [Field K] {G : Type} [Group G] {M : FiniteRankModel.{0} K} {a : GroupAction2 G M}

theorem GroupAction2.gram_to_filtration2 (a : GroupAction2 G M) (g : G) (x y : M.F) : pairing2 (a.toFiltration3 g x) (a.toFiltration3 g y) = pairing2 x y :=
  gram_mapFiltration _ _ x y

theorem GroupAction2.gram_toFiltration_fixed {u : M.F} (hu : ∀ g, a.toFiltration3 g u = u) (g : G) (x : M.F) :
    pairing2 (a.toFiltration3 g x) u = pairing2 x u := by
  rw [← a.gram_to_filtration2 g x u, hu]

theorem HasUniversalOppositesForFixedPoints.exists_opposite_orthogonal_on (hc : HasUniversalOppositesForFixedPoints a) {u : M.F} (hu : ∀ g, a.toFiltration3 g u = u) :
    ∃ (N : FiniteRankModel.{0} K) (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
      (h : ∀ ι [Fintype ι] (A : M.Sub ι), FiniteRankModel.size2 (M := N) (φ.app ι A) = FiniteRankModel.size2 A) (n n' : N.F),
      Filtration2.IsOpposite n n' ∧ norm2 n = norm2 u ∧ (∀ x, Filtration2.CancelsOnSteps n n' (FiniteRankModel.mapFiltration φ (h Unit) x)) ∧
        ∀ x, pairing2 (FiniteRankModel.mapFiltration φ (h Unit) x) n = -pairing2 x u := by
  obtain ⟨N, φ, h, v, hWitness, hk⟩ := hc u hu
  refine ⟨N, φ, h, v, FiniteRankModel.mapFiltration φ (h Unit) u, hWitness.symm, ?_, fun x => (hk x).symm, fun x => ?_⟩
  · rw [(norm_inner_dist_of_box_eq_zero hWitness).1, norm_mapFiltration]
  · linarith [(hWitness.compatible_iff_inner_add_eq_zero _).1 (hk x), gram_mapFiltration φ (h Unit) x u]

theorem HasUniversalOppositesForFixedPoints.gram_add_fixed_le (hc : HasUniversalOppositesForFixedPoints a) {u : M.F} (hu : ∀ g, a.toFiltration3 g u = u) (x y : M.F) :
    pairing2 (x ⊞₂ y) u ≤ pairing2 x u + pairing2 y u := by
  obtain ⟨N, φ, h, n, n', hn, -, hk, hip⟩ := hc.exists_opposite_orthogonal_on hu
  have hs := hn.inner_box_of_compatible (hk x) (hk y)
  simp only [← isoTransfer_add, inner_comm n, hip] at hs
  linarith

theorem HasUniversalOppositesForFixedPoints.sublevel_gram_fixed (hc : HasUniversalOppositesForFixedPoints a) {u : M.F} (hu : ∀ g, a.toFiltration3 g u = u) {t : ℝ}
    (ht : 0 ≤ t) : ClosedConvexSet {x | pairing2 x u ≤ t} := by
  refine ⟨isClosed_le (by unfold pairing2 norm2; fun_prop) continuous_const, fun x hx y hy s hs => ?_,
    ⟨0, by simpa using ht⟩⟩
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  rw [geodesic_eq_smul_box x y hs]
  refine (hc.gram_add_fixed_le hu _ _).trans ?_
  rw [inner_smul_left2, inner_smul_left2, Real.coe_toNNReal _ (by linarith [hs.2]),
    Real.coe_toNNReal _ hs.1]
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hs.2), mul_le_mul_of_nonneg_left hy hs.1]

end Central

section Basics
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}

theorem swapGen_apply_basis (i j : ℕ) : (swapCoords p i j).1 (e p i) = e p j := by
  simp [swapCoords]

theorem swapGen_apply_dual (i j : ℕ) : dualAction (swapCoords p i j) (coordForm2 p i) = coordForm2 p j := by
  simp [swapCoords]

theorem EquivariantFiltrationPair.toFiltration_f (X : EquivariantFiltrationPair a) (n : ℕ) : a.toFiltration3 (swapCoords p 0 n) (X.f 0) = X.f n := by
  rw [X.F_equivariant2 _ _ (e_ne_zero2 0), swapGen_apply_basis]

theorem EquivariantFiltrationPair.toFiltration_h (X : EquivariantFiltrationPair a) (n : ℕ) : a.toFiltration3 (swapCoords p 0 n) (X.h 0) = X.h n :=
  (X.H_equivariant _ _ (admissible_coordForm 0)).trans (congrArg X.H (swapGen_apply_dual 0 n))

theorem finitaryGL.exists_map_basis {v : CoordSpace p} (hWitness : v ≠ 0) : ∃ g : finitaryGL p, g.1 (e p 0) = v := by
  obtain ⟨φ, hφ, hd⟩ := exists_admissible_dual_forms (fun _ : Fin 1 => v) (linearIndependent_unique_iff.2 hWitness)
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization (fun _ : Fin 1 => v) φ hφ hd
  exact ⟨g, by simpa using (hg 0).1⟩

theorem EquivariantFiltrationPair.gram_fixed_nonpos (X : EquivariantFiltrationPair a) {u : M.F} (hu : ∀ g, a.toFiltration3 g u = u) :
    (∀ v ≠ 0, pairing2 (X.F v) u ≤ 0) ∧ pairing2 (X.h 0) u ≤ 0 := by
  have hF : ∀ v ≠ 0, pairing2 (X.F v) u = pairing2 (X.f 0) u := fun v hWitness => by
    obtain ⟨g, rfl⟩ := finitaryGL.exists_map_basis hWitness
    rw [← X.F_equivariant2 g _ (e_ne_zero2 0), GroupAction2.gram_toFiltration_fixed hu]
  have hf := inner_lower_bound_nonpos_of_growth (fun n => (X.partialBoxSum_norm_sq (Function.Embedding.refl ℕ) n).1.le)
    fun i => (hF _ (e_ne_zero2 _)).ge
  refine ⟨fun v hWitness => (hF v hWitness).trans_le hf, inner_lower_bound_nonpos_of_growth (ξ := u)
    (fun n => (X.partialBoxSum_norm_sq (Function.Embedding.refl ℕ) n).2.le) fun i => ?_⟩
  change _ ≤ pairing2 (X.h i) u
  rw [← X.toFiltration_h i, GroupAction2.gram_toFiltration_fixed hu]

variable {w : M.F} (hw : ∀ g, a.toFiltration3 (reindexHom p succEmbedding g) w = w)
include hw

theorem action_eq_swap_of_basis_eq {g : finitaryGL p} {n : ℕ} (h : g.1 (e p 0) = e p n)
    (h' : dualAction g (coordForm2 p 0) = coordForm2 p n) : a.toFiltration3 g w = a.toFiltration3 (swapCoords p 0 n) w := by
  have fix : ∀ k : finitaryGL p, k.1 (e p 0) = e p 0 → dualAction k (coordForm2 p 0) = coordForm2 p 0 →
      a.toFiltration3 k w = w := fun k h₁ h₂ => (exists_reindex_succ_of_fix_first k h₁ h₂).elim fun k' hk => hk ▸ hw k'
  have hs := fix (swapCoords p 0 n * swapCoords p 0 n) (by simp [swapCoords, LinearEquiv.mul_apply])
    (by change dualAction (swapCoords p 0 n) (dualAction (swapCoords p 0 n) (coordForm2 p 0)) = _; simp [swapCoords])
  have hg := fix (swapCoords p 0 n * g) (by simp [swapCoords, LinearEquiv.mul_apply, h])
    (by change dualAction (swapCoords p 0 n) (dualAction g (coordForm2 p 0)) = _; rw [h']; simp [swapCoords])
  rw [GroupAction2.act_mul] at hs hg
  exact (isometry_mapFiltration _ _).injective (hg.trans hs.symm)

theorem action_comp_swap_eq {g : finitaryGL p} {m n : ℕ} (h : g.1 (e p m) = e p n)
    (h' : dualAction g (coordForm2 p m) = coordForm2 p n) :
    a.toFiltration3 g (a.toFiltration3 (swapCoords p 0 m) w) = a.toFiltration3 (swapCoords p 0 n) w := by
  rw [← GroupAction2.act_mul]
  exact action_eq_swap_of_basis_eq hw (by simp [swapCoords, LinearEquiv.mul_apply, h])
    (by change dualAction g (dualAction (swapCoords p 0 m) (coordForm2 p 0)) = _; simp [swapCoords, h'])

theorem isSwapSymmetric_swapOrbit : IsSwapSymmetric fun n => a.toFiltration3 (swapCoords p 0 n) w := fun i j =>
  ⟨a.toFiltration3 (swapCoords p i j), isometry_mapFiltration _ _, isoTransfer_smul _ _,
    fun _ => action_comp_swap_eq hw (by simp [swapCoords]) (by simp [swapCoords])⟩

theorem vertexProduct_swapOrbit_invariant (g : finitaryGL p) :
    a.toFiltration3 g (vertexProduct fun n => a.toFiltration3 (swapCoords p 0 n) w) = vertexProduct fun n => a.toFiltration3 (swapCoords p 0 n) w := by
  refine (isSwapSymmetric_swapOrbit hw).limit_fixed_of_eventually_fixed (isometry_mapFiltration _ _) ?_
  filter_upwards [g.2, finitaryGL.eventually_fix_coordForm g] with n h₁ h₂
  exact action_comp_swap_eq hw h₁ h₂

theorem gram_le_vertexProduct_of_fixed {z : M.F} (hz : ∀ g, a.toFiltration3 (reindexHom p succEmbedding g) z = z) :
    pairing2 z (a.toFiltration3 (swapCoords p 0 1) w) ≤ pairing2 z (vertexProduct fun n => a.toFiltration3 (swapCoords p 0 n) w) := by
  rw [inner_comm, inner_comm z]
  refine (isSwapSymmetric_swapOrbit hw).le_inner_limit_of_eventually (eventually_atTop.2 ⟨1, fun n hn => le_of_eq ?_⟩)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hk : a.toFiltration3 (reindexHom p succEmbedding (swapCoords p 0 k)) (a.toFiltration3 (swapCoords p 0 1) w) =
      a.toFiltration3 (swapCoords p 0 (k + 1)) w :=
    action_comp_swap_eq hw (by rw [reindexHom_swapCoords]; simp [swapCoords]) (by rw [reindexHom_swapCoords]; simp [swapCoords])
  change _ = pairing2 (a.toFiltration3 (swapCoords p 0 (k + 1)) w) z
  rw [← hk, ← GroupAction2.gram_to_filtration2 a (reindexHom p succEmbedding (swapCoords p 0 k)) (a.toFiltration3 (swapCoords p 0 1) w) z, hz]

end Basics

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {X : EquivariantFiltrationPair a} {ε : ℝ} (Φ : EquivariantFamilyData X ε)

theorem EquivariantFamilyData.gram_shiftedVertexProduct_fixed_le (hc : HasUniversalOppositesForFixedPoints a) (hΦ : Φ.BoundedTensorSublattice ε) {u : M.F}
    (hu : ∀ g, a.toFiltration3 g u = u) : pairing2 Φ.shiftedVertexProduct u ≤ ε * norm2 u := by
  obtain ⟨N, φ, h, n, n', hn, hnSpec, hk, hip⟩ := hc.exists_opposite_orthogonal_on hu
  have hX := X.gram_fixed_nonpos hu
  have st := hΦ N φ h n n' hn hk
  simp only [hip, hnSpec, Finset.sum_neg_distrib] at st
  have hsum : ∑ s, pairing2 (X.F (projectiveVector s)) u ≤ 0 :=
    Finset.sum_nonpos fun s _ => hX.1 _ (projective_vector_ne_zero s)
  have hm : ∀ m, pairing2 (Φ.H (e p m)) u ≤ ε * norm2 u := fun m => by
    rw [← swapGen_apply_basis 0 m, ← Φ.H_equivariant _ _ (e_ne_zero2 0), GroupAction2.gram_toFiltration_fixed hu]
    linarith
  have hε : 0 ≤ ε := (abs_nonneg _).trans Φ.norm
  have hb : pairing2 Φ.b u ≤ ε * norm2 u :=
    Φ.swap_action.limit_mem_of_eventually_mem (hc.sublevel_gram_fixed hu (mul_nonneg hε (normOf_nonneg u))) (Eventually.of_forall hm)
  refine (hc.gram_add_fixed_le hu _ _).trans ?_
  rw [inner_smul_left2]
  linarith [mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg (((p : ℝ≥0) + 1) / 2)) hX.2]

theorem EquivariantFamilyData.shiftedVertexProduct_invariant {ε' : ℝ} (Ψ : EquivariantFamilyData X.dualValuation ε') (g : finitaryGL p) :
    a.toFiltration3 (reindexHom p succEmbedding g) Ψ.shiftedVertexProduct = Ψ.shiftedVertexProduct := by
  have hΨ := Ψ.action_shiftedVertexProduct_eq (tau2 p g)
  rwa [GroupAction2.induced_comp, tau_reindexHom, tau_tau] at hΨ

end AuxiliaryTheory.PrimeCoordinates
