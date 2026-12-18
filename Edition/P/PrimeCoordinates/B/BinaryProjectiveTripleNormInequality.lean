/- Reading edition
Projective changes of coordinates preserve fibre limit norms. For p = 2 the line count
in the projective plane gives a squared norm bound for the limit at ∞ on {0,1,∞}.
-/

module

public import P.PrimeCoordinates.P.PlaneFiltrationMomentCounting
import P.PrimeCoordinates.P.ProjectiveLineFirstMoments

@[expose] public section

open scoped NNReal BigOperators OnePoint
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace BinaryProjectiveTriple
open MetricCone LocalModels Classical
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}

abbrev zeroOneInfinity (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}

section GeneralLinear
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem fiber_norm_eq_of_projective_reindex (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    norm2 (supportFiberLimit p N w s) = norm2 (supportFiberLimit p N z s) := by
  rw [← supportFiberLimit_GL_invariant p N z s γ, norm_supportFiberLimit_indep p N w s (γ • s), hN]
  refine congrArg norm2 (supportFiberLimit_congr p N _ _ _ fun v hVMem => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (hN.symm ▸ hVMem)
  rw [inv_smul_smul, h u hu]

variable {z w : OnePoint K → M.F}

theorem fiber_norm_swap_zero_one (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    norm2 (supportFiberLimit p (zeroOneInfinity K) w s) = norm2 (supportFiberLimit p (zeroOneInfinity K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine fiber_norm_eq_of_projective_reindex γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]

theorem fiber_norm_swap_one_infty (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    norm2 (supportFiberLimit p (zeroOneInfinity K) w s) = norm2 (supportFiberLimit p (zeroOneInfinity K) z s) := by
  let γ : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp)
  have e₀ : γ • ((0 : K) : OnePoint K) = (0 : K) := by simp [γ, OnePoint.smul_some_eq_ite]
  have e₁ : γ • ((1 : K) : OnePoint K) = ∞ := by simp [γ, OnePoint.smul_some_eq_ite]
  have e : γ • (∞ : OnePoint K) = (1 : K) := by simp [γ, OnePoint.smul_infty_eq_ite]
  refine fiber_norm_eq_of_projective_reindex γ ?_ ?_ s
  · simp only [Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    rw [Finset.pair_comm]
  · simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, e₀, e₁, e, h₀, h₁, h, and_self]
end GeneralLinear

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem binary_embedding_zero_one_infty : embed2 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    embed2 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ embed2 (K := K) 2 ∞ = ∞ :=
  ⟨congrArg _ (map_zero _), congrArg _ (map_one _), rfl⟩

omit [Infinite K] in
theorem binary_image_eq_zero_one_infty : primeFieldProjectivePoints 2 K = zeroOneInfinity K := by
  have univ : (Finset.univ : Finset (OnePoint (ZMod 2))) =
      {((0 : ZMod 2) : OnePoint _), ((1 : ZMod 2) : OnePoint _), ∞} := by
    have two : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    ext t
    cases t with
    | infty => simp
    | coe a => simpa using two a
  rw [primeFieldProjectivePoints, univ, Finset.map_insert, Finset.map_insert, Finset.map_singleton, binary_embedding_zero_one_infty.1, binary_embedding_zero_one_infty.2.1, binary_embedding_zero_one_infty.2.2]

variable [CharP K 2] [PerfectRing K 2]

theorem binary_fiber_limit_eq_triple {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    supportFiberLimit 2 (primeFieldProjectivePoints 2 K) (extendProjectiveFamily 2 y) s = supportFiberLimit 2 (zeroOneInfinity K) w s := by
  rw [binary_image_eq_zero_one_infty]
  refine supportFiberLimit_congr 2 _ _ _ s ?_
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, h₀, h₁, h]
  exact ⟨binary_embedding_zero_one_infty (K := K).1 ▸ extend_apply_projective_embedding y _, binary_embedding_zero_one_infty (K := K).2.1 ▸ extend_apply_projective_embedding y _, extend_apply_projective_embedding y ∞⟩

theorem binary_row_fiber_limit_eq_box (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    supportFiberLimit 2 (primeFieldProjectivePoints 2 K) (parallelLineFamily 0 z j) s = z j 0 ⊞₂ z j 1 := by
  have ne : ((0 : K) : OnePoint K) ≠ (1 : K) := by simp
  rw [parallelLineFamily, binary_fiber_limit_eq_triple (w := fun v => v.elim 0 fun a => if a = 0 then z j 0 else z j 1) (by simp) (by simp) rfl,
    supportFiberLimit_subset_zero 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}) (by simp [Finset.subset_iff])
      (by simp), supportFiberLimit_pair 2 _ s ne]
  simp

theorem binary_triple_norm_sq_inequality (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = supportFiberLimit 2 (zeroOneInfinity K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, norm2 (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, norm2 (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, norm2 (z j a) ^ 2 ≤
      norm2 (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have three : ∀ y : OnePoint (ZMod 2) → M.F,
      supportFiberLimit 2 (primeFieldProjectivePoints 2 K) (extendProjectiveFamily 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := fun y => by
    obtain ⟨w, h₀, h₁, h, e⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [e, binary_fiber_limit_eq_triple h₀ h₁ h]
  let c : CellDecomposition M := ⟨0, 0, 0, box_zero 0, IsIntegerStep.zero_filtration⟩
  have count := projectivePlane_line_norms_bound (p := 2) 0 c z ∞
  simp only [c, MetricCone.smul_zero2, box_zero, normOf_zero, ProjectiveFiltration.gradedJetSpace_of_zero _ _ _ c rfl, generic_fiber_projective_limit, norm_projective_limit_eq_fiber 2 _ _ ∞, binary_row_fiber_limit_eq_box,
    incidentLineFamily, three] at count
  simpa using count
end Two

end BinaryProjectiveTriple
end AuxiliaryTheory.PrimeCoordinates
