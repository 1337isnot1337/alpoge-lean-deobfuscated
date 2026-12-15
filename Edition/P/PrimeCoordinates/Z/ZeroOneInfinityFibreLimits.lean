/- Reading edition
Specializes support fibre limits to the three points zero, one and infinity over
characteristic two, proving permutation invariance of norms and an inequality comparing
squared norms of combined box sums.
-/

module
public import P.PrimeCoordinates.P.PlaneHeightFirstMomentBounds
import P.PrimeCoordinates.P.ProjectiveLineFirstMomentsPart2

@[expose] public section

open scoped NNReal BigOperators OnePoint
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace GradedEstimates2
open MetricCone LocalModels Classical
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}

abbrev zeroOneInfinity (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), ∞}

section GeneralLinear
variable {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem fiber_norm_eq_of_projective_reindex (γ : GL (Fin 2) K) {N : Finset (OnePoint K)} (hN : N.image (γ • ·) = N)
    {z w : OnePoint K → M.F} (h : ∀ v ∈ N, w (γ • v) = z v) (s : OnePoint K) :
    norm2 (supportFiberLimit p N w s) = norm2 (supportFiberLimit p N z s) := by
  have hWitness : ∀ v ∈ N, w v = z (γ⁻¹ • v) := by
    intro v hWitness
    rw [← hN] at hWitness
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hWitness
    rw [inv_smul_smul, h u hu]
  have e := supportFiberLimit_GL_invariant p N z s γ
  rw [hN] at e
  rw [norm_supportFiberLimit_indep p N w s (γ • s), supportFiberLimit_congr p N w _ _ hWitness, e]

variable {z w : OnePoint K → M.F}

theorem fiber_norm_swap_zero_one (h₀ : w (1 : K) = z (0 : K)) (h₁ : w (0 : K) = z (1 : K)) (h : w ∞ = z ∞) (s : OnePoint K) :
    norm2 (supportFiberLimit p (zeroOneInfinity K) w s) = norm2 (supportFiberLimit p (zeroOneInfinity K) z s) := by
  obtain ⟨γ, h0, h1, hi⟩ : ∃ γ : GL (Fin 2) K, γ • ((0 : K) : OnePoint K) = ((1 : K) : OnePoint K) ∧
      γ • ((1 : K) : OnePoint K) = ((0 : K) : OnePoint K) ∧ γ • (∞ : OnePoint K) = ∞ :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two]),
      by simp [OnePoint.smul_some_eq_ite], by simp [OnePoint.smul_some_eq_ite],
      by simp [OnePoint.smul_infty_eq_ite]⟩
  refine fiber_norm_eq_of_projective_reindex γ ?_ ?_ s
  · simp only [zeroOneInfinity, Finset.image_insert, Finset.image_singleton, h0, h1, hi]
    exact Finset.insert_comm _ _ _
  · intro v hWitness
    simp only [zeroOneInfinity, Finset.mem_insert, Finset.mem_singleton] at hWitness
    rcases hWitness with rfl | rfl | rfl <;> simp only [h0, h1, hi, h₀, h₁, h]

theorem fiber_norm_swap_one_infty (h₀ : w (0 : K) = z (0 : K)) (h₁ : w ∞ = z (1 : K)) (h : w (1 : K) = z ∞) (s : OnePoint K) :
    norm2 (supportFiberLimit p (zeroOneInfinity K) w s) = norm2 (supportFiberLimit p (zeroOneInfinity K) z s) := by
  obtain ⟨γ, h0, h1, hi⟩ : ∃ γ : GL (Fin 2) K, γ • ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) ∧
      γ • ((1 : K) : OnePoint K) = ∞ ∧ γ • (∞ : OnePoint K) = ((1 : K) : OnePoint K) :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, -1] (by simp [Matrix.det_fin_two]),
      by simp [OnePoint.smul_some_eq_ite], by simp [OnePoint.smul_some_eq_ite],
      by simp [OnePoint.smul_infty_eq_ite]⟩
  refine fiber_norm_eq_of_projective_reindex γ ?_ ?_ s
  · ext v
    simp only [zeroOneInfinity, Finset.image_insert, Finset.image_singleton, h0, h1, hi, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  · intro v hWitness
    simp only [zeroOneInfinity, Finset.mem_insert, Finset.mem_singleton] at hWitness
    rcases hWitness with rfl | rfl | rfl <;> simp only [h0, h1, hi, h₀, h₁, h]
end GeneralLinear

section Two
variable [Algebra (ZMod 2) K]

omit [Infinite K] in
theorem binary_embedding_zero_one_infty : embed2 2 ((0 : ZMod 2) : OnePoint (ZMod 2)) = ((0 : K) : OnePoint K) ∧
    embed2 2 ((1 : ZMod 2) : OnePoint (ZMod 2)) = ((1 : K) : OnePoint K) ∧ embed2 (K := K) 2 ∞ = ∞ := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [embed2]

omit [Infinite K] in
theorem binary_image_eq_zero_one_infty : primeFieldProjectivePoints 2 K = zeroOneInfinity K := by
  obtain ⟨e0, e1, fixedTerm⟩ := binary_embedding_zero_one_infty (K := K)
  ext v
  simp only [primeFieldProjectivePoints, zeroOneInfinity, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, rfl⟩
    induction t using OnePoint.rec with
    | infty => exact Or.inr (Or.inr fixedTerm)
    | coe a =>
      obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
      exacts [Or.inl e0, Or.inr (Or.inl e1)]
  · rintro (rfl | rfl | rfl)
    exacts [⟨_, e0⟩, ⟨_, e1⟩, ⟨_, fixedTerm⟩]

variable [CharP K 2] [PerfectRing K 2]

theorem binary_fiber_limit_eq_triple {y : OnePoint (ZMod 2) → M.F} {w : OnePoint K → M.F} (h₀ : w (0 : K) = y (0 : ZMod 2))
    (h₁ : w (1 : K) = y (1 : ZMod 2)) (h : w ∞ = y ∞) (s : OnePoint K) :
    supportFiberLimit 2 (primeFieldProjectivePoints 2 K) (extendProjectiveFamily 2 y) s = supportFiberLimit 2 (zeroOneInfinity K) w s := by
  obtain ⟨e0, e1, fixedTerm⟩ := binary_embedding_zero_one_infty (K := K)
  rw [binary_image_eq_zero_one_infty]
  refine supportFiberLimit_congr 2 _ _ _ s fun v hWitness => ?_
  simp only [zeroOneInfinity, Finset.mem_insert, Finset.mem_singleton] at hWitness
  rcases hWitness with rfl | rfl | rfl
  exacts [by rw [h₀, ← e0, extend_apply_projective_embedding], by rw [h₁, ← e1, extend_apply_projective_embedding], by rw [h, ← fixedTerm, extend_apply_projective_embedding]]

theorem binary_row_fiber_limit_eq_box (z : OnePoint (ZMod 2) → ZMod 2 → M.F) (j : OnePoint (ZMod 2)) (s : OnePoint K) :
    supportFiberLimit 2 (primeFieldProjectivePoints 2 K) (parallelLineFamily 0 z j) s = z j 0 ⊞₂ z j 1 := by
  obtain ⟨e0, e1, fixedTerm⟩ := binary_embedding_zero_one_infty (K := K)
  have hEvalElim (t : OnePoint (ZMod 2)) : parallelLineFamily (K := K) 0 z j (embed2 2 t) = t.elim 0 (z j) := extend_apply_projective_embedding _ t
  have hZeroNeOne : ((0 : K) : OnePoint K) ≠ ((1 : K) : OnePoint K) := by simp
  rw [binary_image_eq_zero_one_infty, supportFiberLimit_subset_zero 2 _ s (N := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K)}), supportFiberLimit_pair 2 _ s hZeroNeOne,
    ← e0, ← e1, hEvalElim, hEvalElim]
  · rfl
  · intro v
    simp only [zeroOneInfinity, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · intro v hWitness hv'
    simp only [zeroOneInfinity, Finset.mem_insert, Finset.mem_singleton] at hWitness hv'
    obtain rfl : v = ∞ := by tauto
    rw [← fixedTerm, hEvalElim]
    rfl

theorem binary_triple_norm_sq_inequality (T : M.F → M.F → M.F → M.F)
    (hT : ∀ x y u, ∃ w : OnePoint K → M.F, w (0 : K) = x ∧ w (1 : K) = y ∧ w ∞ = u ∧ T x y u = supportFiberLimit 2 (zeroOneInfinity K) w ∞)
    (z : OnePoint (ZMod 2) → ZMod 2 → M.F) :
    ∑ j, norm2 (z j 0 ⊞₂ z j 1) ^ 2 + ∑ a, ∑ b, norm2 (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) ^ 2 -
        2 * ∑ j, ∑ a, norm2 (z j a) ^ 2 ≤
      norm2 (T (z (0 : ZMod 2) 0 ⊞₂ z (0 : ZMod 2) 1) (z (1 : ZMod 2) 0 ⊞₂ z (1 : ZMod 2) 1) (z ∞ 0 ⊞₂ z ∞ 1)) ^ 2 := by
  have key (y : OnePoint (ZMod 2) → M.F) :
      supportFiberLimit 2 (primeFieldProjectivePoints 2 K) (extendProjectiveFamily 2 y) ∞ = T (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞) := by
    obtain ⟨w, h0, h1, hi, hw⟩ := hT (y (0 : ZMod 2)) (y (1 : ZMod 2)) (y ∞)
    rw [hw, binary_fiber_limit_eq_triple h0 h1 hi]
  obtain ⟨c, hc, hc'⟩ : ∃ c : CellDecomposition M, c.z = 0 ∧ c.z' = 0 := ⟨⟨0, 0, 0, box_zero 0, IsIntegerStep.topPath⟩, rfl, rfl⟩
  have hp := importedPlaneHeightTheorem 0 c z ∞
  simp only [hc, hc', MetricCone.smul_zero2] at hp
  have star (j : OnePoint (ZMod 2)) : (projectiveLimit 2 (primeFieldProjectivePoints 2 K) (parallelLineFamily 0 z j)).gradedJetSpace 0 ∞ c = z j 0 ⊞₂ z j 1 := by
    rw [ProjectiveFiltration.gradedJetSpace_of_zero (hz := hc), generic_fiber_projective_limit, binary_row_fiber_limit_eq_box]
  simp only [star, norm_projective_limit_eq_fiber _ _ _ ∞, binary_row_fiber_limit_eq_box, box_zero, normOf_zero] at hp
  rw [key] at hp
  have off (a b : ZMod 2) : norm2 (supportFiberLimit 2 (primeFieldProjectivePoints 2 K) (incidentLineFamily z a b) ∞) =
      norm2 (T (z (0 : ZMod 2) a) (z (1 : ZMod 2) (a + b)) (z ∞ b)) := by
    rw [incidentLineFamily, key]
    simp
  simp only [off] at hp
  simpa using hp
end Two

end GradedEstimates2
end AuxiliaryTheory.PrimeCoordinates
