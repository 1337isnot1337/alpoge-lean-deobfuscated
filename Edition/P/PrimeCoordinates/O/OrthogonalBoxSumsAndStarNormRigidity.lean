/- Reading edition
Combines orthogonal box-sum norm and Gram inequalities with a projective-line Frobenius
filtration estimate to prove that orthogonal equal-norm families achieving the (p² + 1)
star-norm threshold satisfy pairwise box-sum equality.
-/

module

public import P.PrimeCoordinates.P.ProjectiveStarNormAndExtremality

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ResidualDecomposition
open MetricCone CompleteCATZeroSpace LocalModels

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {x y z : X} {n : ℝ}
theorem le_gram_self_box_of_orthogonal (hx : norm2 x ^ 2 = n) (hxy : pairing2 x y = 0) : n ≤ pairing2 x (x ⊞₂ y) := by
  have := inner_box_left_of_compatible x x y
  rwa [inner_self, hx, hxy, add_zero] at this
theorem normFromZero_sq_box_eq_two_mul (hx : norm2 x ^ 2 = n) (hy : norm2 y ^ 2 = n) (hxy : pairing2 x y = 0) :
    norm2 (x ⊞₂ y) ^ 2 = 2 * n := by rw [normOf_box_sq, hx, hy, hxy]; ring
theorem normFromZero_box_eq_of_orthogonal (hx : norm2 x ^ 2 = n) (hy : norm2 y ^ 2 = n) (hz : norm2 z ^ 2 = n) (hxy : pairing2 x y = 0)
    (hxz : pairing2 x z = 0) : norm2 (x ⊞₂ y) = norm2 (x ⊞₂ z) :=
  (sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 (by rw [normFromZero_sq_box_eq_two_mul hx hy hxy, normFromZero_sq_box_eq_two_mul hx hz hxz])
theorem gram_box_le_of_orthogonal (hx : norm2 x ^ 2 = n) (hy : norm2 y ^ 2 = n) (hz : norm2 z ^ 2 = n) (hxy : pairing2 x y = 0)
    (hxz : pairing2 x z = 0) : pairing2 (x ⊞₂ y) z ≤ n := by
  have h₁ := inner_box_left_of_compatible (x ⊞₂ y) x z
  have h₂ := (le_abs_self _).trans (abs_inner_le_norm_mul_norm (x ⊞₂ y) (x ⊞₂ z))
  rw [← normFromZero_box_eq_of_orthogonal hx hy hz hxy hxz, ← pow_two, normFromZero_sq_box_eq_two_mul hx hy hxy] at h₂
  have h₃ := le_gram_self_box_of_orthogonal hx hxy
  rw [inner_comm] at h₃
  linarith
theorem box_eq_of_le_gram_box (hx : norm2 x ^ 2 = n) (hy : norm2 y ^ 2 = n) (hz : norm2 z ^ 2 = n) (hxy : pairing2 x y = 0)
    (hxz : pairing2 x z = 0) (h : n ≤ pairing2 (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z := by
  refine eq_add_of_norm_le (normFromZero_box_eq_of_orthogonal hx hy hz hxy hxz).le ?_
  have h₃ := le_gram_self_box_of_orthogonal hx hxy
  rw [inner_comm] at h₃
  rw [normFromZero_sq_box_eq_two_mul hx hz hxz]
  linarith
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K}
theorem card_prime_projective_line : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])

theorem exists_analytic_tangent_curve (z : OnePoint (ZMod p) → M.F) : ∃ h : FrobeniusProjectiveFiltration p M, h.HasFiniteDegree2 ∧ norm2 h = projectiveStarNorm z ∧
    projectiveStarNorm z ^ 2 = ∑ s, ProjectiveFiltration.localPairing (embed2 p s) (z s) h - h.degree4 := by
  classical
  have H := projective_limit_condition p (Finset.univ.map (embed2 (K := K) p)) fun v => z (Function.invFun (embed2 p) v)
  refine ⟨_, H.fin, norm_projective_limit_eq_fiber p _ _ OnePoint.infty, ?_⟩
  rw [projectiveStarNorm, projectiveStar, ← norm_projective_limit_eq_fiber, ← H.eq, ProjectiveFiltration.filtrationScore, Finset.sum_map]
  simp only [Function.leftInverse_invFun (embed2 (K := K) p).injective _]

theorem sum_starNorm_sub_mul_norm_box_nonpos [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F) {a b : OnePoint (ZMod p)}
    (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) : ∑ s ∈ (Finset.univ.erase a).erase b,
      (projectiveStarNorm z ^ 2 - projectiveStarNorm z * norm2 ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, hZSpec⟩ := exists_analytic_tangent_curve z
  set T := (Finset.univ.erase a).erase b with hT
  have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
  have hcard : (T.card : ℝ) = c := by
    have : T.card + 1 + 1 = p + 1 := by
      rw [hT, Finset.card_erase_add_one hb, Finset.card_erase_add_one (Finset.mem_univ a), Finset.card_univ,
        card_prime_projective_line]
    have : (T.card : ℝ) + 1 + 1 = p + 1 := by exact_mod_cast this
    linarith
  have two := local_pairing_pair_sub_degree_le_gram p ((embed2 (K := K) p).injective.ne hab) (z a) (z b) hfin
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hb, ← hT] at hZSpec
  have node : ∀ s, pairing2 h (ProjectiveFiltration.constantLift _ (z a ⊞₂ z b)) + c * ProjectiveFiltration.localPairing (embed2 p s) (z s) h ≤
      projectiveStarNorm z * norm2 ((z a ⊞₂ z b) ⊞₂ c • z s) := fun s => by
    have h₁ := ProjectiveFiltration.gram_le_gram_genericFiber h (ProjectiveFiltration.constantLift _ (z a ⊞₂ z b)) (embed2 p s)
    have h₂ := mul_le_mul_of_nonneg_left (ProjectiveFiltration.local_pairing_le_fiber_gram h (embed2 p s) (z s)) c.coe_nonneg
    have h₃ := inner_box_left_of_compatible (h.eval2 (embed2 p s)) (z a ⊞₂ z b) (c • z s)
    have h₄ := (le_abs_self _).trans (abs_inner_le_norm_mul_norm (h.eval2 (embed2 p s)) ((z a ⊞₂ z b) ⊞₂ c • z s))
    rw [ProjectiveFiltration.genericFiber_constantLift] at h₁
    rw [inner_smul_right2, inner_comm _ (z s)] at h₃
    rw [ProjectiveFiltration.normFromZero_genericFiber, hn] at h₄
    linarith
  have sum := Finset.sum_le_sum fun s (_ : s ∈ T) => node s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hcard] at sum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  have := mul_le_mul_of_nonneg_left two c.coe_nonneg
  rw [hZSpec]
  linarith

theorem box_eq_of_starNorm_sq_ge (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, norm2 (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → pairing2 (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ projectiveStarNorm z ^ 2) {a b s : OnePoint (ZMod p)}
    (hab : a ≠ b) (has_transfer : a ≠ s) (hbs : b ≠ s) : z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = p - 1 := ⟨⟨p - 1, by linarith⟩, rfl⟩
  have hS0 : 0 ≤ projectiveStarNorm z := normOf_nonneg _
  have sq : ∀ t, norm2 ((z a ⊞₂ z b) ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * pairing2 (z a ⊞₂ z b) (z t) :=
    fun t => by
      rw [normOf_box_sq, normFromZero_sq_box_eq_two_mul (hn a) (hn b) (h0 a b hab), normOf_smul, mul_pow, hn, inner_smul_right2, hc]
      ring
  have le : ∀ t ∈ (Finset.univ.erase a).erase b, 0 ≤ projectiveStarNorm z ^ 2 - projectiveStarNorm z * norm2 ((z a ⊞₂ z b) ⊞₂ c • z t) := by
    intro t ht
    have hat : a ≠ t := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)).symm
    have h₁ := gram_box_le_of_orthogonal (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t hat)
    have h₂ : norm2 ((z a ⊞₂ z b) ⊞₂ c • z t) ≤ projectiveStarNorm z := by
      refine (sq_le_sq₀ (normOf_nonneg _) hS0).1 ?_
      rw [sq t]
      nlinarith
    nlinarith
  have hs : s ∈ (Finset.univ.erase a).erase b := by simp [has_transfer.symm, hbs.symm]
  have h₁ := (Finset.single_le_sum le hs).trans (sum_starNorm_sub_mul_norm_box_nonpos z hab hc)
  have h₂ : projectiveStarNorm z ^ 2 ≤ norm2 ((z a ⊞₂ z b) ⊞₂ c • z s) ^ 2 := by
    nlinarith [sq_nonneg (projectiveStarNorm z - norm2 ((z a ⊞₂ z b) ⊞₂ c • z s))]
  refine box_eq_of_le_gram_box (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s has_transfer) ?_
  rw [sq s] at h₂
  nlinarith

end AuxiliaryTheory.PrimeCoordinates.ResidualDecomposition
