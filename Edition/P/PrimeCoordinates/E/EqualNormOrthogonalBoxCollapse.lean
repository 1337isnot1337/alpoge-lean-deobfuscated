/- Reading edition
Proves norm and Gram identities for box sums of equal-norm orthogonal elements, counts p+1
points on the projective line, and deduces that large projective norms force box sums to
coincide.
-/

module
public import P.PrimeCoordinates.P.ProjectiveStarNormAndExtremalityPart2
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedCopies
open MetricCone CompleteCATZeroSpace LocalModels

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {x y z : X} {n : ℝ}
theorem le_gram_self_box_of_orthogonal (hx : norm2 x ^ 2 = n) (hxy : pairing2 x y = 0) : n ≤ pairing2 x (x ⊞₂ y) := by
  have h := inner_box_left_of_compatible x x y; rw [inner_self, hx, hxy] at h; linarith
theorem normFromZero_sq_box_eq_two_mul (hx : norm2 x ^ 2 = n) (hy : norm2 y ^ 2 = n) (hxy : pairing2 x y = 0) :
    norm2 (x ⊞₂ y) ^ 2 = 2 * n := by rw [normOf_box_sq, hx, hy, hxy]; ring
theorem normFromZero_box_eq_of_orthogonal (hx : norm2 x ^ 2 = n) (hy : norm2 y ^ 2 = n) (hz : norm2 z ^ 2 = n) (hxy : pairing2 x y = 0)
    (hxz : pairing2 x z = 0) : norm2 (x ⊞₂ y) = norm2 (x ⊞₂ z) :=
  (pow_left_inj₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 <|
    (normFromZero_sq_box_eq_two_mul hx hy hxy).trans (normFromZero_sq_box_eq_two_mul hx hz hxz).symm
theorem gram_box_le_of_orthogonal (hx : norm2 x ^ 2 = n) (hy : norm2 y ^ 2 = n) (hz : norm2 z ^ 2 = n)
    (hxy : pairing2 x y = 0) (hxz : pairing2 x z = 0) : pairing2 (x ⊞₂ y) z ≤ n := by
  have h := inner_sub_le_norm_mul_dist z (x ⊞₂ y) x
  rw [dist_comm, dist_self_box, inner_comm z x, hxz, sub_zero] at h
  rw [inner_comm]
  nlinarith [sq_nonneg (norm2 z - norm2 y)]
theorem box_eq_of_le_gram_box (hx : norm2 x ^ 2 = n) (hy : norm2 y ^ 2 = n) (hz : norm2 z ^ 2 = n)
    (hxy : pairing2 x y = 0) (hxz : pairing2 x z = 0) (h : n ≤ pairing2 (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z :=
  eq_add_of_norm_le (normFromZero_box_eq_of_orthogonal hx hy hz hxy hxz).le <| by
    linarith [normFromZero_sq_box_eq_two_mul hx hz hxz, inner_comm x (x ⊞₂ y), le_gram_self_box_of_orthogonal hx hxy]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteRankModel.{0} K}
theorem card_prime_projective_line : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
theorem exists_analytic_tangent_curve (z : OnePoint (ZMod p) → M.F) : ∃ h : FrobeniusProjectiveFiltration p M, h.HasFiniteDegree2 ∧ norm2 h = projectiveStarNorm z ∧
    projectiveStarNorm z ^ 2 = ∑ s, ProjectiveFiltration.localPairing (embed2 p s) (z s) h - h.degree4 := by
  have H := projective_limit_condition p (Finset.univ.map (embed2 (K := K) p)) fun v => z (Function.invFun (embed2 p) v)
  refine ⟨_, H.fin, (projectiveStarNorm_eq_norm z).symm, ?_⟩
  rw [projectiveStarNorm_eq_norm, ← H.eq, ProjectiveFiltration.filtrationScore, Finset.sum_map]
  simp only [invFun_projective_embedding]
theorem sum_starNorm_sub_mul_norm_box_nonpos [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F)
    {a b : OnePoint (ZMod p)} (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) :
    ∑ s ∈ (Finset.univ.erase a).erase b, (projectiveStarNorm z ^ 2 - projectiveStarNorm z * norm2 ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, hS⟩ := exists_analytic_tangent_curve (K := K) z
  set V := z a ⊞₂ z b
  have hSumLe : ∀ s, pairing2 (ProjectiveFiltration.constantLift _ V) h + c * ProjectiveFiltration.localPairing (embed2 p s) (z s) h ≤
      projectiveStarNorm z * norm2 (V ⊞₂ c • z s) := fun s => by
    have h2 := ProjectiveFiltration.local_pairing_add_limit_le h (embed2 p s) 0 V
    rw [ProjectiveFiltration.local_pairing_zero_left, zero_add, zero_box] at h2
    have h4 := inner_box_left_of_compatible (h.eval2 (embed2 p s)) V (c • z s)
    rw [inner_comm _ V, inner_comm _ (c • z s), inner_smul_left2] at h4
    have h5 := abs_inner_le_norm_mul_norm (V ⊞₂ c • z s) (h.eval2 (embed2 p s))
    rw [ProjectiveFiltration.normFromZero_genericFiber, hn, inner_comm (V ⊞₂ c • z s)] at h5
    have h3 : ProjectiveFiltration.localPairing (embed2 p s) V h ≤ pairing2 V (h.eval2 (embed2 p s)) := ProjectiveFiltration.local_pairing_le_fiber_gram h (embed2 p s) V
    linarith [le_abs_self (pairing2 (h.eval2 (embed2 p s)) (V ⊞₂ c • z s)),
      mul_le_mul_of_nonneg_left (ProjectiveFiltration.local_pairing_le_fiber_gram h (embed2 p s) (z s)) c.coe_nonneg]
  have htwo := local_pairing_pair_sub_degree_le_gram p ((embed2 (K := K) p).injective.ne hab) (z a) (z b) hfin
  have hBMem : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hBMem] at hS
  have hcard : (((Finset.univ.erase a).erase b).card : ℝ) = c := by
    rw [Finset.card_erase_of_mem hBMem, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, card_prime_projective_line, hc, Nat.add_sub_cancel, Nat.cast_pred (Fact.out : p.Prime).pos]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ.erase a).erase b) => hSumLe s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
  rw [inner_comm] at htwo
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : projectiveStarNorm z ^ 2 ≤ pairing2 (ProjectiveFiltration.constantLift _ V) h +
    ∑ s ∈ (Finset.univ.erase a).erase b, ProjectiveFiltration.localPairing (embed2 p s) (z s) h) c.coe_nonneg]
theorem box_eq_of_starNorm_sq_ge (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, norm2 (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → pairing2 (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ projectiveStarNorm z ^ 2)
    {a b s : OnePoint (ZMod p)} (hab : a ≠ b) (has_transfer : a ≠ s) (hbs : b ≠ s) :
    z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hc : (((p : ℝ) - 1).toNNReal : ℝ) = p - 1 := Real.coe_toNNReal _ (by linarith)
  set c : ℝ≥0 := ((p : ℝ) - 1).toNNReal
  have hsum := sum_starNorm_sub_mul_norm_box_nonpos (K := K) z hab hc
  have hS0 : 0 ≤ projectiveStarNorm z := normOf_nonneg _
  have hV := normFromZero_sq_box_eq_two_mul (hn a) (hn b) (h0 a b hab)
  set V := z a ⊞₂ z b
  have hsq : ∀ t, norm2 (V ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * pairing2 V (z t) :=
    fun t => by
    rw [normOf_box_sq, hV, normOf_smul, mul_pow, hn t, inner_smul_right2, hc]
    ring
  have hle : ∀ t, t ≠ a → norm2 (V ⊞₂ c • z t) ≤ projectiveStarNorm z := fun t hTNeA => by
    by_contra hlt
    nlinarith [not_le.mp hlt, hsq t, normOf_nonneg (V ⊞₂ c • z t), mul_le_mul_of_nonneg_left
      (gram_box_le_of_orthogonal (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t hTNeA.symm))
      (by linarith : (0 : ℝ) ≤ 2 * (p - 1))]
  have hTermNonneg : ∀ t ∈ (Finset.univ.erase a).erase b,
      0 ≤ projectiveStarNorm z ^ 2 - projectiveStarNorm z * norm2 (V ⊞₂ c • z t) := fun t ht => by
    nlinarith [mul_le_mul_of_nonneg_left
      (hle t (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht))) hS0]
  have hTermZero := (Finset.sum_eq_zero_iff_of_nonneg hTermNonneg).1
    (le_antisymm hsum (Finset.sum_nonneg hTermNonneg)) s (by simp [has_transfer.symm, hbs.symm])
  rcases hS0.eq_or_lt with hS0Eq | hDenomFactorPos
  · have hz : ∀ t, z t = 0 := fun t => normOf_eq_zero.1 <| by
      rw [← hS0Eq] at hS
      nlinarith [hn t, normOf_nonneg (z t), sq_nonneg (p : ℝ)]
    simp only [V, hz]
  · have heq := mul_left_cancel₀ hDenomFactorPos.ne'
      (show projectiveStarNorm z * norm2 (V ⊞₂ c • z s) = projectiveStarNorm z * projectiveStarNorm z by linarith [sq (projectiveStarNorm z)])
    have hb := hsq s
    rw [heq] at hb
    refine box_eq_of_le_gram_box (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s has_transfer) (not_lt.1 fun hlt => ?_)
    nlinarith [mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < 2 * (p - 1))]

end AuxiliaryTheory.PrimeCoordinates.WeightedCopies
