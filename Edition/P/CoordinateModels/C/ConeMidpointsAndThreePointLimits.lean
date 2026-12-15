/- Reading edition
Derives midpoint and Gram inequalities in metric cones and bounds three-point projective
limits using opposite filtrations and cancellation conditions.
-/

module
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLattices

@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WeightedProjectiveGeometry
open MetricCone PrimeCoordinates LocalModels

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

omit [CompleteCATZeroSpace X] in
theorem eq_of_norm_sq_le_gram {u w : X} (h : norm2 u ^ 2 ≤ norm2 w ^ 2) (h' : norm2 w ^ 2 ≤ pairing2 u w) : u = w :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [dist_sq_eq_norm_sq_sub_inner u w]) (sq_nonneg _)))

theorem eq_of_mid_norm_sq_ge {x y : X} {r : ℝ} (hx : norm2 x ^ 2 ≤ r) (hy : norm2 y ^ 2 ≤ r) (h : r ≤ norm2 (CompleteCATZeroSpace.mid x y) ^ 2) :
    x = y := by
  have cn := CompleteCATZeroSpace.dist_mid_sq_le x y 0
  simp only [dist_comm (0 : X)] at cn
  change norm2 _ ^ 2 ≤ (norm2 x ^ 2 + norm2 y ^ 2) / 2 - _ at cn
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem mid_norm_sq_le {x y : X} {r : ℝ} (hx : norm2 x ^ 2 ≤ r) (hy : norm2 y ^ 2 ≤ r) :
    norm2 (CompleteCATZeroSpace.mid x y) ^ 2 ≤ r := by
  have cn := CompleteCATZeroSpace.dist_mid_sq_le x y 0
  simp only [dist_comm (0 : X)] at cn
  change norm2 _ ^ 2 ≤ (norm2 x ^ 2 + norm2 y ^ 2) / 2 - _ at cn
  linarith [sq_nonneg (dist x y)]

theorem le_gram_mid {z x y : X} {r : ℝ} (hx : r ≤ pairing2 z x) (hy : r ≤ pairing2 z y) : r ≤ pairing2 z (CompleteCATZeroSpace.mid x y) := by
  rw [mid_eq_half_smul_box, inner_smul_right2]
  push_cast
  linarith [inner_box_left_of_compatible z x y]

theorem gram_lower_bound_of_dist_le {t u y : X} {δ : ℝ} (h : norm2 t ^ 2 ≤ pairing2 t u) (controlled_approx_of_same_point : dist t y ≤ δ) :
    norm2 y ^ 2 - 3 * norm2 u * δ - δ ^ 2 ≤ pairing2 u y := by
  have t0 := normOf_nonneg t
  have u0 := normOf_nonneg u
  have δ0 : 0 ≤ δ := dist_nonneg.trans controlled_approx_of_same_point
  have short : norm2 t ≤ norm2 u := by
    have := h.trans ((le_abs_self _).trans (abs_inner_le_norm_mul_norm t u))
    rcases t0.eq_or_lt with e | pos
    · exact e ▸ u0
    · exact le_of_mul_le_mul_left (by rwa [← pow_two]) pos
  have degree_blockSum_ge : norm2 y ≤ norm2 t + δ := (dist_triangle_left y 0 t).trans (by rw [add_comm]; exact add_le_add le_rfl controlled_approx_of_same_point)
  have sq := pow_le_pow_left₀ (normOf_nonneg y) degree_blockSum_ge 2
  have profile_le_add_abs := (inner_sub_le_norm_mul_dist u t y).trans (mul_le_mul_of_nonneg_left controlled_approx_of_same_point u0)
  rw [inner_comm u t] at profile_le_add_abs
  nlinarith [mul_le_mul_of_nonneg_right short δ0]

omit [CompleteCATZeroSpace X] in
theorem norm_sq_le_gram_of_approx {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * norm2 w' ^ 2 ≤ pairing2 u w') :
    norm2 w ^ 2 ≤ pairing2 u w := by
  have small : ∀ n : ℕ, (1 : ℝ) / (n + 1) ≤ 1 := fun n => (div_le_one (by positivity)).2 (by simp)
  choose w' controlled_approx_of_same_point le using fun n : ℕ => h (1 / (n + 1)) (by positivity) (small n)
  have zero : Tendsto (fun n : ℕ => C * (1 / (n + 1 : ℝ))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have lim : Tendsto w' atTop (𝓝 w) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) controlled_approx_of_same_point zero)
  have left := (zero.const_sub 1).mul ((lim.dist (tendsto_const_nhds (x := (0 : X)))).pow 2)
  rw [sub_zero, one_mul] at left
  exact le_of_tendsto_of_tendsto' left
    ((continuous_inner2.tendsto (u, w)).comp (tendsto_const_nhds.prodMk_nhds lim)) le
end Cone

section SaturatedFiltration
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
include hab hac hbc

theorem norm_threePoint_fiber_le {z : OnePoint K → M.F} (of_equiv2 : Filtration2.IsOpposite (z a) (z c)) (s : OnePoint K) :
    norm2 (supportFiberLimit p {a, b, c} z s) ≤ norm2 (z b) := by
  have zero : supportFiberLimit p {a, b, c} (Function.update z b 0) s = 0 := by
    rw [supportFiberLimit_subset_zero p _ _ (N := {a, c}) (by simp [Finset.insert_subset_iff]), supportFiberLimit_pair p _ _ hac,
      Function.update_of_ne hab, Function.update_of_ne hbc.symm, of_equiv2]
    intro v hWitness hv'
    obtain rfl : v = b := by simpa [not_or.1 (show ¬(v = a ∨ v = c) by simpa using hv')] using hWitness
    exact Function.update_self ..
  have profile_le_add_abs := dist_supportFiberLimit_le p {a, b, c} z (Function.update z b 0) s
  rw [zero, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, Function.update_of_ne hab,
    Function.update_of_ne hbc.symm, Function.update_self, dist_self, dist_self, zero_add, add_zero] at profile_le_add_abs
  exact profile_le_add_abs

theorem norm_limit_le {z z' : OnePoint K → M.F} {V V' : M.F} (hV : Filtration2.IsOpposite V V') (of_equiv2 : Filtration2.IsOpposite (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), Filtration2.CancelsOnSteps V V' (z v)) (ha : z' a = z a) (hb : z' b = z b)
    (hc : z' c = z c ⊞₂ V) : norm2 (projectiveLimit p {a, b, c} z') ≤ norm2 (V ⊞₂ z b) := by
  have sum : ∀ f : OnePoint K → ℝ, ∑ v ∈ {a, b, c}, f v = f a + (f b + f c) := fun f => by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc]
  have keep : supportFiberLimit p {a, b, c} z' a = supportFiberLimit p {a, b, c} z a ⊞₂ V := by
    have := support_fiber_add_smul p {a, b, c} z a hV hk fun v => if v = c then 1 else 0
    rw [Finset.sum_ite_eq', ite_eq_left (by simp), one_smul] at this
    rw [← this]
    refine supportFiberLimit_congr p _ _ _ _ fun v hWitness => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hWitness
    rcases hWitness with rfl | rfl | rfl <;> simp [*]
  have up := hV.inner_add_inner_nonpos (supportFiberLimit p {a, b, c} z a)
  have pos := sum_gram_le_supportFiberLimit p {a, b, c} z a V'
  have haAux7 := (hV.compatible_iff_inner_add_eq_zero _).1 (hk a (by simp))
  have hFirstCoord2 := (hV.compatible_iff_inner_add_eq_zero _).1 (hk b (by simp))
  have hcAux7 := (hV.compatible_iff_inner_add_eq_zero _).1 (hk c (by simp))
  have booleanVertices := of_equiv2.inner_add_inner_nonpos V
  have short := pow_le_pow_left₀ (normOf_nonneg _) (norm_threePoint_fiber_le p hab hac hbc of_equiv2 a) 2
  rw [sum] at pos
  rw [inner_comm V, inner_comm V] at booleanVertices
  refine (sq_le_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 ?_
  rw [norm_projective_limit_eq_fiber p _ _ a, keep, normOf_box_sq, normOf_box_sq, inner_comm V]
  linarith

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem norm_sq_le_gram_limit_of_add {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F} (e : ∀ v ∈ N, z' v = z v ⊞₂ r v)
    (pos : ∀ v ∈ N, ∀ s, 0 ≤ pairing2 (r v) (supportFiberLimit p N z s)) : norm2 (projectiveLimit p N z) ^ 2 ≤ pairing2 (projectiveLimit p N z) (projectiveLimit p N z') := by
  have H := projective_limit_condition p N z
  refine H.eq.ge.trans (le_trans ?_ ((projective_limit_condition p N z').le _ H.fin))
  refine sub_le_sub_right (Finset.sum_le_sum fun v hWitness => ?_) _
  have combined_hypotheses : 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ (r v)) (projectiveLimit p N z) :=
    ge_of_tendsto' (ProjectiveFiltration.tendsto_gram_genericFiber _ _) fun s => by rw [ProjectiveFiltration.genericFiber_constantLift, generic_fiber_projective_limit]; exact pos v hWitness s
  rw [e v hWitness]
  linarith [ProjectiveFiltration.local_pairing_add_limit_le (projectiveLimit p N z) v (z v) (r v)]
end SaturatedFiltration

section Applications
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (a b c : M.F)

theorem coe_zero_ne_coe_one : ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ≠ ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
  fun e => _root_.zero_ne_one (OnePoint.coe_injective e)
theorem projectiveTriple_zero : threePointFun a b c ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = a := ite_eq_left rfl
theorem projectiveTriple_one : threePointFun a b c ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = b := by
  rw [threePointFun, ite_eq_right coe_zero_ne_coe_one.symm, ite_eq_left rfl]
theorem projectiveTriple_infty : threePointFun a b c OnePoint.infty = c := by
  rw [threePointFun, ite_eq_right (OnePoint.infty_ne_coe _), ite_eq_right (OnePoint.infty_ne_coe _)]
variable {a b c}
theorem projectiveTriple_property {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (PrimeFieldClosure p)) : P (threePointFun a b c v) := by
  unfold threePointFun
  split_ifs <;> assumption
theorem projectiveTriple_box (a' b' c' : M.F) (v : OnePoint (PrimeFieldClosure p)) :
    threePointFun (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = threePointFun a b c v ⊞₂ threePointFun a' b' c' v := by
  unfold threePointFun
  split_ifs <;> rfl

variable {V V' : M.F} (hV : Filtration2.IsOpposite V V') (haAux7 : Filtration2.CancelsOnSteps V V' a) (hFirstCoord2 : Filtration2.CancelsOnSteps V V' b) (hcAux7 : Filtration2.CancelsOnSteps V V' c)
include hV haAux7 hFirstCoord2 hcAux7
theorem norm_limit_le_of_opposite_first (of_equiv2 : Filtration2.IsOpposite a c) : norm2 (projectiveLimit p (threePoints p) (threePointFun a b (c ⊞₂ V))) ≤ norm2 (V ⊞₂ b) := by
  classical
  have := norm_limit_le p coe_zero_ne_coe_one (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := threePointFun a b c)
    (z' := threePointFun a b (c ⊞₂ V)) hV (by rwa [projectiveTriple_zero, projectiveTriple_infty]) (fun v _ => projectiveTriple_property haAux7 hFirstCoord2 hcAux7 v)
    (by rw [projectiveTriple_zero, projectiveTriple_zero]) (by rw [projectiveTriple_one, projectiveTriple_one]) (by rw [projectiveTriple_infty, projectiveTriple_infty])
  rw [projectiveTriple_one] at this
  convert this
  ext v
  simp [threePoints]
theorem norm_limit_le_of_opposite_second (of_equiv2 : Filtration2.IsOpposite b c) : norm2 (projectiveLimit p (threePoints p) (threePointFun a b (c ⊞₂ V))) ≤ norm2 (V ⊞₂ a) := by
  classical
  have := norm_limit_le p coe_zero_ne_coe_one.symm (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _) (z := threePointFun a b c)
    (z' := threePointFun a b (c ⊞₂ V)) hV (by rwa [projectiveTriple_one, projectiveTriple_infty]) (fun v _ => projectiveTriple_property haAux7 hFirstCoord2 hcAux7 v)
    (by rw [projectiveTriple_one, projectiveTriple_one]) (by rw [projectiveTriple_zero, projectiveTriple_zero]) (by rw [projectiveTriple_infty, projectiveTriple_infty])
  rw [projectiveTriple_zero] at this
  convert this
  ext v
  simp [threePoints, or_left_comm]
end Applications

theorem supportFiberLimit_fixedByStabilizer {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ : Type} {Z : SampleDomain → Γ} {N : Finset (OnePoint (PrimeFieldClosure p))}
    {z : OnePoint (PrimeFieldClosure p) → W.M.F} (hz : ∀ v ∈ N, Invariant2 Z (z v)) (s) : Invariant2 Z (supportFiberLimit p N z s) := fun g hg =>
  (supportFiberLimit_map p _ _ _ (W.act.hom g) (W.hActDim g Unit)).symm.trans (supportFiberLimit_congr p _ _ _ _ fun v hWitness => hz v hWitness g hg)

end AuxiliaryTheory.CoordinateModels.WeightedProjectiveGeometry
