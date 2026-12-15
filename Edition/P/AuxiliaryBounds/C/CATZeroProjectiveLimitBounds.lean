/- Reading edition
Proves CAT(0) midpoint and norm comparison lemmas and bounds norms of projective limits of
three-point families, together with evaluation rules for three-point functions.
-/

module
public import P.AuxiliaryBounds.G.GaussianTorusOrbitModels

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds
@[expose] public section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.TensorConstruction
open _root_.AuxiliaryTheory
open MetricCone PrimeCoordinates LocalModels

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

omit [CompleteCATZeroSpace X] in
theorem eq_of_norm_sq_le_and_le_gram {u w : X} (h : norm2 u ^ 2 ≤ norm2 w ^ 2) (h' : norm2 w ^ 2 ≤ pairing2 u w) :
    u = w := by
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := u) (y := w), dist_sq_eq_norm_sq_sub_inner u w])

theorem eq_of_le_norm_mid_sq {x y : X} {r : ℝ} (hx : norm2 x ^ 2 ≤ r) (hy : norm2 y ^ 2 ≤ r)
    (h : r ≤ norm2 (CompleteCATZeroSpace.mid x y) ^ 2) : x = y := by
  have cn := CompleteCATZeroSpace.dist_mid_sq_le x y 0
  simp only [dist_comm (0 : X), norm2] at *
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := x) (y := y)])

theorem norm_mid_sq_le {x y : X} {r : ℝ} (hx : norm2 x ^ 2 ≤ r) (hy : norm2 y ^ 2 ≤ r) :
    norm2 (CompleteCATZeroSpace.mid x y) ^ 2 ≤ r := by
  have cn := CompleteCATZeroSpace.dist_mid_sq_le x y 0
  simp only [dist_comm (0 : X)] at cn
  simp only [norm2] at hx hy ⊢
  nlinarith [sq_nonneg (dist x y)]

theorem le_gram_mid {z x y : X} {r : ℝ} (hx : r ≤ pairing2 z x) (hy : r ≤ pairing2 z y) :
    r ≤ pairing2 z (CompleteCATZeroSpace.mid x y) := by
  have := geodesic_concave_inner z x y (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [CompleteCATZeroSpace.mid]
  linarith

theorem norm_sq_sub_error_le_gram_of_dist_le {t u y : X} {δ : ℝ} (h : norm2 t ^ 2 ≤ pairing2 t u) (controlled_approx_of_same_point : dist t y ≤ δ) :
    norm2 y ^ 2 - 3 * norm2 u * δ - δ ^ 2 ≤ pairing2 u y := by
  have hδ : 0 ≤ δ := dist_nonneg.trans controlled_approx_of_same_point
  have hNormLe : norm2 t ≤ norm2 u := by
    nlinarith [abs_le.1 (abs_inner_le_norm_mul_norm t u), normOf_nonneg t, normOf_nonneg u]
  have hy : norm2 y ≤ norm2 t + δ := by unfold norm2; linarith [dist_triangle y t 0, dist_comm y t]
  rw [inner_comm] at h
  nlinarith [inner_sub_le_norm_mul_dist u t y, mul_le_mul_of_nonneg_left controlled_approx_of_same_point (normOf_nonneg u), normOf_nonneg y]

omit [CompleteCATZeroSpace X] in
theorem norm_sq_le_gram_of_approx {u w : X} (C : ℝ)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∃ w', dist w' w ≤ C * t ∧ (1 - C * t) * norm2 w' ^ 2 ≤ pairing2 u w') :
    norm2 w ^ 2 ≤ pairing2 u w := by
  choose! w' controlled_approx_of_same_point bound using h
  have small : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t ≤ 1 := eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds one_pos))
  have lin : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).const_mul C
  have conv : Tendsto w' (𝓝[>] 0) (𝓝 w) := tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero' (.of_forall fun _ => dist_nonneg) (small.mono fun t ht => controlled_approx_of_same_point t ht.1 ht.2) lin
  have ci : Continuous fun x : X => pairing2 u x :=
    continuous_inner2.comp (continuous_const.prodMk continuous_id)
  have cn : Continuous fun x : X => norm2 x := continuous_id.dist continuous_const
  refine le_of_tendsto_of_tendsto ?_ ((ci.tendsto w).comp conv)
    (small.mono fun t ht => bound t ht.1 ht.2)
  simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub lin).mul
    ((cn.tendsto w).comp conv |>.pow 2)

end Cone

section SaturatedFiltration
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] [DecidableEq (OnePoint K)] {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
  (hbc : b ≠ c)
include hab hac hbc

theorem norm_support_fiber_limit_le_of_opposite {z : OnePoint K → M.F} (of_equiv2 : Filtration2.IsOpposite (z a) (z c)) (s : OnePoint K) :
    norm2 (supportFiberLimit p {a, b, c} z s) ≤ norm2 (z b) := by
  set z₀ := Function.update z b 0
  have zero : supportFiberLimit p {a, b, c} z₀ s = 0 := by
    rw [supportFiberLimit_subset_zero p z₀ s (N := {a, c}) (by intro v; simp; tauto) fun v hWitness hn => by
      obtain rfl : v = b := by simp at hWitness hn; tauto
      simp [z₀], supportFiberLimit_pair p z₀ s hac, show z₀ a = z a from Function.update_of_ne hab _ _,
      show z₀ c = z c from Function.update_of_ne hbc.symm _ _]
    exact of_equiv2
  simpa [hab, hac, hbc, z₀, norm2, hbc.symm, zero] using dist_supportFiberLimit_le p {a, b, c} z z₀ s

theorem norm_from_zero_projective_limit_le {z z' : OnePoint K → M.F} {V V' : M.F} (hV : Filtration2.IsOpposite V V')
    (of_equiv2 : Filtration2.IsOpposite (z a) (z c))
    (hk : ∀ v ∈ ({a, b, c} : Finset (OnePoint K)), Filtration2.CancelsOnSteps V V' (z v)) (ha : z' a = z a)
    (hb : z' b = z b) (hc : z' c = z c ⊞₂ V) : norm2 (projectiveLimit p {a, b, c} z') ≤ norm2 (V ⊞₂ z b) := by
  set N : Finset (OnePoint K) := {a, b, c}
  set h := supportFiberLimit p N z a
  have shift : supportFiberLimit p N z' a = h ⊞₂ V := by
    have e := support_fiber_add_smul p N z a hV hk (Pi.single c 1)
    simp [N] at e
    rw [← e]
    refine supportFiberLimit_congr p N z' _ a fun v hWitness => ?_
    simp only [N, Finset.mem_insert, Finset.mem_singleton] at hWitness
    rcases hWitness with rfl | rfl | rfl <;> simp [*]
  have sum := sum_gram_le_supportFiberLimit p N z a V'
  have hPairing := inner_box_left_of_compatible V (z a) (z c)
  rw [show z a ⊞₂ z c = 0 from of_equiv2, show pairing2 V (0 : M.F) = 0 by simp [pairing2, norm2]] at hPairing
  simp [N, hab, hac, hbc] at sum
  have prod : pairing2 h V ≤ pairing2 (z b) V := by
    linarith [(hV.compatible_iff_inner_add_eq_zero _).1 (hk a (by simp [N])), (hV.compatible_iff_inner_add_eq_zero _).1 (hk b (by simp [N])),
      (hV.compatible_iff_inner_add_eq_zero _).1 (hk c (by simp [N])), inner_comm V (z a),
      inner_comm V (z c), inner_add_nonpos_of_box_eq_zero hV h]
  rw [norm_projective_limit_eq_fiber p N z' a, shift]
  refine (pow_le_pow_iff_left₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 ?_
  rw [normOf_box_sq, normOf_box_sq, inner_comm V (z b)]
  nlinarith [normOf_nonneg h, norm_support_fiber_limit_le_of_opposite p hab hac hbc of_equiv2 a]

omit hab hac hbc [DecidableEq (OnePoint K)] in
theorem norm_projective_limit_sq_le_gram_of_box {N : Finset (OnePoint K)} {z r z' : OnePoint K → M.F}
    (e : ∀ v ∈ N, z' v = z v ⊞₂ r v) (pos : ∀ v ∈ N, ∀ s, 0 ≤ pairing2 (r v) (supportFiberLimit p N z s)) :
    norm2 (projectiveLimit p N z) ^ 2 ≤ pairing2 (projectiveLimit p N z) (projectiveLimit p N z') := by
  have H := projective_limit_condition p N z
  have : Infinite (OnePoint K) := Infinite.of_injective _ OnePoint.coe_injective
  have hPairNonneg : ∀ v ∈ N, 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ (r v)) (projectiveLimit p N z) := fun v hWitness =>
    ge_of_tendsto' (ProjectiveFiltration.tendsto_gram_genericFiber _ _) fun s => by
      rw [ProjectiveFiltration.genericFiber_constantLift, generic_fiber_projective_limit]; exact pos v hWitness s
  have step : ∀ v ∈ N, ProjectiveFiltration.localPairing v (z v) (projectiveLimit p N z) ≤ ProjectiveFiltration.localPairing v (z' v) (projectiveLimit p N z) := fun v hWitness => by
    rw [e v hWitness]; linarith [ProjectiveFiltration.local_pairing_add_limit_le (projectiveLimit p N z) v (z v) (r v), hPairNonneg v hWitness]
  have deg : ProjectiveFiltration.filtrationScore N z (projectiveLimit p N z) ≤ ProjectiveFiltration.filtrationScore N z' (projectiveLimit p N z) := by
    unfold ProjectiveFiltration.filtrationScore; linarith [Finset.sum_le_sum step]
  linarith [H.eq, (projective_limit_condition p N z').le _ H.fin]

end SaturatedFiltration

section Branching
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (a b c : M.F)

theorem coe_zero_ne_coe_one : ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) ≠ ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
  fun h => _root_.zero_ne_one (OnePoint.coe_injective h)

theorem three_point_fun_zero : threePointCase a b c ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = a := by
  simp [threePointCase]

theorem three_point_fun_one : threePointCase a b c ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = b := by
  simp [threePointCase]

theorem three_point_fun_infty : threePointCase a b c OnePoint.infty = c := by
  simp [threePointCase]

variable {a b c}
theorem three_point_fun_property {P : M.F → Prop} (ha : P a) (hb : P b) (hc : P c) (v : OnePoint (PrimeFieldClosure p)) :
    P (threePointCase a b c v) := by
  unfold threePointCase; split_ifs <;> assumption

theorem three_point_fun_box (a' b' c' : M.F) (v : OnePoint (PrimeFieldClosure p)) :
    threePointCase (a ⊞₂ a') (b ⊞₂ b') (c ⊞₂ c') v = threePointCase a b c v ⊞₂ threePointCase a' b' c' v := by
  unfold threePointCase; split_ifs <;> rfl

variable {V V' : M.F} (hV : Filtration2.IsOpposite V V') (hCancelA : Filtration2.CancelsOnSteps V V' a) (hCancelB2 : Filtration2.CancelsOnSteps V V' b)
  (hCancelC : Filtration2.CancelsOnSteps V V' c)
include hV hCancelA hCancelB2 hCancelC

theorem norm_projective_limit_le_of_opposite_left (of_equiv2 : Filtration2.IsOpposite a c) :
    norm2 (projectiveLimit p (threePoints p) (threePointCase a b (c ⊞₂ V))) ≤ norm2 (V ⊞₂ b) := by
  classical
  have := norm_from_zero_projective_limit_le p coe_zero_ne_coe_one (OnePoint.infty_ne_coe _).symm (OnePoint.infty_ne_coe _).symm
    (z := threePointCase a b c) (z' := threePointCase a b (c ⊞₂ V)) hV (by rwa [three_point_fun_zero, three_point_fun_infty])
    (fun v _ => three_point_fun_property hCancelA hCancelB2 hCancelC v) (by simp [threePointCase]) (by simp [threePointCase]) (by simp [threePointCase])
  rw [three_point_fun_one] at this
  convert this using 4
  unfold threePoints; rfl

theorem norm_projective_limit_le_of_opposite_middle (of_equiv2 : Filtration2.IsOpposite b c) :
    norm2 (projectiveLimit p (threePoints p) (threePointCase a b (c ⊞₂ V))) ≤ norm2 (V ⊞₂ a) := by
  classical
  have := norm_from_zero_projective_limit_le p coe_zero_ne_coe_one.symm (OnePoint.infty_ne_coe _).symm (OnePoint.infty_ne_coe _).symm
    (z := threePointCase a b c) (z' := threePointCase a b (c ⊞₂ V)) hV (by rwa [three_point_fun_one, three_point_fun_infty])
    (fun v _ => three_point_fun_property hCancelA hCancelB2 hCancelC v) (by simp [threePointCase]) (by simp [threePointCase]) (by simp [threePointCase])
  rw [three_point_fun_zero, Finset.insert_comm] at this
  convert this using 4
  unfold threePoints; rfl

end Branching

theorem fixed_by_stabilizer_support_fiber_limit {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ : Type} {Z : SampleDomain → Γ}
    {N : Finset (OnePoint (PrimeFieldClosure p))} {z : OnePoint (PrimeFieldClosure p) → W.M.F} (hz : ∀ v ∈ N, Invariant2 Z (z v))
    (s) : Invariant2 Z (supportFiberLimit p N z s) := fun g hg =>
  (supportFiberLimit_map p N z s (W.act.hom g) (W.hActDim g Unit)).symm.trans
    (supportFiberLimit_congr p N _ _ s fun v hWitness => hz v hWitness g hg)

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.CoordinateModels.TensorConstruction
