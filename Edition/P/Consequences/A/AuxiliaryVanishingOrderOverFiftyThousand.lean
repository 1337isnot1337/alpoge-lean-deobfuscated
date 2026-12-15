/- Reading edition
Combines bounds for coalescing zeros with compatibility of integer matrices to obtain a
local vanishing estimate of order ⌊N0/50000⌋ times the number of admissible matrices
counted up to sign.
-/

module
public import P.Consequences.A.AuxiliarySeriesAnalyticVanishingOrder

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : CoeffFamily p}
  {F : ModMatrix p → ModMatrix p → ℍ → ℂ} {ψ : ModMatrix p}

variable {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p}
  {m : ModMatrix p → Fin r → Fin r → cyclotomicIntegers p} {R : ModMatrix p → ℍ → ℍ → ℂ}

private theorem exists_factor_of_multiset_zeros {U : Set ℂ} (hU : IsOpen U) (l : Multiset ℂ) :
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U → (∀ x ∈ l, x ∈ U) →
      (∀ x ∈ l, ((l.count x : ℕ) : ℕ∞) ≤ analyticOrderAt f x) →
      ∃ g, DifferentiableOn ℂ g U ∧ ∀ z, f z = (l.map fun x => z - x).prod * g z := by
  induction l using Multiset.induction_on with
  | empty => exact fun f hf _ _ => ⟨f, hf, by simp⟩
  | cons a l ih =>
    intro f hf hl ho
    have haU : a ∈ U := hl a (Multiset.mem_cons_self a l)
    have hfZero : f a = 0 := by
      refine apply_eq_zero_of_analyticOrderAt_ne_zero fun h0 => ?_
      have h1 := ho a (Multiset.mem_cons_self a l)
      simp [h0] at h1
    have hd : DifferentiableOn ℂ (dslope f a) U :=
      (Complex.differentiableOn_dslope (hU.mem_nhds haU)).mpr hf
    have hfd : f = (fun z => z - a) * dslope f a := by
      funext z
      have := sub_smul_dslope f a z
      rw [hfZero, sub_zero, smul_eq_mul] at this
      exact this.symm
    obtain ⟨g, hg, hfg⟩ := ih (dslope f a) hd (fun x hx => hl x (Multiset.mem_cons_of_mem hx)) (by
      intro x hx
      have h1 := ho x (Multiset.mem_cons_of_mem hx)
      rw [hfd, analyticOrderAt_mul (by fun_prop)
        (hd.analyticAt (hU.mem_nhds (hl x (Multiset.mem_cons_of_mem hx))))] at h1
      by_cases hxa : x = a
      · subst hxa
        rw [analyticOrderAt_id_sub_const_self, Multiset.count_cons_self, Nat.cast_add_one,
          add_comm] at h1
        exact (ENat.add_le_add_iff_left ENat.one_ne_top).mp h1
      · rwa [analyticOrderAt_id_sub_const_of_ne hxa, Multiset.count_cons_of_ne hxa,
          zero_add] at h1)
    refine ⟨g, hg, fun z => ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, mul_assoc, ← hfg z]
    exact congrFun hfd z

open Classical in
private theorem norm_le_prod_dist_of_zeros {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {c : ℂ} {ρ K : ℝ} (hρ : 0 < ρ)
    (hsub : Metric.closedBall c ρ ⊆ U) (hK : ∀ z ∈ Metric.closedBall c ρ, ‖f z‖ ≤ K)
    {ι : Type*} (s : Finset ι) (a : ι → ℂ) (N : ℕ) (ha : ∀ i ∈ s, ‖a i - c‖ ≤ ρ / 2)
    (ho : ∀ i ∈ s, ((N * (s.filter fun j => a j = a i).card : ℕ) : ℕ∞) ≤ analyticOrderAt f (a i))
    {z : ℂ} (hz : z ∈ Metric.closedBall c ρ) :
    ‖f z‖ ≤ K / (ρ / 2) ^ (N * s.card) * ∏ i ∈ s, ‖z - a i‖ ^ N := by
  have hmem : ∀ x ∈ N • s.val.map a, ∃ i ∈ s, a i = x := fun x hx => by
    simpa using Multiset.mem_of_mem_nsmul hx
  obtain ⟨g, hg, hfg⟩ := exists_factor_of_multiset_zeros hU (N • s.val.map a) f hf
    (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := hmem x hx
      exact hsub (mem_closedBall_iff_norm.mpr ((ha i hi).trans (by linarith))))
    (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := hmem x hx
      convert ho i hi using 2
      rw [Multiset.count_nsmul, Multiset.count_map, Finset.card_def, Finset.filter_val]
      simp only [eq_comm])
  have hnorm : ∀ w, ‖f w‖ = (∏ i ∈ s, ‖w - a i‖ ^ N) * ‖g w‖ := fun w => by
    rw [hfg w, norm_mul, Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_map, norm_pow,
      Finset.prod_pow, ← norm_prod]
    rfl
  have hpos : 0 < (ρ / 2) ^ (N * s.card) := by positivity
  have hgBound : ‖g z‖ ≤ K / (ρ / 2) ^ (N * s.card) := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball c ρ)
      Metric.isBounded_ball (DifferentiableOn.diffContOnCl ?_) (fun w hw => ?_) ?_
    · rw [closure_ball c hρ.ne']
      exact hg.mono hsub
    · rw [frontier_ball c hρ.ne'] at hw
      have hw' : ‖w - c‖ = ρ := mem_sphere_iff_norm.mp hw
      have hProdLower : (ρ / 2) ^ (N * s.card) ≤ ∏ i ∈ s, ‖w - a i‖ ^ N := by
        rw [pow_mul, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
        refine pow_le_pow_left₀ (by positivity) ?_ N
        have h1 := norm_sub_le_norm_sub_add_norm_sub w (a i) c
        linarith [ha i hi]
      rw [le_div_iff₀ hpos]
      calc ‖g w‖ * (ρ / 2) ^ (N * s.card) ≤ ‖g w‖ * ∏ i ∈ s, ‖w - a i‖ ^ N := by gcongr
        _ = ‖f w‖ := by rw [hnorm, mul_comm]
        _ ≤ K := hK w (Metric.sphere_subset_closedBall hw)
    · rwa [closure_ball c hρ.ne']
  rw [hnorm, mul_comm]
  gcongr

open Classical Filter Topology in
theorem local_norm_bound_of_analytic_orders {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ → ℂ} {c₁ c₂ : ℂ}
    (h₁ : c₁ ∈ U) (h₂ : c₂ ∈ U) (hG₂ : ∀ w₁, DifferentiableOn ℂ (G w₁) U)
    (hG₁ : ∀ w₂, ContinuousAt (fun w₁ => G w₁ w₂) c₁)
    (hG : ContinuousAt (fun w : ℂ × ℂ => G w.1 w.2) (c₁, c₂))
    {ι : Type*} (s : Finset ι) (a : ι → ℂ → ℂ) (N : ℕ)
    (ha : ∀ i ∈ s, DifferentiableAt ℂ (a i) c₁ ∧ a i c₁ = c₂)
    (ho : ∀ w₁ ∈ U, w₁ ≠ c₁ → ∀ i ∈ s, a i w₁ ∈ U →
      ((N * (s.filter fun j => a j w₁ = a i w₁).card : ℕ) : ℕ∞) ≤ analyticOrderAt (G w₁) (a i w₁)) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ w₁ w₂ (σ : ℝ), σ < ε → ‖w₁ - c₁‖ ≤ σ → ‖w₂ - c₂‖ ≤ σ →
      ‖G w₁ w₂‖ ≤ C * σ ^ (N * s.card) := by
  set K := ‖G c₁ c₂‖ + 1 with hKDef
  have hK : ∀ᶠ w : ℂ × ℂ in 𝓝 (c₁, c₂), ‖G w.1 w.2‖ ≤ K :=
    hG.norm.eventually (ge_mem_nhds (by simp [hKDef]))
  rw [nhds_prod_eq, eventually_prod_iff] at hK
  obtain ⟨P₁, hP₁, P₂, hP₂, hK⟩ := hK
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hP₂.and (hU.mem_nhds h₂))
  have hL : ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ w in 𝓝 c₁, ∀ i ∈ s, ‖a i w - c₂‖ ≤ L * ‖w - c₁‖ := by
    have hO : ∀ i ∈ s, ∃ L : ℝ, 0 < L ∧ ∀ᶠ w in 𝓝 c₁, ‖a i w - c₂‖ ≤ L * ‖w - c₁‖ := by
      intro i hi
      obtain ⟨L, hL, hb⟩ := (ha i hi).1.isBigO_sub.exists_pos
      exact ⟨L, hL, by simpa [(ha i hi).2] using hb.bound⟩
    choose! L hLPos26 hL using hO
    refine ⟨∑ i ∈ s, L i, Finset.sum_nonneg fun i hi => (hLPos26 i hi).le, ?_⟩
    rw [eventually_all_finset]
    intro i hi
    filter_upwards [hL i hi] with w hw
    refine hw.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Finset.single_le_sum (fun j hj => (hLPos26 j hj).le) hi
  obtain ⟨L, hLPos26, hL⟩ := hL
  have hNear : ∀ᶠ w in 𝓝 c₁, ∀ i ∈ s, ‖a i w - c₂‖ ≤ ρ / 2 := by
    rw [eventually_all_finset]
    intro i hi
    have hc : ContinuousAt (fun w => ‖a i w - c₂‖) c₁ :=
      ((ha i hi).1.continuousAt.sub continuousAt_const).norm
    exact hc.eventually (ge_mem_nhds (by simp [(ha i hi).2, hρ]))
  set D := K / (ρ / 2) ^ (N * s.card) with hD
  have hD0 : 0 ≤ D := by positivity
  have hEventually : ∀ᶠ w₁ in 𝓝 c₁, w₁ ≠ c₁ → ∀ w₂ ∈ Metric.closedBall c₂ ρ,
      ‖G w₁ w₂‖ ≤ D * (‖w₂ - c₂‖ + L * ‖w₁ - c₁‖) ^ (N * s.card) := by
    filter_upwards [hP₁, hL, hNear, hU.mem_nhds h₁] with w₁ hw₁ hLBound16 hNearCenter hwMemU hNonzero w₂ hw₂
    have hsub : Metric.closedBall c₂ ρ ⊆ U := fun z hz => (hball hz).2
    refine (norm_le_prod_dist_of_zeros hU (hG₂ w₁) hρ hsub (fun z hz => hK hw₁ (hball hz).1) s
      (fun i => a i w₁) N hNearCenter (fun i hi => ho w₁ hwMemU hNonzero i hi
        (hsub (mem_closedBall_iff_norm.mpr ((hNearCenter i hi).trans (by linarith))))) hw₂).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hD0
    rw [pow_mul, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ N
    have h1 := norm_sub_le_norm_sub_add_norm_sub w₂ c₂ (a i w₁)
    rw [norm_sub_rev c₂] at h1
    linarith [hLBound16 i hi]
  have hGBound : ∀ w₂ ∈ Metric.closedBall c₂ ρ,
      ‖G c₁ w₂‖ ≤ D * (‖w₂ - c₂‖ + L * ‖c₁ - c₁‖) ^ (N * s.card) := by
    intro w₂ hw₂
    have hc : ContinuousAt (fun w₁ => D * (‖w₂ - c₂‖ + L * ‖w₁ - c₁‖) ^ (N * s.card)) c₁ := by
      fun_prop
    refine le_of_tendsto_of_tendsto (b := 𝓝[≠] c₁) ((hG₁ w₂).norm.tendsto.mono_left
      nhdsWithin_le_nhds) (hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds hEventually, self_mem_nhdsWithin] with w₁ hw₁ hNonzero
    exact hw₁ hNonzero w₂ hw₂
  obtain ⟨ε, hε, hBall⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hEventually
  refine ⟨D * (1 + L) ^ (N * s.card), min ε ρ, by positivity, lt_min hε hρ,
    fun w₁ w₂ σ hσ hw₁ hw₂ => ?_⟩
  have hwTwoMem : w₂ ∈ Metric.closedBall c₂ ρ :=
    mem_closedBall_iff_norm.mpr (hw₂.trans (hσ.le.trans (min_le_right _ _)))
  have hb : ‖G w₁ w₂‖ ≤ D * (‖w₂ - c₂‖ + L * ‖w₁ - c₁‖) ^ (N * s.card) := by
    by_cases hNonzero : w₁ = c₁
    · rw [hNonzero]
      exact hGBound w₂ hwTwoMem
    · exact hBall (mem_closedBall_iff_norm.mpr (hw₁.trans (hσ.le.trans (min_le_left _ _))))
        hNonzero w₂ hwTwoMem
  refine hb.trans ?_
  rw [mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hD0
  nlinarith [mul_le_mul_of_nonneg_left hw₁ hLPos26]

theorem mobius_denom_ne_zero_of_im_pos {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : X.det ≠ 0) {z : ℂ}
    (hz : 0 < z.im) : (X 1 0 : ℂ) * z + X 1 1 ≠ 0 := by
  intro h0
  have h1 : X 1 0 = 0 := by simpa [hz.ne'] using congrArg Complex.im h0
  have h2 : X 1 1 = 0 := by simpa [h1] using h0
  exact hX (by simp [Matrix.det_fin_two, h1, h2])

private theorem IsMobiusTransform.sl_mul {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (h : IsMobiusTransform X τ₁ τ₂)
    (g : SL(2, ℤ)) : IsMobiusTransform (g.1 * X) τ₁ (g • τ₂) := by
  refine ⟨by simpa [Matrix.det_mul] using h.1, ?_⟩
  have hden := mobius_denom_ne_zero_of_im_pos (X := g.1) (by simp) τ₂.im_pos
  have h2 := h.2
  rw [coe_specialLinearGroup_apply]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, eq_intCast, Complex.ofReal_intCast,
    Int.cast_add, Int.cast_mul] at hden ⊢
  rw [← mul_div_assoc, eq_div_iff hden]
  have hDet29 : (g.1 0 0 : ℂ) * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    exact_mod_cast (Matrix.det_fin_two g.1).symm.trans g.2
  linear_combination (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 : ℂ) * h2

private theorem IsSmallModularWitness.sl_mul {X : Matrix (Fin 2) (Fin 2) ℤ} (h : IsSmallModularWitness ψ X) (g : SL(2, ℤ)) :
    IsSmallModularWitness (g.1.map ((↑) : ℤ → ZMod p) * ψ) (g.1 * X) := by
  have hMapCompat3 : (g.1 * X).map ((↑) : ℤ → ZMod p) =
      g.1.map ((↑) : ℤ → ZMod p) * X.map ((↑) : ℤ → ZMod p) :=
    Matrix.map_mul (f := Int.castRingHom (ZMod p))
  have hDet29 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [← Int.cast_det, g.2, Int.cast_one]
  have hadj : (g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p) = 1 := by
    rw [Matrix.adjugate_mul, hDet29, one_smul]
  have hd : (g.1 * X).det = X.det := by simp [Matrix.det_mul]
  rw [IsSmallModularWitness, hd, hMapCompat3]
  refine ⟨fun h0 => h.1 ?_, h.2.1, h.2.2.imp (fun h1 => ⟨?_, h1.2⟩) fun h1 => ⟨?_, h1.2⟩⟩
  · rw [← Matrix.one_mul (X.map _), ← hadj, Matrix.mul_assoc, h0, Matrix.mul_zero]
  · rw [Matrix.adjugate_mul_distrib, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hadj, Matrix.one_mul, h1.1]
  · obtain ⟨k, hk⟩ := h1.1
    exact ⟨k, by rw [hk, Matrix.mul_smul]⟩

private theorem IsSmallModularWitness.neg2 {X : Matrix (Fin 2) (Fin 2) ℤ} (h : IsSmallModularWitness ψ X) : IsSmallModularWitness ψ (-X) := by
  have hMapCompat3 : (-X).map ((↑) : ℤ → ZMod p) = -X.map ((↑) : ℤ → ZMod p) := by
    ext i j
    simp
  have hd : (-X).det = X.det := by simp [Matrix.det_neg]
  rw [IsSmallModularWitness, hd, hMapCompat3]
  refine ⟨neg_ne_zero.mpr h.1, h.2.1, h.2.2.imp (fun h1 => ⟨?_, h1.2⟩) fun h1 => ⟨?_, h1.2⟩⟩
  · rw [Matrix.neg_mul, Matrix.trace_neg, h1.1, neg_zero]
  · obtain ⟨k, hk⟩ := h1.1
    exact ⟨-k, by rw [hk, _root_.neg_smul]⟩

private theorem exists_primitive_upper_triangular {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : 0 < X.det) :
    ∃ (g : SL(2, ℤ)) (a d : ℕ) (b₀ e u v w : ℤ), 0 < a ∧ 0 < d ∧ e ≠ 0 ∧
      u * a + v * b₀ + w * d = 1 ∧ g.1 * X = !![e * a, e * b₀; 0, e * d] := by
  have h0 : 0 < Int.gcd (X 0 0) (X 1 0) := by
    refine Int.gcd_pos_iff.mpr ?_
    by_contra! h1
    simp [Matrix.det_fin_two, h1.1, h1.2] at hX
  obtain ⟨k, x, y, hk, hxy, hx, hy⟩ := Int.exists_gcd_one' h0
  obtain ⟨α, γ, hαγ⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hxy
  let g : SL(2, ℤ) := ⟨!![α, γ; -y, x], by rw [Matrix.det_fin_two_of]; linear_combination hαγ⟩
  obtain ⟨B, D, hT⟩ : ∃ B D : ℤ, g.1 * X = !![(k : ℤ), B; 0, D] := by
    refine ⟨(g.1 * X) 0 1, (g.1 * X) 1 1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
    · linear_combination (k : ℤ) * hαγ
    · ring
  have hD : 0 < D := by
    have h1 : (g.1 * X).det = X.det := by simp [Matrix.det_mul]
    rw [hT, Matrix.det_fin_two_of] at h1
    have hk' : (0 : ℤ) < k := by exact_mod_cast hk
    exact (mul_pos_iff_of_pos_left hk').mp (by linarith)
  set e : ℕ := Int.gcd (Int.gcd k D : ℤ) B with he
  have he0 : 0 < e := Int.gcd_pos_of_ne_zero_left _ (by simp [hk.ne'])
  have hePos : (0 : ℤ) < e := by exact_mod_cast he0
  have h1 : (e : ℤ) ∣ (Int.gcd k D : ℤ) := Int.gcd_dvd_left ..
  obtain ⟨a, ha⟩ : (e : ℤ) ∣ k := h1.trans (Int.gcd_dvd_left ..)
  obtain ⟨d, hd⟩ : (e : ℤ) ∣ D := h1.trans (Int.gcd_dvd_right ..)
  obtain ⟨b₀, hb⟩ : (e : ℤ) ∣ B := Int.gcd_dvd_right ..
  have ha0 : 0 < a := (mul_pos_iff_of_pos_left hePos).mp (by rw [← ha]; exact_mod_cast hk)
  have hdPos : 0 < d := (mul_pos_iff_of_pos_left hePos).mp (hd ▸ hD)
  have hb1 := Int.gcd_eq_gcd_ab (Int.gcd k D : ℤ) B
  have hb2 := Int.gcd_eq_gcd_ab (k : ℤ) D
  lift a to ℕ using ha0.le
  lift d to ℕ using hdPos.le
  refine ⟨g, a, d, b₀, e, Int.gcdA k D * Int.gcdA (Int.gcd k D : ℤ) B,
    Int.gcdB (Int.gcd k D : ℤ) B, Int.gcdB k D * Int.gcdA (Int.gcd k D : ℤ) B,
    by exact_mod_cast ha0, by exact_mod_cast hdPos, hePos.ne', ?_, by rw [hT, ← ha, ← hb, ← hd]⟩
  refine mul_left_cancel₀ hePos.ne' ?_
  rw [← he] at hb1
  linear_combination -hb1 - Int.gcdA (Int.gcd k D : ℤ) B * hb2 -
    Int.gcdA k D * Int.gcdA (Int.gcd k D : ℤ) B * ha - Int.gcdB (Int.gcd k D : ℤ) B * hb -
    Int.gcdB k D * Int.gcdA (Int.gcd k D : ℤ) B * hd

private theorem eq_multiple_of_two_compatible_pairs {a d b₀ u v w : ℤ} (ha : a ≠ 0) (hd : d ≠ 0)
    (hBezout12 : u * a + v * b₀ + w * d = 1) {Y : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ z₁ z₂ : ℍ}
    (hNonzero : z₁ ≠ τ₁) (hτ : (a : ℂ) * τ₁ + b₀ = d * τ₂) (hz : (a : ℂ) * z₁ + b₀ = d * z₂)
    (hCompatTau : IsMobiusTransform Y τ₁ τ₂) (hCompatZ : IsMobiusTransform Y z₁ z₂) :
    ∃ k : ℤ, Y = !![k * a, k * b₀; 0, k * d] := by
  have hsub : (z₁ : ℂ) - τ₁ ≠ 0 := sub_ne_zero.mpr fun h0 => hNonzero (UpperHalfPlane.ext h0)
  have e1 : ((a * Y 1 0 : ℤ) : ℂ) * ((z₁ : ℂ) + τ₁) +
      ((a * Y 1 1 + b₀ * Y 1 0 - d * Y 0 0 : ℤ) : ℂ) = 0 := by
    refine mul_left_cancel₀ hsub ?_
    push_cast
    linear_combination ((Y 1 0 : ℂ) * z₁ + Y 1 1) * hz - ((Y 1 0 : ℂ) * τ₁ + Y 1 1) * hτ -
      d * hCompatZ.2 + d * hCompatTau.2
  have hYLowerLeft : Y 1 0 = 0 := by
    have h1 := congrArg Complex.im e1
    have h2 : z₁.im + τ₁.im ≠ 0 := (add_pos z₁.im_pos τ₁.im_pos).ne'
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_im, Complex.intCast_re, zero_mul,
      add_zero, Complex.zero_im, UpperHalfPlane.coe_im, mul_eq_zero, h2, or_false,
      Int.cast_eq_zero, ha, false_or] at h1
    exact h1
  have hYDiagRel : d * Y 0 0 = a * Y 1 1 := by
    simp only [hYLowerLeft, mul_zero, Int.cast_zero, zero_mul, zero_add, add_zero, Int.cast_eq_zero] at e1
    linarith
  have hYOffDiagRel : d * Y 0 1 = b₀ * Y 1 1 := by
    have h1 : (d : ℂ) * Y 0 0 = a * Y 1 1 := by exact_mod_cast hYDiagRel
    have h2 := hCompatTau.2
    rw [hYLowerLeft, Int.cast_zero] at h2
    have h3 : (d : ℂ) * Y 0 1 = b₀ * Y 1 1 := by
      linear_combination d * h2 - τ₁ * h1 - Y 1 1 * hτ
    exact_mod_cast h3
  have hYCorner : Y 1 1 = (u * Y 0 0 + v * Y 0 1 + w * Y 1 1) * d := by
    linear_combination -u * hYDiagRel - v * hYOffDiagRel - Y 1 1 * hBezout12
  refine ⟨u * Y 0 0 + v * Y 0 1 + w * Y 1 1, ?_⟩
  generalize u * Y 0 0 + v * Y 0 1 + w * Y 1 1 = k at hYCorner
  ext i j
  fin_cases i <;> fin_cases j
  · exact mul_left_cancel₀ hd (show d * Y 0 0 = d * (k * a) by linear_combination hYDiagRel + a * hYCorner)
  · exact mul_left_cancel₀ hd (show d * Y 0 1 = d * (k * b₀) by linear_combination hYOffDiagRel + b₀ * hYCorner)
  · simpa using hYLowerLeft
  · simpa using hYCorner

private theorem AuxiliaryData.analytic_order_ge_of_affine_compatible (h : AuxiliaryData c m₀ N₀ t A r b β n m R)
    (hψ : ψ.det = t) {τ₁ τ₂ z₁ z₂ : ℍ} (hNonzero : z₁ ≠ τ₁) (S : Finset (Matrix (Fin 2) (Fin 2) ℤ))
    (hS : ∀ X ∈ S, IsSmallModularWitness ψ X ∧ IsMobiusTransform X τ₁ τ₂ ∧ IsMobiusTransform X z₁ z₂ ∧ -X ∉ S) :
    ((N₀ / 50000 * S.card : ℕ) : ℕ∞) ≤ analyticOrderAt (fun z : ℂ => R ψ z₁ (ofComplex z)) z₂ := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨X, hX⟩
  · simp
  obtain ⟨g, a, d, b₀, e, u, v, w, ha, hd, he, hBezout12, hg⟩ :=
    exists_primitive_upper_triangular (hS X hX).2.1.1
  have hRelate : ∀ {x y : ℍ}, IsMobiusTransform X x y → (a : ℂ) * x + b₀ = d * (g • y : ℍ) := by
    intro x y hxy
    have h1 := (hxy.sl_mul g).2
    rw [hg] at h1
    refine mul_left_cancel₀ (Int.cast_ne_zero.mpr he) ?_
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Int.cast_mul,
      Int.cast_natCast, Int.cast_zero] at h1
    linear_combination h1
  have hk : ∀ Y ∈ S, ∃ k : ℤ, g.1 * Y = !![k * a, k * b₀; 0, k * d] := fun Y hY =>
    eq_multiple_of_two_compatible_pairs (by exact_mod_cast ha.ne') (by exact_mod_cast hd.ne') hBezout12 hNonzero
      (by exact_mod_cast hRelate (hS X hX).2.1) (by exact_mod_cast hRelate (hS X hX).2.2.1)
      ((hS Y hY).2.1.sl_mul g) ((hS Y hY).2.2.1.sl_mul g)
  choose! k hk using hk
  have hCancel : ∀ Y Y' : Matrix (Fin 2) (Fin 2) ℤ, g.1 * Y = g.1 * Y' → Y = Y' := by
    intro Y Y' hY
    have hadj : g.1.adjugate * g.1 = 1 := by rw [Matrix.adjugate_mul, g.2, one_smul]
    rw [← Matrix.one_mul Y, ← Matrix.one_mul Y', ← hadj, Matrix.mul_assoc, hY, Matrix.mul_assoc]
  have hneg : ∀ j : ℤ, !![-j * a, -j * b₀; 0, -j * d] = -!![j * a, j * b₀; 0, j * d] := by
    intro j
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hinj : Set.InjOn (fun Y => (k Y).natAbs) S := by
    intro Y hY Y' hY' hAbsEq
    rcases Int.natAbs_eq_natAbs_iff.mp hAbsEq with h1 | h1
    · exact hCancel Y Y' (by rw [hk Y hY, hk Y' hY', h1])
    · refine absurd hY ?_
      rw [hCancel Y (-Y') (by rw [hk Y hY, Matrix.mul_neg, hk Y' hY', h1, hneg])]
      exact (hS Y' hY').2.2.2
  have hDet29 : (g.1.map ((↑) : ℤ → ZMod p) * ψ).det = t := by
    rw [Matrix.det_mul, ← Int.cast_det, g.2, Int.cast_one, one_mul, hψ]
  have hApplied11 := h.analytic_order_ge_branch_count hDet29 b₀ ha hd (S.image fun Y => (k Y).natAbs) (by
    intro j hj
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hj
    have h1 := (hS Y hY).1.sl_mul g
    rw [hk Y hY] at h1
    refine ⟨Int.natAbs_pos.mpr fun h0 => ?_, ?_⟩
    · simpa [h0] using h1.2.1
    · rcases Int.natAbs_eq (k Y) with h2 | h2
      · rwa [← h2]
      · have h3 := h1.neg2
        rwa [← hneg, show -k Y = ((k Y).natAbs : ℤ) by omega] at h3) z₁
  rw [Finset.card_image_of_injOn hinj] at hApplied11
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [hRelate (hS X hX).2.2.1, mul_div_cancel_left₀ _ hd'] at hApplied11
  have hDetPos : 0 < (g : GL (Fin 2) ℝ).val.det := by
    rw [show (g : GL (Fin 2) ℝ).val.det = 1 from (SpecialLinearGroup.map (Int.castRingHom ℝ) g).2]
    exact one_pos
  have hcomp := analyticOrderAt_comp_of_deriv_ne_zero
    (f := fun z : ℂ => R (g.1.map ((↑) : ℤ → ZMod p) * ψ) z₁ (ofComplex z))
    (z₂.analyticAt_smul hDetPos) (deriv_smul_ne_zero hDetPos z₂)
  simp only [ofComplex_apply, Function.comp_def, ← ModularGroup.sl_moeb] at hcomp
  rw [← hcomp] at hApplied11
  simpa only [(h.transport7 ψ g g z₁ _ hψ).1] using hApplied11

theorem AuxiliaryData.eval_of_complex_eq_bilinear_sum (h : AuxiliaryData c m₀ N₀ t A r b β n m R) (hψ : ψ.det = t)
    (w₁ w₂ : ℂ) : R ψ (ofComplex w₁) (ofComplex w₂) =
      (n : ℂ)⁻¹ * ∑ i, ∑ i', m ψ i i' * (b i ∘ ofComplex) w₁ * (b i' ∘ ofComplex) w₂ := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast h.pos.2.ne'
  rw [eq_inv_mul_iff_mul_eq₀ hn, h.tensor ψ _ _ hψ]
  rfl

open Classical in
private theorem AuxiliaryData.local_norm_bound_of_affine_compatible (h : AuxiliaryData c m₀ N₀ t A r b β n m R) (τ₁ τ₂ : ℍ)
    (s : Finset (Matrix (Fin 2) (Fin 2) ℤ)) (hψ : ψ.det = t)
    (hs : ∀ X ∈ s, IsSmallModularWitness ψ X ∧ IsMobiusTransform X τ₁ τ₂ ∧ -X ∉ s) :
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ (w₁ w₂ : ℂ) (σ : ℝ), σ < ε → ‖w₁ - τ₁‖ ≤ σ → ‖w₂ - τ₂‖ ≤ σ →
      ‖R ψ (ofComplex w₁) (ofComplex w₂)‖ ≤ C * σ ^ (N₀ / 50000 * s.card) := by
  have hb : ∀ i, DifferentiableOn ℂ (b i ∘ ofComplex) {z | 0 < z.im} := fun i =>
    mdifferentiable_iff.mp (h.expansion i).1
  have hbc : ∀ i (τ : ℍ), ContinuousAt (b i ∘ ofComplex) τ := fun i τ =>
    (hb i).continuousOn.continuousAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  refine local_norm_bound_of_analytic_orders (G := fun w₁ w₂ => R ψ (ofComplex w₁) (ofComplex w₂))
    isOpen_upperHalfPlaneSet τ₁.im_pos τ₂.im_pos (fun w₁ => ?_) (fun w₂ => ?_) ?_ s
    (fun X z => ((X 0 0 : ℂ) * z + X 0 1) / (X 1 0 * z + X 1 1)) _ (fun X hX => ?_) ?_
  · simp only [h.eval_of_complex_eq_bilinear_sum hψ]
    exact (DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun i' _ =>
      (hb i').const_mul _).const_mul _
  · simp only [h.eval_of_complex_eq_bilinear_sum hψ]
    exact continuousAt_const.mul (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun i' _ =>
      (continuousAt_const.mul (hbc i τ₁)).mul continuousAt_const)
  · simp only [h.eval_of_complex_eq_bilinear_sum hψ]
    exact continuousAt_const.mul (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun i' _ =>
      (continuousAt_const.mul ((hbc i τ₁).comp_of_eq continuousAt_fst rfl)).mul
        ((hbc i' τ₂).comp_of_eq continuousAt_snd rfl))
  · have hden := mobius_denom_ne_zero_of_im_pos (hs X hX).2.1.1.ne' τ₁.im_pos
    exact ⟨by fun_prop (disch := exact hden), by rw [(hs X hX).2.1.2, mul_div_cancel_left₀ _ hden]⟩
  · intro w₁ hw₁ hNonzero X hX hzTwoMem
    have hApplied11 := h.analytic_order_ge_of_affine_compatible hψ (τ₁ := τ₁) (τ₂ := τ₂) (z₁ := ⟨w₁, hw₁⟩) (z₂ := ⟨_, hzTwoMem⟩)
      (fun h0 => hNonzero (congrArg UpperHalfPlane.coe h0))
      (s.filter fun Y => ((Y 0 0 : ℂ) * w₁ + Y 0 1) / (Y 1 0 * w₁ + Y 1 1) =
        ((X 0 0 : ℂ) * w₁ + X 0 1) / (X 1 0 * w₁ + X 1 1)) fun Y hY => by
        obtain ⟨hYMem, hY⟩ := Finset.mem_filter.mp hY
        refine ⟨(hs Y hYMem).1, (hs Y hYMem).2.1, ⟨(hs Y hYMem).2.1.1, ?_⟩,
          fun h0 => (hs Y hYMem).2.2 (Finset.mem_filter.mp h0).1⟩
        rw [div_eq_iff (mobius_denom_ne_zero_of_im_pos (hs Y hYMem).2.1.1.ne' hw₁)] at hY
        exact hY.trans (mul_comm _ _)
    rwa [ofComplex_apply_of_im_pos hw₁]

theorem AuxiliaryData.order (h : AuxiliaryData c m₀ N₀ t A r b β n m R) (ψ : ModMatrix p) (τ₁ τ₂ : ℍ)
    (s : Finset (Matrix (Fin 2) (Fin 2) ℤ)) (hψ : ψ.det = t)
    (hs : ∀ X ∈ s, IsSmallModularWitness ψ X ∧ IsMobiusTransform X τ₁ τ₂ ∧ -X ∉ s) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ρ : ℝ), ρ < δ → dist z₁ τ₁ ≤ ρ → dist z₂ τ₂ ≤ ρ →
      ‖R ψ z₁ z₂‖ ≤ C * ρ ^ (N₀ / 50000 * s.card) := by
  obtain ⟨C, ε, hC, hε, hb⟩ := h.local_norm_bound_of_affine_compatible τ₁ τ₂ s hψ hs
  set L := 2 * (τ₁.im + τ₂.im) with hL
  have h₁ := τ₁.im_pos
  have h₂ := τ₂.im_pos
  have hLPos26 : 0 < L := by positivity
  refine ⟨C * L ^ (N₀ / 50000 * s.card), min 1 (ε / L), by positivity,
    fun z₁ z₂ ρ hρ hz₁ hz₂ => ?_⟩
  have hRhoNonneg : 0 ≤ ρ := dist_nonneg.trans hz₁
  have hRhoLe : ρ ≤ 1 := hρ.le.trans (min_le_left _ _)
  have hExpSub : Real.exp ρ - 1 ≤ 2 * ρ := by
    have h1 := Real.abs_exp_sub_one_le (x := ρ) (by rwa [abs_of_nonneg hRhoNonneg])
    rw [abs_of_nonneg hRhoNonneg] at h1
    exact (le_abs_self _).trans h1
  have hdist : ∀ z τ : ℍ, dist z τ ≤ ρ → 2 * τ.im ≤ L → ‖(z : ℂ) - τ‖ ≤ L * ρ := by
    intro z τ hz hτ
    rw [← dist_eq_norm]
    have h1 : Real.exp (dist z τ) - 1 ≤ 2 * ρ := by linarith [Real.exp_le_exp.mpr hz]
    calc dist (z : ℂ) τ ≤ τ.im * (Real.exp (dist z τ) - 1) := dist_coe_le z τ
      _ ≤ τ.im * (2 * ρ) := mul_le_mul_of_nonneg_left h1 τ.im_pos.le
      _ ≤ L * ρ := by nlinarith
  have h1 := hb z₁ z₂ (L * ρ) ((lt_div_iff₀' hLPos26).mp (hρ.trans_le (min_le_right _ _)))
    (hdist z₁ τ₁ hz₁ (by linarith)) (hdist z₂ τ₂ hz₂ (by linarith))
  rwa [ofComplex_apply, ofComplex_apply, mul_pow, ← mul_assoc] at h1

end ArithmeticResults
