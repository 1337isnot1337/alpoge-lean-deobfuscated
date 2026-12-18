/- Reading edition
Develops closure properties of exponential-type upper bounds on the half-plane, bounds
roots of polynomial constraints, and proves analyticity, reindexing and divisibility facts
for algebraic relations among coordinate families.
-/

import P.MixedShimura.A.AnalyticUniformizationFramework

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.AnalyticUniformization.P
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization

def HasExpGrowthOnUpperHalf (φ : ℂ → ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ upperHalf, φ u ≤ C * Real.exp (C * u.im)

theorem exp_bound_mono {C C' t : ℝ} (h : C ≤ C') (h0 : 0 ≤ C') (ht : 0 ≤ t) :
    C * Real.exp (C * t) ≤ C' * Real.exp (C' * t) :=
  mul_le_mul h (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h ht)) (Real.exp_pos _).le h0

theorem ground_of_bound {φ : ℂ → ℝ} {C : ℝ} (h : ∀ u ∈ upperHalf, φ u ≤ C * Real.exp (C * u.im)) : HasExpGrowthOnUpperHalf φ :=
  ⟨|C|, abs_nonneg C, fun u hu => (h u hu).trans (exp_bound_mono (le_abs_self C) (abs_nonneg C) (le_of_lt hu))⟩

theorem HasExpGrowthOnUpperHalf.mono {φ ψ : ℂ → ℝ} (h : HasExpGrowthOnUpperHalf ψ) (k : ∀ u ∈ upperHalf, φ u ≤ ψ u) : HasExpGrowthOnUpperHalf φ :=
  let ⟨C, h0, h1⟩ := h
  ⟨C, h0, fun u hu => (k u hu).trans (h1 u hu)⟩

theorem ground_const (c : ℝ) : HasExpGrowthOnUpperHalf fun _ => c :=
  ⟨|c|, abs_nonneg c, fun u hu => (le_abs_self c).trans (le_mul_of_one_le_right (abs_nonneg c)
    (Real.one_le_exp (mul_nonneg (abs_nonneg c) (le_of_lt hu))))⟩

theorem HasExpGrowthOnUpperHalf.add {φ ψ : ℂ → ℝ} (h : HasExpGrowthOnUpperHalf φ) (k : HasExpGrowthOnUpperHalf ψ) : HasExpGrowthOnUpperHalf fun u => φ u + ψ u := by
  obtain ⟨C, h0, h1⟩ := h
  obtain ⟨D, hK6, k1_2⟩ := k
  refine ⟨C + D, add_nonneg h0 hK6, fun u hu => ?_⟩
  have hu' : 0 < u.im := hu
  have a : Real.exp (C * u.im) ≤ Real.exp ((C + D) * u.im) := Real.exp_le_exp.2 (by nlinarith)
  have b : Real.exp (D * u.im) ≤ Real.exp ((C + D) * u.im) := Real.exp_le_exp.2 (by nlinarith)
  nlinarith [h1 u hu, k1_2 u hu, mul_le_mul_of_nonneg_left a h0, mul_le_mul_of_nonneg_left b hK6]

theorem HasExpGrowthOnUpperHalf.mul {φ ψ : ℂ → ℝ} (h : HasExpGrowthOnUpperHalf φ) (k : HasExpGrowthOnUpperHalf ψ) (p : ∀ u, 0 ≤ ψ u) : HasExpGrowthOnUpperHalf fun u => φ u * ψ u := by
  obtain ⟨C, h0, h1⟩ := h
  obtain ⟨D, hK6, k1_2⟩ := k
  have cd := mul_nonneg h0 hK6
  refine ⟨C * D + C + D, by linarith, fun u hu => ?_⟩
  have hu' : 0 < u.im := hu
  refine (mul_le_mul (h1 u hu) (k1_2 u hu) (p u) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  exact mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by linarith)

theorem ground_sum {ι : Type} (s : Finset ι) (φ : ι → ℂ → ℝ) (h : ∀ i, HasExpGrowthOnUpperHalf (φ i)) : HasExpGrowthOnUpperHalf fun u => ∑ i ∈ s, φ i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ground_const 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih

theorem eval_ground {d : Type} [Fintype d] {a : ℂ → d → ℂ} (h : HasExpGrowthOnUpperHalf fun u => ‖a u‖) (R : MvPolynomial d ℂ) :
    HasExpGrowthOnUpperHalf fun u => ‖MvPolynomial.eval (a u) R‖ := by
  induction R using MvPolynomial.induction_on with
  | C c => simpa using ground_const ‖c‖
  | add p q hp hq => exact (hp.add hq).mono fun u _ => by rw [map_add]; exact norm_add_le _ _
  | mul_X p i hp =>
    refine (hp.mul h fun _ => norm_nonneg _).mono fun u _ => ?_
    rw [map_mul, norm_mul, MvPolynomial.eval_X]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (a u) i) (norm_nonneg _)

theorem norm_root_le3 {d : Type} (P : Polynomial (MvPolynomial d ℂ)) (q : MvPolynomial d ℂ) (w : d → ℂ) (y : ℂ)
    (h0 : MvPolynomial.eval w (P.leadingCoeff * q) ≠ 0) (h : polyEvalAt P w y = 0) :
    ‖y‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖) *
      (‖MvPolynomial.eval w q‖ * ‖MvPolynomial.eval w (P.leadingCoeff * q)‖⁻¹) + 1 := by
  rw [map_mul] at h0
  have relativeMass := left_ne_zero_of_mul h0
  have q0 := norm_ne_zero_iff.2 (right_ne_zero_of_mul h0)
  have e1 := Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero (MvPolynomial.eval w) relativeMass
  have e2 := Polynomial.natDegree_map_of_leadingCoeff_ne_zero (MvPolynomial.eval w) relativeMass
  have b := (Polynomial.IsRoot.norm_lt_cauchyBound (p := P.map (MvPolynomial.eval w))
    (Polynomial.leadingCoeff_ne_zero.1 (e1 ▸ relativeMass)) h).le
  have s : (Finset.range P.natDegree).sup (fun i => ‖(P.map (MvPolynomial.eval w)).coeff i‖₊) ≤
      ∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖₊ := Finset.sup_le fun i hi => by
    rw [Polynomial.coeff_map]
    exact Finset.single_le_sum (f := fun i => ‖MvPolynomial.eval w (P.coeff i)‖₊) (fun _ _ => zero_le) hi
  rw [Polynomial.cauchyBound, e1, e2] at b
  have b2 := b.trans (add_le_add (div_le_div_of_nonneg_right s zero_le) le_rfl)
  have hNormYLe : ‖y‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖MvPolynomial.eval w (P.coeff i)‖) /
      ‖MvPolynomial.eval w P.leadingCoeff‖ + 1 := by simpa using NNReal.coe_le_coe.2 b2
  refine hNormYLe.trans_eq ?_
  rw [map_mul, norm_mul, mul_inv, mul_comm _ ‖MvPolynomial.eval w q‖⁻¹, mul_inv_cancel_left₀ q0, div_eq_mul_inv]

theorem exists_root_of_pow_eq : TranscendenceStatement := by
  intro G m d e _ _ _ U Q S β hS hβ
  obtain ⟨C, hC⟩ := hβ.pairModel_property
  have g1 : HasExpGrowthOnUpperHalf fun u => ‖(β u).1‖ := ground_of_bound fun u hu => (hC u hu).1
  have g2 : HasExpGrowthOnUpperHalf fun u => ‖MvPolynomial.eval (β u).1 Q.h‖⁻¹ := ground_of_bound fun u hu => (hC u hu).2
  have hCoordNormCondition : ∀ j, HasExpGrowthOnUpperHalf fun u => ‖Sum.elim (U.x (β u).2.1) (β u).2.2 j‖ := by
    intro j
    obtain ⟨q, hq⟩ := Q.lc j
    refine (((ground_sum (Finset.range (Q.P j).natDegree) _ fun i => eval_ground g1 ((Q.P j).coeff i)).mul
      ((eval_ground g1 q).mul g2 fun _ => by positivity) fun _ => by positivity).add (ground_const 1)).mono fun u hu => ?_
    have s := hS _ (hβ.mem u hu)
    have := norm_root_le3 (Q.P j) q (β u).1 _ (hq ▸ s.1) (s.2.2 j)
    rwa [← hq] at this
  refine ⟨⟨fun u hu => analyticAt_fst.comp (analyticAt_snd.comp (hβ.hAnalytic2 u hu)),
    fun u hu => (hS _ (hβ.mem u hu)).2.1, ?_⟩, fun j => ?_⟩
  · obtain ⟨D, -, hD⟩ := ground_sum Finset.univ _ fun j : m => hCoordNormCondition (.inl j)
    refine ⟨D, fun u hu => le_trans ?_ (hD u hu)⟩
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => Finset.single_le_sum
      (f := fun j => ‖U.x (β u).2.1 j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  · obtain ⟨D, -, hD⟩ := hCoordNormCondition (.inr j)
    exact ⟨D, fun u _ hu => hD u (lt_of_lt_of_le one_pos hu)⟩

theorem nonvanishing_locus_preconnected : NonvanishingLocusConnected := by
  intro κ _ D f ho hc hf u v hu hWitness hs ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
  by_contra hn
  let l : ℂ → κ → ℂ := fun t => x + t • (y - x)
  have la : ∀ t, AnalyticAt ℂ l t := fun t => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have relativeMass : l 0 = x := by simp [l]
  have l1 : l 1 = y := by simp [l]
  have pc : IsPreconnected (l ⁻¹' D) := by
    refine Convex.isPreconnected fun s hs t ht a b ha hb hab => ?_
    have : l (a • s + b • t) = a • l s + b • l t := by
      simp only [l, smul_add, add_smul, smul_assoc]
      rw [add_add_add_comm, ← add_smul, hab, one_smul]
    show l _ ∈ D
    rw [this]
    exact hc hs ht ha hb hab
  have ga : AnalyticOnNhd ℂ (f ∘ l) (l ⁻¹' D) := fun t ht => (hf _ ht).comp (la t)
  have m0 : (0 : ℂ) ∈ l ⁻¹' D := by show l 0 ∈ D; rw [relativeMass]; exact hx.1
  have m1 : (1 : ℂ) ∈ l ⁻¹' D := by show l 1 ∈ D; rw [l1]; exact hy.1
  have off : ∀ t ∈ l ⁻¹' D, f (l t) ≠ 0 → l t ∈ v → (l ⁻¹' u).indicator (f ∘ l) =ᶠ[𝓝 t] 0 := by
    intro t ht h0 htv
    filter_upwards [(la t).continuousAt.eventually (ho.mem_nhds ht), (ga t ht).continuousAt.eventually_ne h0,
      (la t).continuousAt.eventually (hWitness.mem_nhds htv)] with s a b c
    exact Set.indicator_of_notMem (fun k => hn ⟨l s, ⟨a, b⟩, k, c⟩) _
  have reg : ∀ t ∈ l ⁻¹' D, f (l t) ≠ 0 → AnalyticAt ℂ ((l ⁻¹' u).indicator (f ∘ l)) t := by
    intro t ht h0
    rcases hs ⟨ht, h0⟩ with k | k
    · refine (ga t ht).congr (((la t).continuousAt.eventually (hu.mem_nhds k)).mono fun s a => ?_)
      exact (Set.indicator_of_mem (show s ∈ l ⁻¹' u from a) _).symm
    · exact analyticAt_const.congr (off t ht h0 k).symm
  have hIndicatorAnalytic : AnalyticOnNhd ℂ ((l ⁻¹' u).indicator (f ∘ l)) (l ⁻¹' D) := by
    intro t ht
    by_cases h0 : f (l t) = 0
    swap
    · exact reg t ht h0
    rcases (ga t ht).eventually_eq_zero_or_eventually_ne_zero with k | k
    · exact absurd (relativeMass ▸ ga.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc ht k m0 : f x = 0) hx.2
    refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [k, ((la t).continuousAt.eventually (ho.mem_nhds ht)).filter_mono nhdsWithin_le_nhds]
        with s a b using (reg s b a).differentiableAt
    · have e : (l ⁻¹' u).indicator (f ∘ l) t = 0 := Set.indicator_apply_eq_zero.2 fun _ => h0
      rw [ContinuousAt, e]
      refine squeeze_zero_norm (fun s => norm_indicator_le_norm_self _ _) ?_
      have := (ga t ht).continuousAt.norm.tendsto
      rwa [show ‖(f ∘ l) t‖ = 0 from norm_eq_zero.2 h0] at this
  have := hIndicatorAnalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero pc m1
    (off 1 m1 (by rw [l1]; exact hy.2) (by rw [l1]; exact hyv)) m0
  rw [Set.indicator_of_mem (show (0 : ℂ) ∈ l ⁻¹' u by show l 0 ∈ u; rw [relativeMass]; exact hxu)] at this
  exact hx.2 (relativeMass ▸ this : f x = 0)

theorem extended_family_consequence : ChartReindexingImplication := by
  intro n0 _ G m _ U v1 C δ hδ hW hA hI
  let e := Fintype.equivFin (m ⊕ Option (archimedeanSum G × hNLeMul3 G × hNLeMul3 G))
  let X : Point3 G → m ⊕ Option (archimedeanSum G × hNLeMul3 G × hNLeMul3 G) → ℂ := fun v =>
    Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ fun p => C.B p.1 v p.2.1 p.2.2
  have hMemWIff : ∀ v, v ∈ C.W ↔ v ∈ U.Ω ∧ δ v ≠ 0 := fun v => by rw [hW]; rfl
  obtain ⟨x, hx⟩ : ∃ x : Point3 G → Fin _ → ℂ, ∀ v k, x v (e k) = X v k :=
    ⟨fun v k => X v (e.symm k), fun v k => by simp⟩
  have hx1 : ∀ v j, x v (e (.inl j)) = U.x v j := fun v j => hx v _
  have st : ∀ γ ∈ U.Γ, ∀ v ∈ C.W, act5 γ v ∈ C.W := fun γ hγ v hWitness =>
    (hMemWIff _).2 ⟨(U.exists_stabilize_of_monotone γ hγ v (C.sub hWitness)).1, by rw [(hI γ hγ v hWitness).1]; exact ((hMemWIff v).1 hWitness).2⟩
  let U' : Uniform2 G (Fin _) :=
    { Γ := U.Γ
      Ω := C.W
      x := x
      isOpen := C.isOpen
      boundary_condition_of_approx := fun γ hγ v hWitness => U.boundary_condition_of_approx γ hγ v (C.sub hWitness)
      exists_stabilize_of_monotone := fun γ hγ v hWitness => ⟨st γ hγ v hWitness, funext fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx, X, (U.exists_stabilize_of_monotone γ hγ v (C.sub hWitness)).2, (hI γ hγ v hWitness).1, (hI γ hγ v hWitness).2]⟩
      hAnalytic2 := fun v hWitness => AnalyticAt.pi fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx]
        rcases k with j | _ | p
        · exact analyticAt_pi_iff.1 (U.hAnalytic2 v (C.sub hWitness)) j
        · exact (hδ v (C.sub hWitness)).inv ((hMemWIff v).1 hWitness).2
        · exact C.regularB p.1 p.2.1 p.2.2 v hWitness
      theta_tangent_eq_zero_of_proportional := fun v hWitness => ⟨fun p => e (.inl (C.f p)), by simpa only [hx1] using C.chart2 v hWitness⟩
      proper := fun K hK => by
        obtain ⟨K', a1, a2, a3⟩ := U.proper _ (hK.image (f := fun z j => z (e (.inl j))) (by fun_prop))
        obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
        refine ⟨K' ∩ (fun v => M * ‖δ v‖) ⁻¹' Set.Ici 1, fun v hWitness => (hMemWIff v).2 ⟨a1 hWitness.1, fun k => ?_⟩,
          a2.of_isClosed_subset ((continuousOn_const.mul (hδ.continuousOn.mono a1).norm).preimage_isClosed_of_isClosed
            a2.isClosed isClosed_Ici) Set.inter_subset_left, fun v hWitness hk => ?_⟩
        · have : 1 ≤ M * ‖δ v‖ := hWitness.2
          rw [k, norm_zero, mul_zero] at this
          linarith
        · obtain ⟨γ, hγ, b⟩ := a3 v (C.sub hWitness) ⟨_, hk, funext fun j => hx1 v j⟩
          refine ⟨γ, hγ, b, ?_⟩
          show 1 ≤ M * ‖δ (act5 γ v)‖
          have b1 := (norm_le_pi_norm (x v) (e (.inr none))).trans (hM _ hk)
          rw [hx] at b1
          have b2 : ‖δ v‖⁻¹ ≤ M := by simpa [X] using b1
          rw [(hI γ hγ v hWitness).1]
          exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 ((hMemWIff v).1 hWitness).2)).1 b2 }
  have hx2 : ∀ v j, U'.x v (e (.inl j)) = U.x v j := hx1
  let C' : LocalChartModel U' v1 :=
    { baseForm := C.baseForm
      μ := C.μ
      f := fun p => e (.inl (C.f p))
      W := C.W
      B := C.B
      entryAnalytic := fun i j => (C.entryAnalytic i j).mono C.sub
      stab := fun γ hγ v hWitness => C.stab γ hγ v (C.sub hWitness)
      flag := fun v hWitness => C.flag v (C.sub hWitness)
      isOpen := C.isOpen
      mem := C.mem
      sub := subset_rfl
      chart2 := by simpa only [hx2] using C.chart2
      analytic2 := C.analytic2
      ne := C.ne
      regularB := C.regularB
      conn := by simpa only [hx2] using C.conn
      exists_poly_eval_ne_zero := fun k => by
        obtain ⟨k, rfl⟩ := e.surjective k
        simp only [hx2, show ∀ v, U'.x v (e k) = X v k from fun v => hx v k]
        rcases k with j | _ | p
        · exact C.exists_poly_eval_ne_zero j
        · exact (n0 _ _ C.W _).2.2.2.1 δ hA fun v hWitness => ((hMemWIff v).1 hWitness).2
        · exact C.algDomain p.1 p.2.1 p.2.2
      algDomain := by simpa only [hx2] using C.algDomain }
  exact ⟨_, U', C', fun j => e (.inl j), rfl, rfl, rfl, rfl, rfl, rfl, hx1,
    fun k i j => ⟨e (.inr (some (k, i, j))), fun v => (hx v (.inr (some (k, i, j)))).symm⟩⟩

theorem extend_by_inverse_family : LocalizedChartExtension := by
  intro G m κ _ _ U δ ψ hδ hψ hI
  refine ⟨{
    Γ := U.Γ
    Ω := {v ∈ U.Ω | δ v ≠ 0}
    x := fun v => Sum.elim (U.x v) fun o => o.elim (δ v)⁻¹ (ψ v)
    isOpen := hδ.continuousOn.isOpen_inter_preimage U.isOpen isOpen_ne
    boundary_condition_of_approx := fun γ hγ v hWitness => U.boundary_condition_of_approx γ hγ v hWitness.1
    exists_stabilize_of_monotone := fun γ hγ v hWitness => ⟨⟨(U.exists_stabilize_of_monotone γ hγ v hWitness.1).1, by rw [(hI γ hγ v hWitness.1 hWitness.2).1]; exact hWitness.2⟩, by
      simp only [(U.exists_stabilize_of_monotone γ hγ v hWitness.1).2, (hI γ hγ v hWitness.1 hWitness.2).1, (hI γ hγ v hWitness.1 hWitness.2).2]⟩
    hAnalytic2 := fun v hWitness => AnalyticAt.pi ?_
    theta_tangent_eq_zero_of_proportional := fun v hWitness => let ⟨f, hf⟩ := U.theta_tangent_eq_zero_of_proportional v hWitness.1; ⟨fun p => .inl (f p), hf⟩
    proper := fun K hK => ?_ }, rfl, rfl, rfl⟩
  · rintro (j | _ | k)
    · exact analyticAt_pi_iff.1 (U.hAnalytic2 v hWitness.1) j
    · exact (hδ v hWitness.1).inv hWitness.2
    · exact analyticAt_pi_iff.1 (hψ v hWitness) k
  · obtain ⟨K', a1, a2, a3⟩ := U.proper _ (hK.image (f := fun z j => z (.inl j)) (by fun_prop))
    obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
    refine ⟨K' ∩ (fun v => M * ‖δ v‖) ⁻¹' Set.Ici 1, fun v hWitness => ⟨a1 hWitness.1, fun k => ?_⟩,
      a2.of_isClosed_subset ((continuousOn_const.mul (hδ.continuousOn.mono a1).norm).preimage_isClosed_of_isClosed
        a2.isClosed isClosed_Ici) Set.inter_subset_left, fun v hWitness hk => ?_⟩
    · have : 1 ≤ M * ‖δ v‖ := hWitness.2
      rw [k, norm_zero, mul_zero] at this
      linarith
    · obtain ⟨γ, hγ, b⟩ := a3 v hWitness.1 ⟨_, hk, rfl⟩
      refine ⟨γ, hγ, b, ?_⟩
      show 1 ≤ M * ‖δ (act5 γ v)‖
      have b2 : ‖δ v‖⁻¹ ≤ M := by simpa using (norm_le_pi_norm _ (Sum.inr none)).trans (hM _ hk)
      rw [(hI γ hγ v hWitness.1 hWitness.2).1]
      exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.2 hWitness.2)).1 b2

theorem analyticAt_eval3 {E d : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype d] {ξ : E → d → ℂ} {v : E}
    (h : AnalyticAt ℂ ξ v) (R : MvPolynomial d ℂ) : AnalyticAt ℂ (fun y => MvPolynomial.eval (ξ y) R) v :=
  (AnalyticOnNhd.eval_mvPolynomial R _ trivial).comp h

theorem analyticAt_eval_constraint {E d : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype d] {ξ : E → d → ℂ} {φ : E → ℂ}
    {v : E} (h : AnalyticAt ℂ ξ v) (k : AnalyticAt ℂ φ v) (P : Polynomial (MvPolynomial d ℂ)) :
    AnalyticAt ℂ (fun y => polyEvalAt P (ξ y) (φ y)) v := by
  simp only [polyEvalAt, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_eval3 h _).fun_mul (k.fun_pow i)

theorem algebraic_relation_reindex {E d d' : Type} {D : Set E} {ξ : E → d → ℂ} {φ : E → ℂ} (h : isAlgebraicOver D ξ φ) (e : d' ≃ d) :
    isAlgebraicOver D (fun w => ξ w ∘ e) φ := by
  obtain ⟨P, P0, hP⟩ := h
  refine ⟨P.map (MvPolynomial.rename e.symm).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ e.symm.injective)).2 P0, fun w hw => ?_⟩
  rw [← hP w hw, polyEvalAt, polyEvalAt, Polynomial.map_map]
  congr 2
  ext <;> simp

theorem property_reindex {E d d' : Type} {D : Set E} {ξ : E → d → ℂ} (h : isZariskiDenseOn D ξ) (e : d' ≃ d) :
    isZariskiDenseOn D fun w => ξ w ∘ e := fun P hP =>
  MvPolynomial.rename_injective _ e.injective ((h _ fun w hw => by
    rw [MvPolynomial.eval_rename]; exact hP w hw).trans (map_zero _).symm)

theorem eq_zero_of_eventually_eval_zero {d : Type} [Fintype d] {R : MvPolynomial d ℂ} {z : d → ℂ}
    (h : ∀ᶠ y in 𝓝 z, MvPolynomial.eval y R = 0) : R = 0 :=
  MvPolynomial.funext fun y => by
    rw [map_zero]
    exact (AnalyticOnNhd.eval_mvPolynomial R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) h (Set.mem_univ y)

theorem root_of_dvd_pow {d : Type} {P Q : Polynomial (MvPolynomial d ℂ)} {n : ℕ} (h : P ∣ Q ^ n) {w : d → ℂ} {y : ℂ}
    (k : polyEvalAt P w y = 0) : polyEvalAt Q w y = 0 := by
  obtain ⟨c, hc⟩ := h
  have := congrArg (fun R => polyEvalAt R w y) hc
  simp only [polyEvalAt, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul] at this k ⊢
  rw [k, zero_mul] at this
  exact eq_zero_of_pow_eq_zero this

section
variable {G : ℕ} {m : Type} [Fintype m] (U : Uniform2 G m)

theorem analyticAt_coord_family (f : archimedeanSum G → m) {v : Point3 G} (hWitness : v ∈ U.Ω) : AnalyticAt ℂ (fun y p => U.x y (f p)) v :=
  AnalyticAt.pi fun p => analyticAt_pi_iff.1 (U.hAnalytic2 v hWitness) (f p)

theorem exists_local_analytic_inverse (hUniformizationInput : InverseFunctionTheorem2) (f : archimedeanSum G → m) {v : Point3 G} (hWitness : v ∈ U.Ω)
    (hi : Function.Injective (fderiv ℂ (fun y p => U.x y (f p)) v)) : ∃ ψ : Point3 G → Point3 G,
    (∀ᶠ y in 𝓝 v, ψ (fun p => U.x y (f p)) = y) ∧
    ∀ᶠ z in 𝓝 (fun p => U.x v (f p)), AnalyticAt ℂ ψ z ∧ ψ z ∈ U.Ω ∧ (fun p => U.x (ψ z) (f p)) = z := by
  obtain ⟨ψ, a1, a2, a3⟩ := hUniformizationInput _ _ v (analyticAt_coord_family U f hWitness) hi
  refine ⟨ψ, a2, a1.eventually_analyticAt.and (Filter.Eventually.and ?_ a3)⟩
  exact a1.continuousAt.eventually (U.isOpen.mem_nhds (by rw [a2.self_of_nhds]; exact hWitness))
end

theorem zariski_closure_is_submonoid : DefiningPrimeImplication := by
  intro fill hUniformizationInput f2 G m _ U f hc ⟨v1, hv1, hi⟩ hx
  have mem : ∀ R, R ∈ MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω) ↔ ∀ v ∈ U.Ω, MvPolynomial.eval (U.x v) R = 0 :=
    fun R => by simp [MvPolynomial.mem_vanishingIdeal_iff]
  have pr : (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)).IsPrime := by
    refine ⟨(Ideal.ne_top_iff_one _).2 fun k => by simpa using (mem _).1 k v1 hv1, fun {a b} k => ?_⟩
    rw [mem, mem, or_iff_not_imp_left]
    intro ha
    obtain ⟨v, hWitness, h0⟩ : ∃ v ∈ U.Ω, MvPolynomial.eval (U.x v) a ≠ 0 := by simpa using ha
    refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun y => MvPolynomial.eval (U.x y) b) (fun y hy => analyticAt_eval3 (U.hAnalytic2 y hy) b) hc hWitness ?_
    filter_upwards [(analyticAt_eval3 (U.hAnalytic2 v hWitness) a).continuousAt.eventually_ne h0, U.isOpen.mem_nhds hWitness] with y theta_mem_projective_cone y2
    have := (mem _).1 k y y2
    rw [map_mul] at this
    exact (mul_eq_zero.1 this).resolve_left theta_mem_projective_cone
  have sub : U.x '' U.Ω ⊆ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ (U.x '' U.Ω)) :=
    MvPolynomial.zeroLocus_vanishingIdeal_le _
  let e := (Fintype.equivFin (archimedeanSum G)).symm
  refine ⟨_, pr, Set.Subset.antisymm (fun z hz => fill m _ 1 (Fintype.card (archimedeanSum G)) _ pr rfl
    (f2 m _ _ (f ∘ e) pr (property_reindex (ξ := fun z => z ∘ f) (fun R hR => ?_) e)
      fun j => algebraic_relation_reindex (ξ := fun z => z ∘ f) ?_ e).2 (fun y hy _ => ?_) ?_ z hz (by simp)) sub⟩
  · obtain ⟨ψ, -, a⟩ := exists_local_analytic_inverse U hUniformizationInput f hv1 hi
    refine eq_zero_of_eventually_eval_zero (a.mono fun y hy => ?_)
    rw [← hy.2.2]
    exact hR _ (sub ⟨_, hy.2.1, rfl⟩)
  · obtain ⟨P, P0, hP⟩ := hx j
    have ev : ∀ y : m → ℂ, polyEvalAt P (y ∘ f) (y j) = MvPolynomial.eval y
        (P.eval₂ (MvPolynomial.rename f).toRingHom (MvPolynomial.X j)) := fun y => by
      rw [Polynomial.hom_eval₂, polyEvalAt, Polynomial.eval_map, MvPolynomial.eval_X]
      congr 1
      ext <;> simp
    refine ⟨P, P0, fun y hy => ?_⟩
    rw [ev]
    refine (MvPolynomial.mem_zeroLocus_iff.1 hy) _ ((mem _).2 fun v hWitness => ?_)
    rw [← ev]
    exact hP v hWitness
  · obtain ⟨K, a1, a2, a3⟩ := U.proper _ (isCompact_closedBall y 1)
    have cl := (a2.image_of_continuousOn (U.hAnalytic2.continuousOn.mono a1)).isClosed
    refine Set.image_mono a1 (cl.closure_subset_iff.2 ?_
      ((isOpen_ball (x := y) (ε := 1)).inter_closure ⟨mem_ball_self one_pos, hy⟩))
    rintro _ ⟨b, v, hWitness, rfl⟩
    obtain ⟨γ, hγ, k⟩ := a3 v hWitness (ball_subset_closedBall b)
    exact ⟨_, k, (U.exists_stabilize_of_monotone γ hγ v hWitness).2⟩
  · rintro _ ⟨v, hWitness, rfl⟩ -
    let L : (Fin (Fintype.card (archimedeanSum G)) → ℂ) →L[ℂ] Point3 G :=
      ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (e.symm p)
    have hl : ∀ w, HasFDerivAt (fun w => v + L w) L w := fun w => L.hasFDerivAt.const_add v
    obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1
      ((hl 0).continuousAt.eventually (U.isOpen.mem_nhds (by simpa using hWitness)))
    refine ⟨fun w => U.x (v + L w), r, hr, by simp, fun w hw =>
      ((U.hAnalytic2 _ (hb w hw)).differentiableAt.comp w (hl w).differentiableAt).differentiableWithinAt, ?_,
      fun w hw => ⟨_, hb w hw, rfl⟩⟩
    have d1 := (U.hAnalytic2 v hWitness).differentiableAt.hasFDerivAt
    have d2 : HasFDerivAt (fun w => U.x (v + L w)) ((fderiv ℂ U.x v).comp L) 0 :=
      HasFDerivAt.comp (g := U.x) 0 (by simpa using d1) (hl 0)
    obtain ⟨f', one_le_I_two⟩ := U.theta_tangent_eq_zero_of_proportional v hWitness
    have d3 := ((ContinuousLinearMap.pi fun p => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : m => ℂ)
      (f' p)).hasFDerivAt.comp v d1).fderiv
    rw [show fderiv ℂ (fun y p => U.x y (f' p)) v = _ from d3] at one_le_I_two
    rw [d2.fderiv]
    intro a b k
    have k1_2 : fderiv ℂ U.x v (L a) = fderiv ℂ U.x v (L b) := k
    have hLImagesEq : L a = L b := one_le_I_two (by simp only [ContinuousLinearMap.comp_apply, k1_2])
    funext i
    simpa [L] using congrFun hLImagesEq (e i)

theorem algebraic_of_invariant_analytic : AlgebraicDependenceImplication := by
  intro hUniformization hAnalyticInput hUniformizationInput c1 f1 f2 hSigmaConstruction hRootsInput hHeightInput G m _ U P f hFunctionInput hc
  have part : ∀ j, isAlgebraicOver U.Ω (fun v p => U.x v (f p)) fun v => U.x v j := by
    intro j
    rcases U.Ω.eq_empty_or_nonempty with h0 | h0
    · exact ⟨1, one_ne_zero, by simp [h0]⟩
    obtain ⟨s, s1, s2⟩ := (hUniformization _ m (MvPolynomial.zeroLocus ℂ P) id).1 (hFunctionInput.2 ▸ h0.image _)
    let i : Fin s.card → m := fun a => (s.equivFin.symm a).1
    have t1 : isZariskiDenseOn (MvPolynomial.zeroLocus ℂ P) fun z => z ∘ i := property_reindex s1 s.equivFin.symm
    have t2 : ∀ j, isAlgebraicOver (MvPolynomial.zeroLocus ℂ P) (fun z => z ∘ i) fun z => z j := fun j =>
      algebraic_relation_reindex (s2 j) s.equivFin.symm
    choose R hRPos6 hR using t2
    obtain ⟨Q, hQ⟩ := hAnalyticInput _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [hRPos6 j, j.elim])
    have hCoordinateEvalZero : ∀ z ∈ MvPolynomial.zeroLocus ℂ P, ∀ j, polyEvalAt (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j =>
      let ⟨_, _, k⟩ := hQ (.inl j)
      root_of_dvd_pow k (hR j z hz)
    obtain ⟨indexSet, σ, b1, b2⟩ := hSigmaConstruction G m _ U Q _ i (by
      simp only [MvPolynomial.zeroLocus, Set.setOf_forall]
      exact isClosed_iInter fun p => isClosed_iInter fun _ =>
        isClosed_eq (MvPolynomial.continuous_eval p) continuous_const) hFunctionInput.2.subset hCoordinateEvalZero fun w hw => by
      obtain ⟨z, hOneLeZ2, hZSpec⟩ := f1 m _ _ i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩
        t1 hCoordinateEvalZero w hw
      exact ⟨z, MvPolynomial.zeroLocus_anti_mono (MvPolynomial.le_vanishingIdeal_zeroLocus P) hOneLeZ2, hZSpec⟩
    have le : s.card ≤ Fintype.card (archimedeanSum G) := by
      have d1 : HasFDerivAt (Prod.fst ∘ σ) (fderiv ℂ (Prod.fst ∘ σ) indexSet) indexSet :=
        (analyticAt_fst.comp b1).differentiableAt.hasFDerivAt
      have d2 := (AnalyticAt.pi fun a => analyticAt_pi_iff.1 (U.hAnalytic2 _ b2.self_of_nhds.1.2.1) (i a)
        ).differentiableAt.hasFDerivAt
      have d3 := (HasFDerivAt.comp (g := fun y a => U.x y (i a)) (f := Prod.fst ∘ σ) indexSet d2 d1).unique
        ((hasFDerivAt_id indexSet).congr_of_eventuallyEq (b2.mono fun w hw => hw.2.2))
      have one_le_I_two : Function.Injective (fderiv ℂ (Prod.fst ∘ σ) indexSet) := fun a b k => by
        have e1 := congrArg (fun L => L a) d3
        have e2 := congrArg (fun L => L b) d3
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1 e2
        rw [← e1, ← e2]
        exact congrArg _ k
      simpa using LinearMap.finrank_le_finrank_of_injective (f := (fderiv ℂ (Prod.fst ∘ σ) indexSet).toLinearMap) one_le_I_two
    obtain ⟨k⟩ : Nonempty (Fin (s.card + 1) ↪ Option (archimedeanSum G)) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_option]; omega)
    obtain ⟨T, ten_pow_eight_le_T, hT⟩ := (f2 m _ P i hFunctionInput.1 t1 fun j => ⟨R j, hRPos6 j, hR j⟩).2
      fun a => MvPolynomial.X ((k a).elim j f)
    refine ⟨MvPolynomial.optionEquivLeft ℂ _ (MvPolynomial.rename k T), fun e => ten_pow_eight_le_T
      (MvPolynomial.rename_injective _ k.injective (((map_eq_zero_iff _ (AlgEquiv.injective _)).1 e).trans
        (map_zero _).symm)), fun v hWitness => ?_⟩
    have hOneLeZ2 := (MvPolynomial.mem_zeroLocus_iff.1 (hFunctionInput.2.superset ⟨v, hWitness, rfl⟩)) _ hT
    rw [polyEvalAt, ← MvPolynomial.optionEquivLeft_elim_eval, MvPolynomial.eval_rename, ← hOneLeZ2,
      MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_eq_eval]
    congr 2
    funext a
    rcases h : k a with _ | p <;> simp [h]
  refine ⟨part, fun v1 hv1 hi φ hφ hinv ht => ?_⟩
  choose R hRPos6 hR using part
  obtain ⟨Q, hQ⟩ := hAnalyticInput _ (m ⊕ Empty) (Sum.elim R Empty.elim) (by rintro (j | j); exacts [hRPos6 j, j.elim])
  have hPointwiseOnSet : ∀ p ∈ exists_two_coordinate_family U Q, MatchedBasic U Q p.1 p.2 := fun p ⟨σ, _, a, b⟩ => a ▸ b.self_of_nhds
  obtain ⟨T, ten_pow_eight_le_T, hT⟩ := hHeightInput G _ Empty Q.h _ U.Γ (c1 G m _ Empty U Q) (fun p => φ p.2.1)
    (fun p hp => AnalyticAt.comp (g := φ) (f := fun p : ParameterFiberPair G (archimedeanSum G) Empty => p.2.1) (hφ _ (hPointwiseOnSet p hp).2.1)
      (analyticAt_fst.comp analyticAt_snd))
    (fun γ hγ p hp => hinv γ hγ _ (hPointwiseOnSet p hp).2.1) fun β hβ => ht _ (hRootsInput G m _ Empty U Q _ β hPointwiseOnSet hβ).1
  refine ⟨Polynomial.C Q.h * T, mul_ne_zero (Polynomial.C_ne_zero.2 Q.ne) ten_pow_eight_le_T,
    AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (f := fun v => polyEvalAt (Polynomial.C Q.h * T) (fun p => U.x v (f p)) (φ v))
      (fun v hWitness => analyticAt_eval_constraint (analyticAt_coord_family U f hWitness) (hφ v hWitness) _) hc hv1 ?_⟩
  obtain ⟨ψ, a1, a2⟩ := exists_local_analytic_inverse U hUniformizationInput f hv1 hi
  filter_upwards [a1, (analyticAt_coord_family U f hv1).continuousAt.eventually a2.eventually_nhds] with v b1 b2
  simp only [polyEvalAt, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Pi.zero_apply,
    mul_eq_zero, or_iff_not_imp_left]
  intro h0
  refine hT (fun p => U.x v (f p), v, Empty.elim) ⟨fun w => (ψ w, Empty.elim),
    b2.self_of_nhds.1.prod analyticAt_const, by simp only [b1], ?_⟩
  filter_upwards [b2, (MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne h0] with w c1 c2
  refine ⟨c2, c1.2.1, ?_⟩
  rintro (j | j)
  · obtain ⟨_, _, k⟩ := hQ (.inl j)
    have := hR j _ c1.2.1
    simp only [c1.2.2] at this
    exact root_of_dvd_pow k this
  · exact j.elim

end MixedShimura2.AnalyticUniformization.P
