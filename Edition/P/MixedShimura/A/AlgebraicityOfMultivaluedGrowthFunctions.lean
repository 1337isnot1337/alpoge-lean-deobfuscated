/- Reading edition
Shows locally finite analytic branch families of moderate growth satisfy a nonzero
polynomial relation, refines branches to distinct ones, and proves sublinearly growing
multivalued functions share a common constant value.
-/

import P.MixedShimura.P.PolynomialGrowthAlgebraicityViaPaths

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.AnalyticUniformization.P
open Complex Filter Topology Metric Asymptotics Bornology

theorem frequently_forall_finset {X ι : Type} [TopologicalSpace X] {O : Set X} (hO : IsOpen O) (s : Finset ι) (P : ι → X → Prop)
    (h : ∀ i ∈ s, ∀ x ∈ O, (P i x → ∀ᶠ y in 𝓝 x, P i y) ∧ ∃ᶠ y in 𝓝 x, P i y) :
    ∀ x ∈ O, ∃ᶠ y in 𝓝 x, ∀ i ∈ s, P i y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun x _ => Frequently.of_forall (by simp)
  | insert i s _ ih =>
    intro x hx
    have hi := h i (Finset.mem_insert_self i s)
    refine frequently_frequently_nhds.1 (((hi x hx).2.and_eventually (hO.mem_nhds hx)).mono fun y hy => ?_)
    refine ((ih (fun j hj => h j (Finset.mem_insert_of_mem hj)) y hy.2).and_eventually
      ((hi y hy.2).1 hy.1)).mono fun z hz => ?_
    simpa using ⟨hz.2, hz.1⟩

variable {d : Type} [Fintype d]

theorem distinct_branches_refine (V : (d → ℂ) → Set ℂ) (w : d → ℂ) (r : ℝ) (𝓕 : Set ((d → ℂ) → ℂ)) (hf : 𝓕.Finite)
    (ha : ∀ φ ∈ 𝓕, AnalyticOnNhd ℂ φ (ball w r)) (hV : ∀ x ∈ ball w r, V x = (fun φ => φ x) '' 𝓕) :
    ∃ T : Finset ((d → ℂ) → ℂ), (∀ φ ∈ T, AnalyticOnNhd ℂ φ (ball w r)) ∧
      (∀ x ∈ ball w r, V x = (fun φ => φ x) '' (T : Set ((d → ℂ) → ℂ))) ∧
      ∀ φ ∈ T, ∀ ψ ∈ T, φ ≠ ψ → ∀ x ∈ ball w r, ∃ᶠ y in 𝓝 x, φ y ≠ ψ y := by
  classical
  have h1 : ∀ φ ∈ hf.toFinset.image fun φ => (ball w r).indicator φ, AnalyticOnNhd ℂ φ (ball w r) := by
    intro φ hφ
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.1 hφ
    exact (ha ψ (hf.mem_toFinset.1 hψ)).congr isOpen_ball fun y hy => (Set.indicator_of_mem hy ψ).symm
  refine ⟨_, h1, fun x hx => ?_, fun φ hφ ψ hψ hEq x hx => ?_⟩
  · rw [hV x hx, Finset.coe_image, Set.image_image, hf.coe_toFinset]
    simp only [Set.indicator_of_mem hx]
  · by_contra hc
    have h2 := (h1 φ hφ).eqOn_of_preconnected_of_eventuallyEq (h1 ψ hψ) (convex_ball w r).isPreconnected hx
      (by simpa [EventuallyEq] using hc)
    obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 hφ
    obtain ⟨ψ, -, rfl⟩ := Finset.mem_image.1 hψ
    apply hEq
    funext y
    by_cases hy : y ∈ ball w r
    · exact h2 hy
    · simp [Set.indicator_of_notMem hy]

theorem multivalued_algebraic_of_growth (h : MvPolynomial d ℂ) (V : (d → ℂ) → Set ℂ) (hU : IsConnected {w | MvPolynomial.eval w h ≠ 0})
    (hl : ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ r > 0, ∃ 𝓕 : Set ((d → ℂ) → ℂ), 𝓕.Finite ∧
      (∀ φ ∈ 𝓕, AnalyticOnNhd ℂ φ (ball w r)) ∧ ∀ x ∈ ball w r, V x = (fun φ => φ x) '' 𝓕)
    (hg : ∀ a, ShiftChainCondition h a → ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ∀ v ∈ V (a u),
      ‖v‖ ≤ C * Real.exp (C * u.im)) :
    ∃ P : Polynomial (MvPolynomial d ℂ), P ≠ 0 ∧ ∀ w, MvPolynomial.eval w h ≠ 0 → ∀ v ∈ V w,
      (P.map (MvPolynomial.eval w)).eval v = 0 := by
  classical
  have hUo : IsOpen {w | MvPolynomial.eval w h ≠ 0} := isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
  have : ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ r > 0, ∃ T : Finset ((d → ℂ) → ℂ),
      (∀ φ ∈ T, AnalyticOnNhd ℂ φ (ball w r)) ∧ (∀ x ∈ ball w r, V x = (fun φ => φ x) '' (T : Set ((d → ℂ) → ℂ))) ∧
      ∀ φ ∈ T, ∀ ψ ∈ T, φ ≠ ψ → ∀ x ∈ ball w r, ∃ᶠ y in 𝓝 x, φ y ≠ ψ y := fun w hw => by
    obtain ⟨r, hr, 𝓕, a1, a2, a3⟩ := hl w hw
    exact ⟨r, hr, distinct_branches_refine V w r 𝓕 a1 a2 a3⟩
  choose! r hr T t1 t2 hEstimate13 using this
  have hLocalUniq : ∀ w, MvPolynomial.eval w h ≠ 0 → ∀ (Y : ℂ), ∀ x ∈ ball w (r w),
      AnalyticAt ℂ (fun y => ∏ φ ∈ T w, (Y - φ y)) x := fun w hw Y x hx =>
    Finset.analyticAt_fun_prod _ fun φ hφ => analyticAt_const.sub (t1 w hw φ hφ x hx)
  have cmp : ∀ w, MvPolynomial.eval w h ≠ 0 → ∀ x ∈ ball w (r w), MvPolynomial.eval x h ≠ 0 →
      (T x).card = (T w).card ∧ ∀ Y, ∏ φ ∈ T x, (Y - φ x) = ∏ φ ∈ T w, (Y - φ x) := by
    intro w hw x hx hx'
    have hxx := mem_ball_self (x := x) (hr x hx')
    have ho : IsOpen (ball w (r w) ∩ ball x (r x)) := isOpen_ball.inter isOpen_ball
    have fr := (frequently_forall_finset ho ((T w).offDiag ∪ (T x).offDiag) (fun p y => p.1 y ≠ p.2 y) (fun p hp y hy => by
      rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨b1, b2, hNe⟩ := Finset.mem_offDiag.1 hp
      · exact ⟨fun e => ((t1 w hw _ b1 y hy.1).continuousAt.ne_iff_eventually_ne
          (t1 w hw _ b2 y hy.1).continuousAt).1 e, hEstimate13 w hw _ b1 _ b2 hNe y hy.1⟩
      · exact ⟨fun e => ((t1 x hx' _ b1 y hy.2).continuousAt.ne_iff_eventually_ne
          (t1 x hx' _ b2 y hy.2).continuousAt).1 e, hEstimate13 x hx' _ b1 _ b2 hNe y hy.2⟩) x ⟨hx, hxx⟩).and_eventually
      (ho.mem_nhds ⟨hx, hxx⟩)
    have exists_inverse_frame_pair : ∃ᶠ y in 𝓝 x, (T x).card = (T w).card ∧ ∀ Y, ∏ φ ∈ T x, (Y - φ y) = ∏ φ ∈ T w, (Y - φ y) := by
      refine fr.mono fun y hy => ?_
      have hInjOnW : Set.InjOn (fun φ : (d → ℂ) → ℂ => φ y) (T w) := fun φ a ψ b e => by
        by_contra c
        exact hy.1 (φ, ψ) (Finset.mem_union_left _ (Finset.mem_offDiag.2 ⟨a, b, c⟩)) e
      have hInjOnX : Set.InjOn (fun φ : (d → ℂ) → ℂ => φ y) (T x) := fun φ a ψ b e => by
        by_contra c
        exact hy.1 (φ, ψ) (Finset.mem_union_right _ (Finset.mem_offDiag.2 ⟨a, b, c⟩)) e
      have e : (T x).image (fun φ => φ y) = (T w).image fun φ => φ y := by
        rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_image, ← t2 x hx' y hy.2.2, ← t2 w hw y hy.2.1]
      refine ⟨by rw [← Finset.card_image_of_injOn hInjOnW, ← Finset.card_image_of_injOn hInjOnX, e], fun Y => ?_⟩
      rw [← Finset.prod_image (f := fun v => Y - v) hInjOnW, ← Finset.prod_image (f := fun v => Y - v) hInjOnX, e]
    exact ⟨exists_inverse_frame_pair.exists.choose_spec.1, fun Y => tendsto_nhds_unique_of_frequently_eq
      (hLocalUniq x hx' Y x hxx).continuousAt (hLocalUniq w hw Y x hx).continuousAt (exists_inverse_frame_pair.mono fun y hy => hy.2 Y)⟩
  have hEventuallyNe : ∀ w, MvPolynomial.eval w h ≠ 0 → ∀ᶠ x in 𝓝 w,
      (T x).card = (T w).card ∧ ∀ Y, ∏ φ ∈ T x, (Y - φ x) = ∏ φ ∈ T w, (Y - φ x) := fun w hw => by
    filter_upwards [ball_mem_nhds w (hr w hw), hUo.mem_nhds hw] with x a b using cmp w hw x a b
  obtain ⟨w₀, hw₀⟩ := hU.nonempty
  have hn : ∀ w, MvPolynomial.eval w h ≠ 0 → (T w).card = (T w₀).card := fun w hw =>
    hU.isPreconnected.constant (f := fun w => (T w).card) (fun x hx => (ContinuousAt.congr continuousAt_const
      ((hEventuallyNe x hx).mono fun y hy => hy.1.symm)).continuousWithinAt) hw hw₀
  generalize (T w₀).card = n at hn
  have hV : ∀ w, MvPolynomial.eval w h ≠ 0 → V w = (fun φ => φ w) '' (T w : Set ((d → ℂ) → ℂ)) := fun w hw =>
    t2 w hw w (mem_ball_self (hr w hw))
  have rat : ∀ Y : ℂ, ∃ (N : ℕ) (P : MvPolynomial d ℂ), ∀ w, MvPolynomial.eval w h ≠ 0 →
      MvPolynomial.eval w h ^ N * ∏ φ ∈ T w, (Y - φ w) = MvPolynomial.eval w P := by
    intro Y
    refine exists_polynomial_clearing h (fun w => ∏ φ ∈ T w, (Y - φ w)) hU (fun w hw => (hLocalUniq w hw Y w (mem_ball_self (hr w hw))).congr
      ((hEventuallyNe w hw).mono fun y hy => (hy.2 Y).symm)) fun a ha => ?_
    obtain ⟨C, hC⟩ := hg a ha
    refine ⟨(‖Y‖ + |C|) ^ n + n * |C|, fun u u1 hLeMul3 => ?_⟩
    have hu := ha.2.1 u (show 0 < u.im by linarith)
    have x1 : 1 ≤ Real.exp (|C| * u.im) := Real.one_le_exp (by positivity)
    have p1 : 0 ≤ (‖Y‖ + |C|) ^ n := by positivity
    have p2 : 0 ≤ n * |C| := by positivity
    calc ‖∏ φ ∈ T (a u), (Y - φ (a u))‖ ≤ ∏ _φ ∈ T (a u), (‖Y‖ + |C|) * Real.exp (|C| * u.im) := by
          rw [norm_prod]
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun φ hφ => (norm_sub_le _ _).trans ?_
          have b1 := (hC u u1 hLeMul3 _ (by rw [hV _ hu]; exact ⟨φ, hφ, rfl⟩)).trans
            (mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C)
              (by linarith))) (Real.exp_pos _).le (abs_nonneg C))
          nlinarith [norm_nonneg Y]
      _ = (‖Y‖ + |C|) ^ n * Real.exp (n * |C| * u.im) := by
          rw [Finset.prod_const, hn _ hu, mul_pow, ← Real.exp_nat_mul, mul_assoc]
      _ ≤ _ := mul_le_mul (by linarith) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le (by linarith)
  choose N P hP using rat
  let s := Finset.range (n + 1)
  let M := s.sup fun j => N j
  have key : ∀ w, MvPolynomial.eval w h ≠ 0 →
      (∑ j ∈ s, Polynomial.C (h ^ (M - N j) * P j) *
        (Lagrange.basis s (Nat.cast : ℕ → ℂ) j).map MvPolynomial.C).map (MvPolynomial.eval w) =
      Polynomial.C (MvPolynomial.eval w h ^ M) * ∏ φ ∈ T w, (Polynomial.X - Polynomial.C (φ w)) := by
    intro w hw
    have e := Lagrange.eq_interpolate (s := s) (v := (Nat.cast : ℕ → ℂ))
      (f := ∏ φ ∈ T w, (Polynomial.X - Polynomial.C (φ w))) Nat.cast_injective.injOn (by
        rw [Polynomial.degree_prod]
        simp only [Polynomial.degree_X_sub_C, Finset.sum_const, hn w hw, s, Finset.card_range, nsmul_eq_mul,
          mul_one]
        exact_mod_cast Nat.lt_succ_self n)
    rw [e, Lagrange.interpolate_apply, Finset.mul_sum, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have e1 : (MvPolynomial.eval w).comp MvPolynomial.C = RingHom.id ℂ := by ext a; simp
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, e1, Polynomial.map_id, ← mul_assoc,
      ← Polynomial.C_mul, map_mul (MvPolynomial.eval w), ← hP j w hw, map_pow, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Finset.le_sup (f := fun j : ℕ => N j) hj)]
    simp [Polynomial.eval_prod, M]
  refine ⟨_, fun e => ?_, fun w hw v hvMem => by
    rw [key w hw]
    rw [hV w hw] at hvMem
    obtain ⟨φ, hφ, rfl⟩ := hvMem
    rw [Polynomial.eval_mul, Polynomial.eval_prod, Finset.prod_eq_zero hφ (by simp), mul_zero]⟩
  have := key w₀ hw₀
  rw [e, Polynomial.map_zero] at this
  exact mul_ne_zero (Polynomial.C_ne_zero.2 (pow_ne_zero _ hw₀))
    (Polynomial.monic_prod_X_sub_C _ _).ne_zero this.symm

theorem eventually_log_bound_punctured (g : ℂ → ℝ) (k : ℝ)
    (h : ∀ ε > 0, ∃ Y : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → Y ≤ u.im → g (E u) ≤ ε * u.im) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s : ℂ in 𝓝[≠] 0, g s ≤ ε * (-Real.log ‖s‖ + k) := by
  obtain ⟨Y, hY⟩ := h ε hε
  refine (deep (max Y |k|)).mono ?_
  rintro _ ⟨u, rfl, a1, a2, a3⟩
  refine (hY u a1 ((le_max_left _ _).trans a2)).trans (mul_le_mul_of_nonneg_left ?_ hε.le)
  linarith [(le_max_right _ _).trans a2, neg_abs_le k, abs_nonneg k]

theorem constant_value_of_sublinear_growth (L : (ℂ → ℝ) → ℂ → ℝ)
    (k2 : ∀ (S : Finset ℂ) (ψ : ℂ → ℝ), (∀ t0, t0 ∉ S → ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
      (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ L f t ∧ f t ≤ ψ t) ∧
      ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = ψ t) →
      (∀ a ∈ S, ∀ ε > 0, ∀ᶠ t in 𝓝[≠] a, ψ t ≤ ε * -Real.log ‖t - a‖) →
      (∀ ε > 0, ∀ᶠ t in cobounded ℂ, ψ t ≤ ε * Real.log ‖t‖) → ∀ t, t ∉ S → ∀ t', t' ∉ S → ψ t = ψ t')
    (h : MvPolynomial d ℂ) (V : (d → ℂ) → Set ℝ)
    (hl : ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ r > 0, ∃ 𝓕 : Set ((d → ℂ) → ℝ), 𝓕.Finite ∧ 𝓕.Nonempty ∧
      (∀ φ ∈ 𝓕, ∀ (x z : d → ℂ) (t : ℂ), x + t • z ∈ ball w r →
        AnalyticAt ℝ (fun s : ℂ => φ (x + s • z)) t ∧ 0 ≤ L (fun s : ℂ => φ (x + s • z)) t) ∧
      ∀ x ∈ ball w r, V x = (fun φ => φ x) '' 𝓕)
    (hg : ∀ a, ShiftChainCondition h a → ∀ ε > 0, ∃ Y : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → Y ≤ u.im → ∀ v ∈ V (a u), v ≤ ε * u.im)
    (w : d → ℂ) (hw : MvPolynomial.eval w h ≠ 0) : ∃ c, ∀ x, MvPolynomial.eval x h ≠ 0 → c ∈ V x := by
  classical
  have mem : ∀ x, MvPolynomial.eval x h ≠ 0 → sSup (V x) ∈ V x := fun x hx => by
    obtain ⟨r, hr, 𝓕, a1, a2, -, a3⟩ := hl x hx
    rw [a3 x (mem_ball_self hr)]
    exact (a2.image _).csSup_mem (a1.image _)
  have hg' : ∀ a, ShiftChainCondition h a → ∀ ε > 0, ∃ Y : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → Y ≤ u.im → sSup (V (a u)) ≤ ε * u.im := by
    intro a ha ε hε
    obtain ⟨Y, hY⟩ := hg a ha ε hε
    exact ⟨max Y 1, fun u u1 hLeMul3 => hY u u1 ((le_max_left _ _).trans hLeMul3) _
      (mem _ (ha.2.1 u (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hLeMul3))))⟩
  refine ⟨sSup (V w), fun x hx => ?_⟩
  obtain ⟨p, hp⟩ := eval_line_is_polynomial h w (x - w)
  have p0 : p ≠ 0 := fun e => hw (by simpa [e] using (hp 0).symm)
  have hS : ∀ t, t ∉ p.roots.toFinset ↔ MvPolynomial.eval (w + t • (x - w)) h ≠ 0 := fun t => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots p0, Polynomial.IsRoot.def, hp]
  have := k2 p.roots.toFinset (fun t => sSup (V (w + t • (x - w)))) (fun t0 ht0Mem => ?_) (fun a _ ε hε => ?_)
    (fun ε hε => ?_) 0 ((hS 0).2 (by simpa using hw)) 1 ((hS 1).2 (by simpa using hx))
  · simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at this
    rw [this]
    exact mem x hx
  · obtain ⟨r, hr, 𝓕, a1, a2, a3, hFSpec⟩ := hl _ ((hS t0).1 ht0Mem)
    have hc : ContinuousAt (fun t : ℂ => w + t • (x - w)) t0 := by fun_prop
    obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hc.eventually (ball_mem_nhds _ hr))
    refine ⟨ρ, hρ, (fun φ s => φ (w + s • (x - w))) '' 𝓕, a1.image _, ?_, fun t ht => ?_⟩
    · rintro _ ⟨φ, hφ, rfl⟩ t ht
      refine ⟨(a3 φ hφ _ _ _ (hb t ht)).1, (a3 φ hφ _ _ _ (hb t ht)).2, ?_⟩
      simp only [hFSpec _ (hb t ht)]
      exact le_csSup (a1.image _).bddAbove ⟨φ, hφ, rfl⟩
    · obtain ⟨φ, hφ, e⟩ := (a2.image fun φ => φ (w + t • (x - w))).csSup_mem (a1.image _)
      exact ⟨_, ⟨φ, hφ, rfl⟩, by simp only [hFSpec _ (hb t ht)]; exact e⟩
  · obtain ⟨ρ, hρ, ht⟩ := exists_radius_shift_chain h w (x - w) hw a
    have h0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    filter_upwards [(tendsto_affine_punctured a hρ).eventually (eventually_log_bound_punctured (fun s => sSup (V (w + (a + ρ * s) • (x - w))))
      (-Real.log ρ) (hg' _ ht) ε hε), eventually_mem_nhdsWithin] with t b1 b2
    rw [mul_div_cancel₀ _ h0, add_sub_cancel, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hρ,
      Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 b2)) hρ.ne'] at b1
    exact b1.trans_eq (by ring)
  · obtain ⟨R, hR, ht⟩ := growth_path_near_infinity h w (x - w) hw
    have h0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    filter_upwards [(tendsto_inv_scale_cobounded hR).eventually (eventually_log_bound_punctured (fun s => sSup (V (w + (R * s⁻¹) • (x - w))))
      (Real.log R) (hg' _ ht) ε hε), eventually_ne_cobounded (0 : ℂ)] with t b1 b2
    rw [mul_inv, inv_inv, mul_inv_cancel_left₀ h0, norm_mul, norm_inv, norm_real, Real.norm_eq_abs,
      abs_of_pos hR, Real.log_mul hR.ne' (inv_ne_zero (norm_ne_zero_iff.2 b2)), Real.log_inv] at b1
    exact b1.trans_eq (by ring)

end MixedShimura2.AnalyticUniformization.P
