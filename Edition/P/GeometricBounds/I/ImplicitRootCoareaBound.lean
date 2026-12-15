/- Reading edition
Uses smoothness of bivariate polynomial evaluation and the implicit function theorem to
parametrize simple roots locally, then bounds a weighted integral over roots by the degree
times ∫ h.
-/

import P.GeometricBounds.C.CurveArithmeticStatementsAndAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace root_coarea_integral_bound

open scoped Topology

lemma eval_eval_eq_sum_range (p : ℂ[X][X]) {N : ℕ} (hN : p.natDegree < N) (x y : ℂ) :
    p.evalEval x y = ∑ i ∈ Finset.range N, (p.coeff i).eval x * y ^ i := by
  rw [Polynomial.evalEval, eval_eq_sum_range' hN, eval_finsetSum]
  simp

lemma eval_eval_eq_eval_map6 (p : ℂ[X][X]) (x y : ℂ) :
    p.evalEval x y = (p.map (evalRingHom x)).eval y := by
  rw [eval_map, eval₂_evalRingHom]

lemma contDiff_evalEval (p : ℂ[X][X]) (n : WithTop ℕ∞) :
    ContDiff ℂ n (fun v : ℂ × ℂ => p.evalEval v.1 v.2) := by
  have e : (fun v : ℂ × ℂ => p.evalEval v.1 v.2) =
      fun v => ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).eval v.1 * v.2 ^ i := by
    funext v
    exact eval_eval_eq_sum_range p (Nat.lt_succ_self _) v.1 v.2
  rw [e]
  refine ContDiff.sum fun i _ => ?_
  have hc : ContDiff ℂ n fun x : ℂ => (p.coeff i).eval x := by
    simpa [coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℂ) (p.coeff i) n
  exact (hc.comp contDiff_fst).mul (contDiff_snd.pow i)

lemma has_deriv_at_eval_eval_right (p : ℂ[X][X]) (x y : ℂ) :
    HasDerivAt (fun T => p.evalEval x T) ((derivative p).evalEval x y) y := by
  simp_rw [eval_eval_eq_eval_map6, ← derivative_map]
  exact (p.map (evalRingHom x)).hasDerivAt y

lemma hasDerivAt_evalEval_first (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (x y : ℂ) :
    HasDerivAt (fun z => Φ.evalEval z y) (Ψ.evalEval x y) x := by
  have hDegLt : Φ.natDegree < Φ.natDegree + 1 := Nat.lt_succ_self _
  have hPsiDegreeLt : Ψ.natDegree < Φ.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_)
    rw [hΨ, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hm), derivative_zero]
  have key : eval (C y) Ψ = derivative (eval (C y) Φ) := by
    rw [eval_eq_sum_range' hPsiDegreeLt, eval_eq_sum_range' hDegLt, derivative_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΨ, ← C_pow, derivative_mul, derivative_C, mul_zero, add_zero]
  show HasDerivAt (fun z => eval z (eval (C y) Φ)) (eval x (eval (C y) Ψ)) x
  rw [key]
  exact (eval (C y) Φ).hasDerivAt x

lemma fderiv_eval_eval_apply (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i))
    (z T a b : ℂ) :
    fderiv ℂ (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) (z, T) (a, b) =
      a * Ψ.evalEval z T + b * (derivative Φ).evalEval z T := by
  set L := fderiv ℂ (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) (z, T)
  have hF : HasFDerivAt (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) L (z, T) :=
    ((contDiff_evalEval Φ 1).differentiable one_ne_zero _).hasFDerivAt
  have h1 : L (1, 0) = Ψ.evalEval z T := by
    have := hF.comp_hasDerivAt z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z T))
    exact this.unique (hasDerivAt_evalEval_first Φ Ψ hΨ z T)
  have h2 : L (0, 1) = (derivative Φ).evalEval z T := by
    have := hF.comp_hasDerivAt T ((hasDerivAt_const T z).prodMk (hasDerivAt_id' T))
    exact this.unique (has_deriv_at_eval_eval_right Φ z T)
  have e : ((a, b) : ℂ × ℂ) = a • ((1 : ℂ), (0 : ℂ)) + b • ((0 : ℂ), (1 : ℂ)) := by simp
  rw [e, map_add, map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul]

lemma fderiv_second_isInvertible (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (z T : ℂ)
    (hb : (derivative Φ).evalEval z T ≠ 0) :
    (fderiv ℂ (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) (z, T) ∘L
      ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hb), ?_⟩
  refine ContinuousLinearMap.ext_ring ?_
  simp [fderiv_eval_eval_apply Φ Ψ hΨ]

def Good (Φ Ψ : ℂ[X][X]) (V : Set ℂ) (g : ℂ → ℂ) (z : ℂ) : Prop :=
  g z ∈ V ∧ Φ.evalEval z (g z) = 0 ∧ (∀ T ∈ V, Φ.evalEval z T = 0 → T = g z) ∧
    (derivative Φ).evalEval z (g z) ≠ 0 ∧ Ψ.evalEval z (g z) ≠ 0 ∧
      HasDerivAt g (-(Ψ.evalEval z (g z)) / (derivative Φ).evalEval z (g z)) z

lemma exists_local_implicit_root (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (z₀ T₀ : ℂ)
    (h0 : Φ.evalEval z₀ T₀ = 0) (ha : (derivative Φ).evalEval z₀ T₀ ≠ 0)
    (hb : Ψ.evalEval z₀ T₀ ≠ 0) :
    ∃ U V : Set ℂ, ∃ g : ℂ → ℂ, IsOpen U ∧ IsOpen V ∧ z₀ ∈ U ∧ T₀ ∈ V ∧
      U ⊆ Metric.ball z₀ 1 ∧ Measurable g ∧ ∀ z ∈ U, Good Φ Ψ V g z := by
  classical
  set f : ℂ × ℂ → ℂ := fun v => Φ.evalEval v.1 v.2 with hfDef
  have cdf : ContDiffAt ℂ 1 f (z₀, T₀) := (contDiff_evalEval Φ 1).contDiffAt
  have hOneNe : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have if₂ := fderiv_second_isInvertible Φ Ψ hΨ z₀ T₀ ha
  set ψ := cdf.implicitFunction hOneNe if₂ with hPsiDef
  have hfu : f (z₀, T₀) = 0 := h0
  have hImplicit : ∀ᶠ x in 𝓝 z₀, f (x, ψ x) = 0 := by
    have := cdf.eventually_apply_implicitFunction hOneNe if₂
    rw [hfu] at this
    exact this
  have E2 : ∀ᶠ v in 𝓝 (z₀, T₀), f v = 0 ↔ ψ v.1 = v.2 := by
    have := cdf.eventually_apply_eq_iff_implicitFunction hOneNe if₂
    rw [hfu] at this
    exact this
  have hPsiContDiff2 : ContDiffAt ℂ 1 ψ z₀ := cdf.contDiffAt_implicitFunction hOneNe if₂
  have hContDiff : ∀ᶠ x in 𝓝 z₀, ContDiffAt ℂ 1 ψ x := hPsiContDiff2.eventually (by simp)
  have hcont : Continuous f := (contDiff_evalEval Φ 1).continuous
  have hcont' : Continuous fun v : ℂ × ℂ => (derivative Φ).evalEval v.1 v.2 :=
    (contDiff_evalEval _ 1).continuous
  have hPsiEvalContinuous : Continuous fun v : ℂ × ℂ => Ψ.evalEval v.1 v.2 :=
    (contDiff_evalEval _ 1).continuous
  have hNonvanish : ∀ᶠ v in 𝓝 (z₀, T₀),
      (derivative Φ).evalEval v.1 v.2 ≠ 0 ∧ Ψ.evalEval v.1 v.2 ≠ 0 :=
    (hcont'.continuousAt.eventually_ne ha).and (hPsiEvalContinuous.continuousAt.eventually_ne hb)
  have hPsiZ0 : ψ z₀ = T₀ := cdf.implicitFunction_apply_self hOneNe if₂
  obtain ⟨U₁, V, hU₁, hZMemUOne, hV, hPointMemV, hUV⟩ := mem_nhds_prod_iff'.1 (E2.and hNonvanish)
  have hPsiMem2 : ∀ᶠ x in 𝓝 z₀, ψ x ∈ V :=
    hPsiContDiff2.continuousAt.preimage_mem_nhds (by rw [hPsiZ0]; exact hV.mem_nhds hPointMemV)
  obtain ⟨t, ht, htOpen, hz0t⟩ := mem_nhds_iff.1 (hImplicit.and (hContDiff.and hPsiMem2))
  set U := t ∩ U₁ ∩ Metric.ball z₀ 1 with hUDef3
  have hUo : IsOpen U := (htOpen.inter hU₁).inter Metric.isOpen_ball
  have hz0U : z₀ ∈ U := ⟨⟨hz0t, hZMemUOne⟩, Metric.mem_ball_self one_pos⟩
  have hPsiCont : ContinuousOn ψ U := fun z hz =>
    (ht hz.1.1).2.1.continuousAt.continuousWithinAt
  refine ⟨U, V, U.piecewise ψ 0, hUo, hV, hz0U, hPointMemV, Set.inter_subset_right,
    ContinuousOn.measurable_piecewise hPsiCont continuousOn_const hUo.measurableSet, ?_⟩
  intro z hz
  have heq : U.piecewise ψ 0 =ᶠ[𝓝 z] ψ := by
    filter_upwards [hUo.mem_nhds hz] with x hx
    exact Set.piecewise_eq_of_mem _ _ _ hx
  have hPiecewise : U.piecewise ψ 0 z = ψ z := Set.piecewise_eq_of_mem _ _ _ hz
  obtain ⟨hNonvan, hcd, hV'⟩ := ht hz.1.1
  have hUVz := hUV (Set.mk_mem_prod hz.1.2 hV')
  simp only [Set.mem_ofPred_eq] at hUVz
  refine ⟨hPiecewise ▸ hV', hPiecewise ▸ hNonvan, ?_, hPiecewise ▸ hUVz.2.1, hPiecewise ▸ hUVz.2.2, ?_⟩
  · intro T hT hTProp
    rw [hPiecewise]
    exact ((hUV (Set.mk_mem_prod hz.1.2 hT)).1.1 hTProp).symm
  · rw [hPiecewise, heq.hasDerivAt_iff]
    have hd : HasDerivAt ψ (deriv ψ z) z :=
      (hcd.differentiableAt (by simp)).hasDerivAt
    have hk : HasDerivAt (fun x => f (x, ψ x))
        (Ψ.evalEval z (ψ z) + deriv ψ z * (derivative Φ).evalEval z (ψ z)) z := by
      have hF : HasFDerivAt f (fderiv ℂ f (z, ψ z)) (z, ψ z) :=
        ((contDiff_evalEval Φ 1).differentiable one_ne_zero _).hasFDerivAt
      have := hF.comp_hasDerivAt z ((hasDerivAt_id' z).prodMk hd)
      rw [hfDef, fderiv_eval_eval_apply Φ Ψ hΨ, one_mul] at this
      exact this
    have hDerivZero : HasDerivAt (fun x => f (x, ψ x)) 0 z := by
      refine (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [htOpen.mem_nhds hz.1.1] with x hx
      exact (ht hx).1
    have hsum := hk.unique hDerivZero
    have hNonzero := hUVz.2.1
    have : deriv ψ z = -Ψ.evalEval z (ψ z) / (derivative Φ).evalEval z (ψ z) := by
      field_simp
      linear_combination hsum
    rw [← this]
    exact hd

lemma tsum_one_simple_roots_le_nat_degree (Φ : ℂ[X][X]) (z : ℂ) (S : Set ℕ) (r : ℕ → ℂ) (hr : Set.InjOn r S)
    (hRootsSimple : ∀ n ∈ S, Φ.evalEval z (r n) = 0 ∧ (derivative Φ).evalEval z (r n) ≠ 0) :
    ∑' _ : S, (1 : ℝ≥0∞) ≤ Φ.natDegree := by
  set P := Φ.map (evalRingHom z) with hPEq
  have hmem : ∀ n : S, r n ∈ P.roots.toFinset := by
    intro n
    obtain ⟨h0, h1⟩ := hRootsSimple n n.2
    have hP : P ≠ 0 := by
      intro hP
      apply h1
      rw [eval_eval_eq_eval_map6, ← derivative_map, ← hPEq, hP]
      simp
    rw [Multiset.mem_toFinset, mem_roots hP]
    show eval (r n) P = 0
    rw [hPEq, ← eval_eval_eq_eval_map6]
    exact h0
  have hinj : Function.Injective (fun n : S => (⟨r n, hmem n⟩ : P.roots.toFinset)) := by
    intro a b hab
    exact Subtype.ext (hr a.2 b.2 (congrArg Subtype.val hab))
  calc ∑' _ : S, (1 : ℝ≥0∞) ≤ ∑' _ : P.roots.toFinset, (1 : ℝ≥0∞) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj (fun _ : P.roots.toFinset => (1 : ℝ≥0∞))
    _ = P.roots.toFinset.card := by
        rw [Finset.tsum_subtype (f := fun _ => (1 : ℝ≥0∞))]
        simp
    _ ≤ Φ.natDegree := by
        exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' P).trans natDegree_map_le)

lemma floor_re_div_three_of_norm_sub_lt_one {w : ℂ} {n : ℕ} (hw : ‖w - 3 * n‖ < 1) : ⌊w.re / 3 + 1 / 2⌋₊ = n := by
  have h := (Complex.abs_re_le_norm (w - 3 * n)).trans_lt hw
  have e : (w - 3 * (n : ℂ)).re = w.re - 3 * n := by simp
  rw [e, abs_lt] at h
  have hnNonneg : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [Nat.floor_eq_iff (by linarith)]
  constructor <;> linarith

lemma enorm_ratio_mul_inv_ratio (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) : ‖a / b‖ₑ ^ 2 * ‖-b / a‖ₑ ^ 2 = 1 := by
  have e : a / b * (-b / a) = -1 := by field_simp
  rw [← mul_pow, ← enorm_mul, e]
  simp

theorem implicit_fiber_integral_le_degree_mul (lowDegreePacking : HolomorphicRegularFiberAreaBound) (Φ Ψ : ℂ[X][X]) (h : ℂ → ℝ≥0∞)
    (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (hh : Measurable h) :
    ∫⁻ T, ∑' z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
      Ψ.evalEval z T ≠ 0}, h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 ≤
      Φ.natDegree * ∫⁻ z, h z := by
  classical
  set C : Set (ℂ × ℂ) := {v | Φ.evalEval v.1 v.2 = 0 ∧ (derivative Φ).evalEval v.1 v.2 ≠ 0 ∧
    Ψ.evalEval v.1 v.2 ≠ 0} with hC
  have loc : ∀ v : ℂ × ℂ, ∃ U V : Set ℂ, ∃ g : ℂ → ℂ, IsOpen U ∧ IsOpen V ∧
      (v ∈ C → v.1 ∈ U ∧ v.2 ∈ V) ∧ U ⊆ Metric.ball v.1 1 ∧ Measurable g ∧
      ∀ z ∈ U, Good Φ Ψ V g z := by
    intro v
    by_cases hWitness : v ∈ C
    · obtain ⟨U, V, g, hU, hV, h1, h2, hb, hg, hgSpec⟩ :=
        exists_local_implicit_root Φ Ψ hΨ v.1 v.2 hWitness.1 hWitness.2.1 hWitness.2.2
      exact ⟨U, V, g, hU, hV, fun _ => ⟨h1, h2⟩, hb, hg, hgSpec⟩
    · exact ⟨∅, ∅, 0, isOpen_empty, isOpen_empty, fun h => absurd h hWitness,
        Set.empty_subset _, measurable_const, fun z hz => absurd hz (Set.notMem_empty z)⟩
  choose U V g hU hV hmem hball hgm hgSpec using loc
  obtain ⟨t, -, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun v => U v ×ˢ V v) (s := C) fun v hWitness =>
      mem_nhdsWithin_of_mem_nhds (((hU v).prod (hV v)).mem_nhds
        (Set.mk_mem_prod (hmem v hWitness).1 (hmem v hWitness).2))
  obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.1 htc
  set Q : ℕ → Set (ℂ × ℂ) := fun n => U (e n) ×ˢ V (e n) with hQ
  have hQOpen : ∀ n, IsOpen (Q n) := fun n => (hU _).prod (hV _)
  have hQCover : ∀ v ∈ C, ∃ n, v ∈ Q n := by
    intro v hWitness
    obtain ⟨x, hx, hvx⟩ := Set.mem_iUnion₂.1 (hcov hWitness)
    obtain ⟨n, rfl⟩ := he hx
    exact ⟨n, hvx⟩
  set A : ℕ → Set (ℂ × ℂ) := fun n => Q n \ ⋃ m ∈ Finset.range n, Q m with hA
  have hAMeas : ∀ n, MeasurableSet (A n) := fun n =>
    (hQOpen n).measurableSet.diff (Finset.measurableSet_biUnion _ fun m _ => (hQOpen m).measurableSet)
  have hASub : ∀ n, A n ⊆ Q n := fun n => Set.sdiff_subset
  have hAUnique : ∀ v n m, v ∈ A n → v ∈ A m → n = m := by
    intro v n m hn hm
    by_contra hNonzero
    rcases lt_or_gt_of_ne hNonzero with hlt | hlt
    · exact hm.2 (Set.mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hlt, hn.1⟩)
    · exact hn.2 (Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hlt, hm.1⟩)
  have hCover : ∀ v ∈ C, ∃ n, v ∈ A n := by
    intro v hWitness
    have hex := hQCover v hWitness
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
    exact fun m hm => Nat.find_min hex hm
  set d : ℕ → ℂ := fun n => (e n).1 - 3 * n with hd
  set W : ℕ → Set ℂ := fun n => (fun w => w + d n) ⁻¹' U (e n) with hW
  have hWOpen : ∀ n, IsOpen (W n) := fun n => (hU _).preimage (continuous_id.add continuous_const)
  set k : ℂ → ℕ := fun w => ⌊w.re / 3 + 1 / 2⌋₊ with hk
  have hkEq : ∀ n, ∀ w ∈ W n, k w = n := by
    intro n w hw
    apply floor_re_div_three_of_norm_sub_lt_one
    have := hball (e n) hw
    rw [Metric.mem_ball, dist_eq_norm] at this
    convert this using 2
    simp only [d]
    ring
  have hWDisjoint : Pairwise (Function.onFun Disjoint W) := by
    intro n m hnm
    refine Set.disjoint_left.2 fun w hn hm => hnm ?_
    rw [← hkEq n w hn, hkEq m w hm]
  set G : ℂ → ℂ := fun w => g (e (k w)) (w + d (k w)) with hG
  set separatedDenominator := ⋃ n, W n with hEqAux2
  have hGLocal : ∀ n, ∀ w ∈ W n, G =ᶠ[𝓝 w] fun x => g (e n) (x + d n) := by
    intro n w hw
    filter_upwards [(hWOpen n).mem_nhds hw] with x hx
    simp only [G, hkEq n x hx]
  have hDerivG2 : ∀ n, ∀ w ∈ W n, HasDerivAt G
      (-(Ψ.evalEval (w + d n) (g (e n) (w + d n))) /
        (derivative Φ).evalEval (w + d n) (g (e n) (w + d n))) w := by
    intro n w hw
    rw [(hGLocal n w hw).hasDerivAt_iff]
    exact ((hgSpec (e n) _ hw).2.2.2.2.2).comp_add_const w (d n)
  set B : ℕ → Set ℂ := fun n => {z | z ∈ U (e n) ∧ (z, g (e n) z) ∈ A n} with hB
  have hBMeas : ∀ n, MeasurableSet (B n) := fun n =>
    (hU _).measurableSet.inter ((hAMeas n).preimage (measurable_id.prodMk (hgm _)))
  set ρ : ℂ → ℂ → ℝ≥0∞ := fun z T => ‖(derivative Φ).evalEval z T / Ψ.evalEval z T‖ₑ ^ 2
    with hRhoDef
  set F : ℂ × ℕ → ℝ≥0∞ := fun p =>
    (B p.2).indicator (fun z => h z * ρ z (g (e p.2) z)) (p.1 + d p.2) with hF
  set H : ℂ → ℝ≥0∞ := fun w => F (w, k w) with hH
  have hkMeasurable : Measurable k := ((Complex.measurable_re.div_const 3).add_const _).nat_floor
  have hρ : Measurable fun p : ℂ × ℂ => ρ p.1 p.2 := by
    have c1 := (contDiff_evalEval (derivative Φ) 0).continuous.measurable
    have c2 := (contDiff_evalEval Ψ 0).continuous.measurable
    exact ((c1.div c2).enorm).pow_const 2
  have hFMeas : Measurable F := by
    refine measurable_from_prod_countable_left fun n => ?_
    have h1 : Measurable ((B n).indicator (fun z => h z * ρ z (g (e n) z))) :=
      (hh.mul (hρ.comp (measurable_id.prodMk (hgm _)))).indicator (hBMeas n)
    have h2 := h1.comp (measurable_add_const (d n))
    exact h2
  have hHMeas : Measurable H := hFMeas.comp (measurable_id.prodMk hkMeasurable)
  have hUnionOpen : IsOpen separatedDenominator := isOpen_iUnion hWOpen
  have hGDiff : DifferentiableOn ℂ G separatedDenominator := by
    intro w hw
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hw
    exact (hDerivG2 n w hn).differentiableAt.differentiableWithinAt
  have key := lowDegreePacking separatedDenominator G H hUnionOpen hGDiff hHMeas
  have hleft : ∀ T, ∑' z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
      Ψ.evalEval z T ≠ 0}, h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 ≤
      ∑' w : {w | w ∈ separatedDenominator ∧ G w = T ∧ deriv G w ≠ 0}, H w := by
    intro T
    have hRootProp3 : ∀ z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0}, ∃ n, ((z : ℂ), T) ∈ A n := fun z => hCover _ z.2
    choose N hN using hRootProp3
    have hRootProp2 : ∀ z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0}, (z : ℂ) - d (N z) ∈ W (N z) ∧ g (e (N z)) z = T ∧
          (z : ℂ) ∈ B (N z) := by
      intro z
      have hQ' := hASub _ (hN z)
      have hT : g (e (N z)) z = T := ((hgSpec (e (N z)) z hQ'.1).2.2.1 T hQ'.2 z.2.1).symm
      refine ⟨by simpa [W] using hQ'.1, hT, hQ'.1, ?_⟩
      rw [hT]
      exact hN z
    have hRootProp : ∀ z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0}, (z : ℂ) - d (N z) ∈ {w | w ∈ separatedDenominator ∧ G w = T ∧ deriv G w ≠ 0} := by
      intro z
      obtain ⟨hw, hT, -⟩ := hRootProp2 z
      have hk' := hkEq _ _ hw
      have hz' : (z : ℂ) - d (N z) + d (N z) = z := sub_add_cancel _ _
      refine ⟨Set.mem_iUnion.2 ⟨_, hw⟩, ?_, ?_⟩
      · simp only [G, hk', hz', hT]
      · rw [(hDerivG2 _ _ hw).deriv, hz', hT]
        exact div_ne_zero (neg_ne_zero.2 z.2.2.2) z.2.2.1
    let ι : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0} → {w | w ∈ separatedDenominator ∧ G w = T ∧ deriv G w ≠ 0} :=
      fun z => ⟨(z : ℂ) - d (N z), hRootProp z⟩
    have hinj : Function.Injective ι := by
      intro zLeft zRight h12
      have hw : (zLeft : ℂ) - d (N zLeft) = (zRight : ℂ) - d (N zRight) := congrArg Subtype.val h12
      have hn : N zLeft = N zRight := by
        rw [← hkEq _ _ (hRootProp2 zLeft).1, ← hkEq _ _ (hRootProp2 zRight).1, hw]
      apply Subtype.ext
      rw [hn] at hw
      exact sub_left_injective hw
    have hHComp : ∀ z, H (ι z) = h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 := by
      intro z
      obtain ⟨hw, hT, hTDeriv⟩ := hRootProp2 z
      have hz' : (z : ℂ) - d (N z) + d (N z) = z := sub_add_cancel _ _
      simp only [ι, H, F, hkEq _ _ hw, hz']
      rw [Set.indicator_of_mem hTDeriv, hT]
    calc _ = ∑' z, H (ι z) := tsum_congr fun z => (hHComp z).symm
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hinj (fun w => H w)
  have hIndicatorSum : ∀ z, ∑' n, (B n).indicator h z ≤ Φ.natDegree * h z := by
    intro z
    have e1 : ∀ n, (B n).indicator h z = {n | z ∈ B n}.indicator 1 n * h z := by
      intro n
      by_cases hz : z ∈ B n
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show n ∈ {n | z ∈ B n} from hz)]
        simp
      · rw [Set.indicator_of_notMem hz,
          Set.indicator_of_notMem (show n ∉ {n | z ∈ B n} from hz), zero_mul]
    simp_rw [e1]
    rw [ENNReal.tsum_mul_right, ← tsum_subtype]
    gcongr
    refine tsum_one_simple_roots_le_nat_degree Φ z {n | z ∈ B n} (fun n => g (e n) z) ?_ ?_
    · intro n hn m hm hnm
      have hA' : (z, g (e m) z) ∈ A n := by
        have := hn.2
        simp only at hnm
        rwa [hnm] at this
      exact hAUnique _ n m hA' hm.2
    · intro n hn
      obtain ⟨-, h0, -, ha, -, -⟩ := hgSpec (e n) z hn.1
      exact ⟨h0, ha⟩
  have hright : ∫⁻ w in separatedDenominator, H w * ‖deriv G w‖ₑ ^ 2 ≤ Φ.natDegree * ∫⁻ z, h z := by
    rw [hEqAux2, lintegral_iUnion (fun n => (hWOpen n).measurableSet) hWDisjoint]
    have hIntegralBound : ∀ n, ∫⁻ w in W n, H w * ‖deriv G w‖ₑ ^ 2 ≤ ∫⁻ z, (B n).indicator h z := by
      intro n
      calc ∫⁻ w in W n, H w * ‖deriv G w‖ₑ ^ 2
          = ∫⁻ w in W n, (B n).indicator h (w + d n) := by
            refine setLIntegral_congr_fun (hWOpen n).measurableSet fun w hw => ?_
            have hz : w + d n ∈ U (e n) := hw
            obtain ⟨-, -, -, ha, hb, -⟩ := hgSpec (e n) _ hz
            simp only [H, F, hkEq n w hw, (hDerivG2 n w hw).deriv]
            by_cases hB' : w + d n ∈ B n
            · rw [Set.indicator_of_mem hB', Set.indicator_of_mem hB', mul_assoc, hRhoDef]
              simp only
              rw [enorm_ratio_mul_inv_ratio _ _ ha hb, mul_one]
            · rw [Set.indicator_of_notMem hB', Set.indicator_of_notMem hB', zero_mul]
        _ ≤ ∫⁻ w, (B n).indicator h (w + d n) := setLIntegral_le_lintegral _ _
        _ = ∫⁻ z, (B n).indicator h z := lintegral_add_right_eq_self _ _
    calc ∑' n, ∫⁻ w in W n, H w * ‖deriv G w‖ₑ ^ 2 ≤ ∑' n, ∫⁻ z, (B n).indicator h z :=
          ENNReal.tsum_le_tsum hIntegralBound
      _ = ∫⁻ z, ∑' n, (B n).indicator h z :=
          (lintegral_tsum fun n => (hh.indicator (hBMeas n)).aemeasurable).symm
      _ ≤ ∫⁻ z, Φ.natDegree * h z := lintegral_mono fun z => hIndicatorSum z
      _ = Φ.natDegree * ∫⁻ z, h z := lintegral_const_mul _ hh
  calc _ ≤ ∫⁻ T, ∑' w : {w | w ∈ separatedDenominator ∧ G w = T ∧ deriv G w ≠ 0}, H w := lintegral_mono hleft
    _ ≤ ∫⁻ w in separatedDenominator, H w * ‖deriv G w‖ₑ ^ 2 := key
    _ ≤ _ := hright

end root_coarea_integral_bound

theorem root_coarea_integral_bound : AreaBoundReduction := by
  intro b Φ Ψ h hΨ hh
  exact root_coarea_integral_bound.implicit_fiber_integral_le_degree_mul b.lowDegreePacking Φ Ψ h hΨ hh

end ArithmeticCore.MilnorWood2.Algebra3
