/- Reading edition
Shows the supremum of an invariant subharmonic height over solution fibres is constant on
the nonvanishing locus, using subharmonic branches along lines and sublogarithmic growth
near zeros and infinity.
-/

import Mathlib
import P.Siegel.A.AtypicalAnalyticFrameworkAssembly

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

section AnalyticExpansion

variable {g : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ}
  {S : Set (ParameterFiberPair g d e)} {Γ : Subgroup (SubFamily g)} {g' : ℕ}

private def heightValueSet (X : PeriodicAnalyticData S Γ g') (φ : Point3 g' → ℝ) (w : d → ℂ) : Set ℝ :=
  {x | ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = x}

private def heightSup (X : PeriodicAnalyticData S Γ g') (φ : Point3 g' → ℝ) (w : d → ℂ) : ℝ :=
  sSup (heightValueSet X φ w)

omit [Fintype d] [Fintype e] in
private theorem height_invariant_under_action (X : PeriodicAnalyticData S Γ g') {φ : Point3 g' → ℝ}
    (hφ : ∀ γ : Γ, ∀ v ∈ heightSubmodule g', φ (act5 (X.π γ) v) = φ v)
    {γ : SubFamily g} (hγ : γ ∈ Γ) {p : ParameterFiberPair g d e} (hp : p ∈ S) :
    φ (X.pr (act5 γ p.2.1)) = φ (X.pr p.2.1) := by
  have h1 : X.pr (act5 γ p.2.1) = act5 (X.π ⟨γ, hγ⟩) (X.pr p.2.1) := X.stab ⟨γ, hγ⟩ p hp
  rw [h1]
  exact hφ _ _ (X.hAnalytic2 p hp).2

private theorem local_finite_section_description (hS : IsEquivariantSheetCover h S Γ) (X : PeriodicAnalyticData S Γ g') {φ : Point3 g' → ℝ}
    (hφ : ∀ γ : Γ, ∀ v ∈ heightSubmodule g', φ (act5 (X.π γ) v) = φ v)
    {w0 : d → ℂ} (hw0 : MvPolynomial.eval w0 h ≠ 0) :
    ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → StepFiber g e), 𝓑.Finite ∧
      (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (ball w0 r) ∧ ∀ w ∈ ball w0 r, (w, σ w) ∈ S) ∧
      ∀ w ∈ ball w0 r, heightValueSet X φ w = (fun σ => φ (X.pr (σ w).1)) '' 𝓑 := by
  obtain ⟨r, hr, 𝓑, hfin, hB, hcov⟩ := hS.loc w0 hw0
  refine ⟨r, hr, 𝓑, hfin, hB, fun w hw => ?_⟩
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, σ, hσ, hq'⟩ := hcov (w, q) hq hw
    refine ⟨σ, hσ, ?_⟩
    have hq'' : q = actFiber γ (σ w) := hq'
    rw [hq'']
    exact (height_invariant_under_action X hφ hγ (p := (w, σ w)) ((hB σ hσ).2 w hw)).symm
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ w, (hB σ hσ).2 w hw, rfl⟩

private theorem heightSup_attained (hRecursiveBound : recursive_bound_spec) (hS : IsEquivariantSheetCover h S Γ) (hNonzero : S.Nonempty) (X : PeriodicAnalyticData S Γ g')
    {φ : Point3 g' → ℝ} (hφ : ∀ γ : Γ, ∀ v ∈ heightSubmodule g', φ (act5 (X.π γ) v) = φ v)
    {w : d → ℂ} (hw : MvPolynomial.eval w h ≠ 0) :
    heightSup X φ w ∈ heightValueSet X φ w ∧ ∀ x ∈ heightValueSet X φ w, x ≤ heightSup X φ w := by
  obtain ⟨r, hr, 𝓑, hfin, -, hFiberEq⟩ := local_finite_section_description hS X hφ hw
  have hFiberFinite : (heightValueSet X φ w).Finite := by
    rw [hFiberEq w (mem_ball_self hr)]
    exact hfin.image _
  obtain ⟨q, hq⟩ := hRecursiveBound g d e h S Γ hS hNonzero w hw
  have hImageNonempty : (heightValueSet X φ w).Nonempty := ⟨_, q, hq, rfl⟩
  exact ⟨hImageNonempty.csSup_mem hFiberFinite, fun x hx => le_csSup hFiberFinite.bddAbove hx⟩

omit [Fintype d] in
private theorem finite_zeros_on_line2 {w : d → ℂ} (w' : d → ℂ) (hw : MvPolynomial.eval w h ≠ 0) :
    ∃ Z : Finset ℂ, ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0 := by
  classical
  have key : ∀ (t : ℂ) (p : MvPolynomial d ℂ),
      (MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.X * Polynomial.C (w' i - w i))
        p).eval t = MvPolynomial.eval (w + t • (w' - w)) p := by
    intro t p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp_all
    | mul_X p i hp => simp_all
  obtain ⟨P, hPolynomialEq⟩ : ∃ P : Polynomial ℂ, P =
      MvPolynomial.aeval (fun i => Polynomial.C (w i) + Polynomial.X * Polynomial.C (w' i - w i)) h :=
    ⟨_, rfl⟩
  have hP0 : P ≠ 0 := by
    intro hP
    have h0 : P.eval 0 = MvPolynomial.eval w h := by
      rw [hPolynomialEq, key, zero_smul, add_zero]
    rw [hP, Polynomial.eval_zero] at h0
    exact hw h0.symm
  refine ⟨P.roots.toFinset, fun t => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def, hPolynomialEq, key]

private theorem local_subharmonic_branches (hRecursiveBound : recursive_bound_spec) (hS : IsEquivariantSheetCover h S Γ) (hNonzero : S.Nonempty) (X : PeriodicAnalyticData S Γ g')
    {φ : Point3 g' → ℝ} (hPhiAdmissible : SubharmonicLogGrowth φ) (hφ : ∀ γ : Γ, ∀ v ∈ heightSubmodule g', φ (act5 (X.π γ) v) = φ v)
    (w w' : d → ℂ) {t0 : ℂ} (htNe2 : MvPolynomial.eval (w + t0 • (w' - w)) h ≠ 0) :
    ∃ r > 0, ∃ 𝓕 : Set (ℂ → ℝ), 𝓕.Finite ∧
      (∀ f ∈ 𝓕, ∀ t ∈ ball t0 r, AnalyticAt ℝ f t ∧ 0 ≤ laplacian2 f t ∧
        f t ≤ heightSup X φ (w + t • (w' - w))) ∧
      ∀ t ∈ ball t0 r, ∃ f ∈ 𝓕, f t = heightSup X φ (w + t • (w' - w)) := by
  set v := w' - w with hWitness
  obtain ⟨r', hr', 𝓑, hfin, hB, hV⟩ := local_finite_section_description hS X hφ htNe2
  have hpos : (0 : ℝ) < ‖v‖ + 1 := by positivity
  have hball : ∀ t ∈ ball t0 (r' / (‖v‖ + 1)), w + t • v ∈ ball (w + t0 • v) r' := by
    intro t ht
    rw [mem_ball, dist_eq_norm] at ht ⊢
    rw [lt_div_iff₀ hpos] at ht
    have : w + t • v - (w + t0 • v) = (t - t0) • v := by rw [sub_smul]; abel
    rw [this, norm_smul]
    nlinarith [norm_nonneg (t - t0), norm_nonneg v]
  refine ⟨r' / (‖v‖ + 1), div_pos hr' hpos,
    (fun σ t => φ (X.pr (σ (w + t • v)).1)) '' 𝓑, hfin.image _, ?_, ?_⟩
  · rintro f ⟨σ, hσ, rfl⟩ t ht
    have hGraphMem : (w + t • v, σ (w + t • v)) ∈ S := (hB σ hσ).2 _ (hball t ht)
    have hpr := X.hAnalytic2 _ hGraphMem
    have hLineAnalytic : AnalyticAt ℂ (fun s : ℂ => w + s • v) t :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hBranchAnalytic : AnalyticAt ℂ σ (w + t • v) := (hB σ hσ).1 _ (hball t ht)
    have hτ : AnalyticAt ℂ (fun s : ℂ => X.pr (σ (w + s • v)).1) t :=
      AnalyticAt.comp (g := X.pr) (f := fun s : ℂ => (σ (w + s • v)).1) hpr.1
        (AnalyticAt.comp (g := Prod.fst) (f := fun s : ℂ => σ (w + s • v)) analyticAt_fst
          (AnalyticAt.comp (g := σ) (f := fun s : ℂ => w + s • v) hBranchAnalytic hLineAnalytic))
    refine ⟨?_, hPhiAdmissible.sub _ t hτ hpr.2, ?_⟩
    · exact AnalyticAt.comp (g := φ) (f := fun s : ℂ => X.pr (σ (w + s • v)).1) (hPhiAdmissible.hAnalytic2 _ hpr.2)
        (hτ.restrictScalars (𝕜 := ℝ))
    · have hw : MvPolynomial.eval (w + t • v) h ≠ 0 := (hS.mem _ hGraphMem).1
      exact (heightSup_attained hRecursiveBound hS hNonzero X hφ hw).2 _ ⟨_, hGraphMem, rfl⟩
  · intro t ht
    have h0 := (heightSup_attained hRecursiveBound hS hNonzero X hφ htNe2).1
    rw [hV _ (mem_ball_self hr')] at h0
    obtain ⟨hFirstCondition, hSecondCondition, -⟩ := h0
    have hw : MvPolynomial.eval (w + t • v) h ≠ 0 :=
      (hS.mem _ ((hB hFirstCondition hSecondCondition).2 _ (hball t ht))).1
    have hm := (heightSup_attained hRecursiveBound hS hNonzero X hφ hw).1
    rw [hV _ (hball t ht)] at hm
    obtain ⟨σ, hσ, hBranchProperty⟩ := hm
    exact ⟨_, ⟨σ, hσ, rfl⟩, hBranchProperty⟩

private theorem log_log_bound_near_puncture (hOperatorInput : HeightLogBoundNearCusp) (hS : IsEquivariantSheetCover h S Γ) (X : PeriodicAnalyticData S Γ g') {φ : Point3 g' → ℝ}
    (hPhiAdmissible : SubharmonicLogGrowth φ) (hφ : ∀ γ : Γ, ∀ v ∈ heightSubmodule g', φ (act5 (X.π γ) v) = φ v) (F : ℂ → d → ℂ)
    (hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ Real.exp (-(2 * Real.pi)) →
      ∀ x ∈ heightValueSet X φ (F z), x ≤ C + C * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) := by
  classical
  set f : ℂ → d → ℂ := fun u => F (cexp (2 * Real.pi * I * u)) with hfDef3
  have hnorm : ∀ u : ℂ, ‖cexp (2 * Real.pi * I * u)‖ = Real.exp (-(2 * Real.pi * u.im)) := by
    intro u
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hExpNormBetween : ∀ u ∈ upperHalf, 0 < ‖cexp (2 * Real.pi * I * u)‖ ∧ ‖cexp (2 * Real.pi * I * u)‖ < 1 := by
    intro u hu
    have hu' : 0 < u.im := hu
    rw [hnorm]
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
    have := Real.pi_pos
    nlinarith
  have hopen : IsOpen upperHalf := isOpen_lt continuous_const Complex.continuous_im
  have hdiff : DifferentiableOn ℂ f upperHalf := by
    intro u hu
    obtain ⟨h0, h1⟩ := hExpNormBetween u hu
    have hExpDifferentiable : DifferentiableAt ℂ (fun u : ℂ => cexp (2 * Real.pi * I * u)) u :=
      ((differentiableAt_id.const_mul (2 * Real.pi * I)).cexp)
    exact ((hF _ h0 h1).1.comp u hExpDifferentiable).differentiableWithinAt
  have hAnalyticOnNhd : AnalyticOnNhd ℂ f upperHalf := hdiff.analyticOnNhd hopen
  have hfne : ∀ u ∈ upperHalf, MvPolynomial.eval (f u) h ≠ 0 := fun u hu =>
    (hF _ (hExpNormBetween u hu).1 (hExpNormBetween u hu).2).2
  obtain ⟨C, hC⟩ := hOperatorInput g d e h S Γ hS g' X φ hPhiAdmissible hφ f hAnalyticOnNhd hfne
  refine ⟨|C|, abs_nonneg C, fun z hNormPos15 hNormLtOne2 x hx => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hx
  have hpi := Real.pi_pos
  have hz : z ≠ 0 := norm_pos_iff.mp hNormPos15
  have hLogLe48 : Real.log ‖z‖ ≤ -(2 * Real.pi) := (Real.log_le_iff_le_exp hNormPos15).mpr hNormLtOne2
  set u : ℂ := ⟨Complex.arg z / (2 * Real.pi), -Real.log ‖z‖ / (2 * Real.pi)⟩ with hu
  have hExpEqZ : cexp (2 * Real.pi * I * u) = z := by
    have : 2 * Real.pi * I * u = Complex.log z := by
      apply Complex.ext
      · simp [hu, Complex.mul_re, Complex.mul_im, Complex.log_re]
        field_simp
      · simp [hu, Complex.mul_re, Complex.mul_im, Complex.log_im]
        field_simp
    rw [this, Complex.exp_log hz]
  have hfu : f u = F z := by simp only [hfDef3, hExpEqZ]
  have hAbsReLeOne : |u.re| ≤ 1 := by
    have ha := Complex.abs_arg_le_pi z
    simp only [hu]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_le_one (by positivity)]
    linarith
  have hOneLeIm : 1 ≤ u.im := by
    simp only [hu]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hb := hC u hAbsReLeOne hOneLeIm q (by rw [hfu]; exact hq)
  have hl : 0 ≤ Real.log u.im := Real.log_nonneg hOneLeIm
  have hui : u.im = -Real.log ‖z‖ / (2 * Real.pi) := rfl
  rw [hui] at hb hl
  calc φ (X.pr q.1) ≤ C + C * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) := hb
    _ ≤ |C| + |C| * Real.log (-Real.log ‖z‖ / (2 * Real.pi)) :=
      add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) hl)

private theorem eventually_log_bound_le_linear (C k : ℝ) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∀ᶠ L in atTop, M ≤ L ∧ C + C * Real.log ((L + k) / (2 * Real.pi)) ≤ ε * L := by
  have hpi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hc : 0 < ε / (2 * (|C| + 1)) := by positivity
  have hLogLe48 := Real.isLittleO_log_id_atTop.bound hc
  filter_upwards [hLogLe48, eventually_ge_atTop M, eventually_ge_atTop (2 * |C| / ε),
    eventually_ge_atTop (|k| / (2 * Real.pi - 1)), eventually_ge_atTop (2 * Real.pi + |k|)]
    with L hL hM hC hkDivLe hkBound6
  refine ⟨hM, ?_⟩
  have hk := le_abs_self k
  have hk' := neg_abs_le k
  have hLPos : 0 < L := by linarith [abs_nonneg k]
  have hy1 : 1 ≤ (L + k) / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hAbsKLe : |k| ≤ L * (2 * Real.pi - 1) := (div_le_iff₀ (by linarith)).mp hkDivLe
  have hyL : (L + k) / (2 * Real.pi) ≤ L := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hLogRatioNonneg : 0 ≤ Real.log ((L + k) / (2 * Real.pi)) := Real.log_nonneg hy1
  have hLogRatioLeLogL : Real.log ((L + k) / (2 * Real.pi)) ≤ Real.log L := Real.log_le_log (by linarith) hyL
  have hL' : Real.log L ≤ ε / (2 * (|C| + 1)) * L := by
    have := le_abs_self (Real.log L)
    simp only [Real.norm_eq_abs, id, abs_of_pos hLPos] at hL
    linarith
  have hC' : 2 * |C| ≤ ε * L := by
    have := (div_le_iff₀ hε).mp hC; linarith
  have hAbsCMulLeHalf : |C| * (ε / (2 * (|C| + 1)) * L) ≤ ε * L / 2 := by
    have h1 : |C| / (|C| + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have h2 : |C| * (ε / (2 * (|C| + 1)) * L) = |C| / (|C| + 1) * (ε * L / 2) := by
      field_simp
    rw [h2]; exact mul_le_of_le_one_left (by positivity) h1
  calc C + C * Real.log ((L + k) / (2 * Real.pi))
      ≤ |C| + |C| * Real.log ((L + k) / (2 * Real.pi)) :=
        add_le_add (le_abs_self C) (mul_le_mul_of_nonneg_right (le_abs_self C) hLogRatioNonneg)
    _ ≤ |C| + |C| * (ε / (2 * (|C| + 1)) * L) := by
        gcongr; exact hLogRatioLeLogL.trans hL'
    _ ≤ ε * L := by linarith

private theorem heightSup_log_growth_near_zero (hRecursiveBound : recursive_bound_spec) (hOperatorInput : HeightLogBoundNearCusp) (hS : IsEquivariantSheetCover h S Γ) (hNonzero : S.Nonempty)
    (X : PeriodicAnalyticData S Γ g') {φ : Point3 g' → ℝ} (hPhiAdmissible : SubharmonicLogGrowth φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ heightSubmodule g', φ (act5 (X.π γ) v) = φ v) (w w' : d → ℂ) (Z : Finset ℂ)
    (hDataZ : ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0) {a : ℂ} {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[≠] a, heightSup X φ (w + t • (w' - w)) ≤ ε * -Real.log ‖t - a‖ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp
    (Z.erase a).finite_toSet.isClosed.isOpen_compl a (by simp)
  have hoff : ∀ t : ℂ, t ≠ a → dist t a < r →
      MvPolynomial.eval (w + t • (w' - w)) h ≠ 0 := by
    intro t htNeA hdist h0
    have := hball (mem_ball.mpr hdist)
    exact this (by simpa [Finset.mem_erase, htNeA] using (hDataZ t).2 h0)
  set F : ℂ → d → ℂ := fun z => w + (a + (r : ℂ) * z) • (w' - w) with hFDef
  have hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0 := by
    intro z hNormPos15 hNormLtOne2
    refine ⟨by fun_prop, hoff _ ?_ ?_⟩
    · intro he
      have : (r : ℂ) * z = 0 := by linear_combination he
      rcases mul_eq_zero.mp this with h1 | h1
      · exact hr.ne' (by exact_mod_cast h1)
      · exact hNormPos15.ne' (by simp [h1])
    · rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
      nlinarith
  obtain ⟨C, -, hC⟩ := log_log_bound_near_puncture hOperatorInput hS X hPhiAdmissible hφ F hF
  have hlim : Tendsto (fun t : ℂ => -Real.log ‖t - a‖) (𝓝[≠] a) atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_sub_self_nhdsNE a))
  filter_upwards [hlim.eventually (eventually_log_bound_le_linear C (Real.log r) hε (2 * Real.pi - Real.log r)),
    self_mem_nhdsWithin] with t ⟨hM, hbound⟩ htNeA
  have hSubNeZero : t - a ≠ 0 := sub_ne_zero.mpr htNeA
  have hn : 0 < ‖t - a‖ := norm_pos_iff.mpr hSubNeZero
  set z : ℂ := (t - a) / (r : ℂ) with hzDef
  have hCastRNeZero : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hFEq13 : F z = w + t • (w' - w) := by
    simp only [hFDef, hzDef]; congr 2; field_simp; ring
  have hNormEq26 : ‖z‖ = ‖t - a‖ / r := by
    rw [hzDef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hNormPos15 : 0 < ‖z‖ := by rw [hNormEq26]; positivity
  have hNegLogEq3 : -Real.log ‖z‖ = -Real.log ‖t - a‖ + Real.log r := by
    rw [hNormEq26, Real.log_div hn.ne' hr.ne']; ring
  have hzs : ‖z‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [← Real.log_le_iff_le_exp hNormPos15]; linarith
  have hNormLtOne2 : ‖z‖ < 1 := hzs.trans_lt (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hFMem10 := (hF z hNormPos15 hNormLtOne2).2
  rw [hFEq13] at hFMem10
  have hmem := (heightSup_attained hRecursiveBound hS hNonzero X hφ hFMem10).1
  rw [← hFEq13] at hmem
  have := hC z hNormPos15 hzs _ hmem
  rw [hFEq13, hNegLogEq3] at this
  linarith

private theorem heightSup_log_growth_at_infinity (hRecursiveBound : recursive_bound_spec) (hOperatorInput : HeightLogBoundNearCusp) (hS : IsEquivariantSheetCover h S Γ) (hNonzero : S.Nonempty)
    (X : PeriodicAnalyticData S Γ g') {φ : Point3 g' → ℝ} (hPhiAdmissible : SubharmonicLogGrowth φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ heightSubmodule g', φ (act5 (X.π γ) v) = φ v) (w w' : d → ℂ) (Z : Finset ℂ)
    (hDataZ : ∀ t, t ∈ Z ↔ MvPolynomial.eval (w + t • (w' - w)) h = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in Bornology.cobounded ℂ, heightSup X φ (w + t • (w' - w)) ≤ ε * Real.log ‖t‖ := by
  obtain ⟨R, hR, hNormLtR⟩ := (Z.finite_toSet.isBounded).exists_pos_norm_lt
  have hoff : ∀ t : ℂ, R < ‖t‖ → MvPolynomial.eval (w + t • (w' - w)) h ≠ 0 := by
    intro t ht h0
    exact absurd (hNormLtR t ((hDataZ t).2 h0)) (not_lt.mpr ht.le)
  set F : ℂ → d → ℂ := fun z => w + ((R : ℂ) / z) • (w' - w) with hFDef
  have hF : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < 1 → DifferentiableAt ℂ F z ∧ MvPolynomial.eval (F z) h ≠ 0 := by
    intro z hNormPos15 hNormLtOne2
    have hz : z ≠ 0 := norm_pos_iff.mp hNormPos15
    refine ⟨?_, hoff _ ?_⟩
    · exact (((differentiableAt_const _).div differentiableAt_id hz).smul_const _).const_add _
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, lt_div_iff₀ hNormPos15]
      nlinarith
  obtain ⟨C, -, hC⟩ := log_log_bound_near_puncture hOperatorInput hS X hPhiAdmissible hφ F hF
  have hlim : Tendsto (fun t : ℂ => Real.log ‖t‖) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp tendsto_norm_cobounded_atTop
  filter_upwards [hlim.eventually (eventually_log_bound_le_linear C (-Real.log R) hε (2 * Real.pi + Real.log R)),
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with t ⟨hM, hbound⟩ htLower
  have hn : 0 < ‖t‖ := by linarith
  have htNe2 : t ≠ 0 := norm_pos_iff.mp hn
  set z : ℂ := (R : ℂ) / t with hzDef
  have hCastRNeZero2 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hFEq13 : F z = w + t • (w' - w) := by
    simp only [hFDef, hzDef]; congr 2; field_simp
  have hNormEq26 : ‖z‖ = R / ‖t‖ := by
    rw [hzDef, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hNormPos15 : 0 < ‖z‖ := by rw [hNormEq26]; positivity
  have hNegLogEq3 : -Real.log ‖z‖ = Real.log ‖t‖ + -Real.log R := by
    rw [hNormEq26, Real.log_div hR.ne' hn.ne']; ring
  have hzs : ‖z‖ ≤ Real.exp (-(2 * Real.pi)) := by
    rw [← Real.log_le_iff_le_exp hNormPos15]; linarith
  have hNormLtOne2 : ‖z‖ < 1 := hzs.trans_lt (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have hFMem10 := (hF z hNormPos15 hNormLtOne2).2
  rw [hFEq13] at hFMem10
  have hmem := (heightSup_attained hRecursiveBound hS hNonzero X hφ hFMem10).1
  rw [← hFEq13] at hmem
  have := hC z hNormPos15 hzs _ hmem
  rw [hFEq13, hNegLogEq3] at this
  linarith

private theorem heightSup_eq_of_nonvanishing (hRecursiveBound : recursive_bound_spec) (k2 : OperatorAnticommutators) (hOperatorInput : HeightLogBoundNearCusp) (hS : IsEquivariantSheetCover h S Γ)
    (hNonzero : S.Nonempty) (X : PeriodicAnalyticData S Γ g') {φ : Point3 g' → ℝ} (hPhiAdmissible : SubharmonicLogGrowth φ)
    (hφ : ∀ γ : Γ, ∀ v ∈ heightSubmodule g', φ (act5 (X.π γ) v) = φ v) {w w' : d → ℂ}
    (hw : MvPolynomial.eval w h ≠ 0) (hw' : MvPolynomial.eval w' h ≠ 0) :
    heightSup X φ w = heightSup X φ w' := by
  obtain ⟨Z, hDataZ⟩ := finite_zeros_on_line2 w' hw
  have key := k2 Z (fun t => heightSup X φ (w + t • (w' - w)))
    (fun t0 htNe2 => local_subharmonic_branches hRecursiveBound hS hNonzero X hPhiAdmissible hφ w w' (mt (hDataZ t0).2 htNe2))
    (fun _ _ _ hε => heightSup_log_growth_near_zero hRecursiveBound hOperatorInput hS hNonzero X hPhiAdmissible hφ w w' Z hDataZ hε)
    (fun ε hε => heightSup_log_growth_at_infinity hRecursiveBound hOperatorInput hS hNonzero X hPhiAdmissible hφ w w' Z hDataZ hε)
    0 (fun h0 => hw (by simpa using (hDataZ 0).1 h0)) 1 (fun h1 => hw' (by simpa using (hDataZ 1).1 h1))
  simpa using key

end AnalyticExpansion

theorem heightSup_constant_proof : ConstancyFromInputs := by
  intro hRecursiveBound k2 hOperatorInput g d e _ _ h S Γ hS hNonzero g' X φ hPhiAdmissible hφ
  by_cases hex : ∃ w0, MvPolynomial.eval w0 h ≠ 0
  · obtain ⟨w0, hw0⟩ := hex
    refine ⟨heightSup X φ w0, fun w hw => ?_⟩
    obtain ⟨⟨q, hq, hqv⟩, -⟩ := heightSup_attained hRecursiveBound hS hNonzero X hφ hw
    exact ⟨q, hq, hqv.trans (heightSup_eq_of_nonvanishing hRecursiveBound k2 hOperatorInput hS hNonzero X hPhiAdmissible hφ hw hw0)⟩
  · exact ⟨0, fun w hw => absurd ⟨w, hw⟩ hex⟩

end Siegel2.AnalyticUniformization
