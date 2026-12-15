/- Reading edition
Shows that a holomorphic function vanishing on the hyperplane slice ξ0 = a0 + Σ aᵢξᵢ is
divisible by that affine form, using L² Riemann extension along lines shifted in the first
coordinate.
-/

import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

namespace ArithmeticCore.MilnorWood2.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

namespace slice_division_holds

variable {n : ℕ}

def affineLinearForm3 (a ξ : ComplexVec (n + 1)) : ℂ := ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)

def firstBasisVector3 : ComplexVec (n + 1) := Pi.single 0 1

lemma linearForm_add_smul_basis (a ξ : ComplexVec (n + 1)) (t : ℂ) : affineLinearForm3 a (ξ + t • firstBasisVector3) = affineLinearForm3 a ξ + t := by
  simp [affineLinearForm3, firstBasisVector3, Fin.succ_ne_zero]
  ring

lemma norm_smul_basis_vector (t : ℂ) : ‖t • (firstBasisVector3 : ComplexVec (n + 1))‖ = ‖t‖ := by
  rw [norm_smul, firstBasisVector3, Pi.norm_single, norm_one, mul_one]

lemma differentiable_sliceForm (a : ComplexVec (n + 1)) : Differentiable ℂ (affineLinearForm3 a) := by
  unfold affineLinearForm3
  fun_prop

lemma continuous_sliceForm (a : ComplexVec (n + 1)) : Continuous (affineLinearForm3 a) := (differentiable_sliceForm a).continuous

lemma mem_closure_linearForm_ne_zero (a : ComplexVec (n + 1)) {O : Set (ComplexVec (n + 1))} (hO : IsOpen O) {ξ : ComplexVec (n + 1)}
    (hξ : ξ ∈ O) : ξ ∈ closure {η ∈ O | affineLinearForm3 a η ≠ 0} := by
  have ht : Tendsto (fun t : ℂ => ξ + t • (firstBasisVector3 : ComplexVec (n + 1))) (𝓝[≠] 0) (𝓝 ξ) := by
    have hc : Continuous (fun t : ℂ => ξ + t • (firstBasisVector3 : ComplexVec (n + 1))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto ht
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ξ + t • firstBasisVector3 ∈ O := ht.eventually (hO.mem_nhds hξ)
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), t ≠ -affineLinearForm3 a ξ := by
    by_cases h : affineLinearForm3 a ξ = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [h] using ht
    · exact (eventually_ne_nhds (by intro h'; apply h; linear_combination h')).filter_mono
        nhdsWithin_le_nhds
  filter_upwards [h1, h2] with t h1 h2
  refine ⟨h1, ?_⟩
  rw [linearForm_add_smul_basis]
  intro h
  exact h2 (by linear_combination h)

lemma continuousOn_eq_zero_of_off_zeros (a : ComplexVec (n + 1)) {O : Set (ComplexVec (n + 1))} (hO : IsOpen O)
    {G : ComplexVec (n + 1) → ℂ} (hG : ContinuousOn G O) (h0 : ∀ η ∈ O, affineLinearForm3 a η ≠ 0 → G η = 0)
    {ξ : ComplexVec (n + 1)} (hξ : ξ ∈ O) : G ξ = 0 := by
  have hc : ContinuousWithinAt G {η ∈ O | affineLinearForm3 a η ≠ 0} ξ := (hG ξ hξ).mono (sep_subset _ _)
  have hm := hc.mem_closure_image (mem_closure_linearForm_ne_zero a hO hξ)
  have hsub : G '' {η ∈ O | affineLinearForm3 a η ≠ 0} ⊆ {0} := by
    rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
    exact h0 η h1 h2
  simpa using closure_mono hsub hm

lemma eventually_linearForm_small_and_near (a : ComplexVec (n + 1)) {ξ : ComplexVec (n + 1)} (hl : affineLinearForm3 a ξ = 0) {ρ : ℝ}
    (hρ : 0 < ρ) : ∀ᶠ z in 𝓝 ξ, ‖affineLinearForm3 a z‖ < ρ / 4 ∧ dist z ξ < ρ / 4 := by
  have ht := (continuous_sliceForm a).tendsto ξ
  rw [hl] at ht
  have h1 : ∀ᶠ z in 𝓝 ξ, ‖affineLinearForm3 a z‖ < ρ / 4 := by
    have := ht.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  exact h1.and (Metric.ball_mem_nhds ξ (by positivity))

lemma shift_along_first_mem_ball (a z ξ : ComplexVec (n + 1)) {ρ : ℝ} (hNormLt12 : ‖affineLinearForm3 a z‖ < ρ / 4) (hDistLt8 : dist z ξ < ρ / 4)
    {t : ℂ} (ht : t ∈ ball (0 : ℂ) (ρ / 2)) : z + (t - affineLinearForm3 a z) • firstBasisVector3 ∈ ball ξ ρ := by
  rw [mem_ball, dist_eq_norm] at *
  rw [sub_zero] at ht
  calc ‖z + (t - affineLinearForm3 a z) • firstBasisVector3 - ξ‖ = ‖(z - ξ) + (t - affineLinearForm3 a z) • firstBasisVector3‖ := by congr 1; abel
    _ ≤ ‖z - ξ‖ + ‖t - affineLinearForm3 a z‖ := by rw [← norm_smul_basis_vector (n := n)]; exact norm_add_le          _ _
    _ ≤ ‖z - ξ‖ + (‖t‖ + ‖affineLinearForm3 a z‖) := by gcongr; exact norm_sub_le _ _
    _ < ρ / 4 + (ρ / 2 + ρ / 4) := by gcongr
    _ = ρ := by ring

lemma sliceForm_line_param_eq (a z : ComplexVec (n + 1)) (t : ℂ) : affineLinearForm3 a (z + (t - affineLinearForm3 a z) • firstBasisVector3) = t := by
  rw [linearForm_add_smul_basis]; ring

lemma differentiable_line_param (a z : ComplexVec (n + 1)) :
    Differentiable ℂ (fun t : ℂ => z + (t - affineLinearForm3 a z) • (firstBasisVector3 : ComplexVec (n + 1))) := by
  fun_prop

lemma bounded_div_linearForm_near (a : ComplexVec (n + 1)) {O : Set (ComplexVec (n + 1))} (hO : IsOpen O)
    {h : ComplexVec (n + 1) → ℂ} (hd : DifferentiableOn ℂ h O) (hz : ∀ η ∈ O, affineLinearForm3 a η = 0 → h η = 0)
    {ξ : ComplexVec (n + 1)} (hξ : ξ ∈ O) :
    ∃ r > 0, ∃ M : ℝ, ∀ z ∈ ball ξ r ∩ {η ∈ O | affineLinearForm3 a η ≠ 0}, ‖h z / affineLinearForm3 a z‖ ≤ M := by
  have hc : ContinuousAt h ξ := hd.continuousOn.continuousAt (hO.mem_nhds hξ)
  by_cases hl : affineLinearForm3 a ξ = 0
  · obtain ⟨R, hR, hBallSub9⟩ := Metric.isOpen_iff.mp hO ξ hξ
    obtain ⟨R', hR', hSmall21⟩ := Metric.continuousAt_iff.mp hc 1 one_pos
    set ρ := min R R' with hRhoDef
    have hρ : 0 < ρ := lt_min hR hR'
    have hball : ∀ w ∈ ball ξ ρ, w ∈ O ∧ ‖h w‖ ≤ 1 := by
      intro w hw
      refine ⟨hBallSub9 (ball_subset_ball (min_le_left _ _) hw), ?_⟩
      have := hSmall21 (lt_of_lt_of_le (mem_ball.mp hw) (min_le_right _ _))
      rw [dist_eq_norm, hz ξ hξ hl, sub_zero] at this
      exact this.le
    obtain ⟨r, hr, hBall9⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_linearForm_small_and_near a hl hρ)
    refine ⟨r, hr, 1 / (ρ / 2), fun z hz' => ?_⟩
    obtain ⟨hNormLt12, hDistLt8⟩ := hBall9 z hz'.1
    set φ : ℂ → ℂ := fun t => h (z + (t - affineLinearForm3 a z) • firstBasisVector3) with hφ
    have hmem := fun t (ht : t ∈ ball (0 : ℂ) (ρ / 2)) => shift_along_first_mem_ball a z ξ hNormLt12 hDistLt8 ht
    have hPhiDiff : DifferentiableOn ℂ φ (ball 0 (ρ / 2)) :=
      (hd.mono (fun w hw => (hball w hw).1)).comp (differentiable_line_param a z).differentiableOn hmem
    have hPhiZero : φ 0 = 0 := by
      apply hz _ (hball _ (hmem 0 (mem_ball_self (by positivity)))).1
      exact sliceForm_line_param_eq a z 0
    have hmaps : MapsTo φ (ball 0 (ρ / 2)) (closedBall (φ 0) 1) := by
      intro t ht
      rw [mem_closedBall, hPhiZero, dist_zero_right]
      exact (hball _ (hmem t ht)).2
    have hMemBall10 : affineLinearForm3 a z ∈ ball (0 : ℂ) (ρ / 2) := by
      rw [mem_ball, dist_zero_right]; linarith
    have key := Complex.norm_dslope_le_div_of_mapsTo_ball hPhiDiff hmaps hMemBall10
    rw [dslope_of_ne _ hz'.2.2, slope_def_module, hPhiZero, sub_zero, sub_zero] at key
    have hPhiRatio : φ (affineLinearForm3 a z) = h z := by simp [hφ]
    rw [hPhiRatio, smul_eq_mul, inv_mul_eq_div] at key
    exact key
  · have hq : ContinuousAt (fun η => h η / affineLinearForm3 a η) ξ := hc.div (continuous_sliceForm a).continuousAt hl
    have hEventuallyLt : ∀ᶠ z in 𝓝 ξ, ‖h z / affineLinearForm3 a z‖ < ‖h ξ / affineLinearForm3 a ξ‖ + 1 :=
      hq.norm.eventually (gt_mem_nhds (by linarith))
    obtain ⟨r, hr, hBall9⟩ := Metric.eventually_nhds_iff_ball.mp hEventuallyLt
    exact ⟨r, hr, _, fun z hz' => (hBall9 z hz'.1).le⟩

lemma exists_holomorphic_quotient (hDivision3 : L2RiemannExtension) (a : ComplexVec (n + 1)) {O : Set (ComplexVec (n + 1))} (hO : IsOpen O)
    {h : ComplexVec (n + 1) → ℂ} (hd : DifferentiableOn ℂ h O) (hz : ∀ η ∈ O, affineLinearForm3 a η = 0 → h η = 0) :
    ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, h η = affineLinearForm3 a η * G η := by
  have hQuotDiff : DifferentiableOn ℂ (fun η => h η / affineLinearForm3 a η) {η ∈ O | affineLinearForm3 a η ≠ 0} := by
    have : DifferentiableOn ℂ (fun η => h η * (affineLinearForm3 a η)⁻¹) {η ∈ O | affineLinearForm3 a η ≠ 0} :=
      (hd.mono (sep_subset _ _)).mul
        ((differentiable_sliceForm a).differentiableOn.inv (fun η hη => hη.2))
    simpa only [div_eq_mul_inv] using this
  obtain ⟨G, hG, hFactorEq20⟩ := hDivision3 (n + 1) O (affineLinearForm3 a) (fun η => h η / affineLinearForm3 a η) hO
    (differentiable_sliceForm a).differentiableOn (fun ξ hξ => mem_closure_linearForm_ne_zero a hO hξ) hQuotDiff (by
      intro ξ hξ
      obtain ⟨r, hr, M, hM⟩ := bounded_div_linearForm_near a hO hd hz hξ
      refine ⟨r, hr, ?_⟩
      calc ∫⁻ z in ball ξ r ∩ {η ∈ O | affineLinearForm3 a η ≠ 0}, ‖h z / affineLinearForm3 a z‖ₑ ^ 2
          ≤ ∫⁻ _ in ball ξ r ∩ {η ∈ O | affineLinearForm3 a η ≠ 0}, ENNReal.ofReal M ^ 2 := by
            apply setLIntegral_mono measurable_const
            intro z hz'
            gcongr
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hM z hz')
        _ < ⊤ := by
            rw [setLIntegral_const]
            exact ENNReal.mul_lt_top (by simp)
              (lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top))
  refine ⟨G, hG, fun η hη => ?_⟩
  have := continuousOn_eq_zero_of_off_zeros a hO (G := fun η => h η - affineLinearForm3 a η * G η)
    (hd.continuousOn.sub ((continuous_sliceForm a).continuousOn.mul hG.continuousOn))
    (fun η hη hl => by
      show h η - affineLinearForm3 a η * G η = 0
      rw [hFactorEq20 ⟨hη, hl⟩]
      field_simp
      ring) hη
  exact sub_eq_zero.mp this

lemma eventually_zero_of_all_power_divisible (a : ComplexVec (n + 1)) {O : Set (ComplexVec (n + 1))} (hO : IsOpen O)
    {h : ComplexVec (n + 1) → ℂ}
    (hFactor49 : ∀ u : ℕ, ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, h η = affineLinearForm3 a η ^ u * G η)
    {ξ : ComplexVec (n + 1)} (hξ : ξ ∈ O) (hl : affineLinearForm3 a ξ = 0) : ∀ᶠ η in 𝓝 ξ, h η = 0 := by
  obtain ⟨R, hR, hBallSub9⟩ := Metric.isOpen_iff.mp hO ξ hξ
  have hd : DifferentiableOn ℂ h O := by
    obtain ⟨G, hG, hFactorEq20⟩ := hFactor49 0
    exact hG.congr (fun η hη => by simpa using hFactorEq20 η hη)
  filter_upwards [eventually_linearForm_small_and_near a hl hR] with z ⟨hNormLt12, hDistLt8⟩
  set φ : ℂ → ℂ := fun t => h (z + (t - affineLinearForm3 a z) • firstBasisVector3) with hφ
  have hmem := fun t (ht : t ∈ ball (0 : ℂ) (R / 2)) => hBallSub9 (shift_along_first_mem_ball a z ξ hNormLt12 hDistLt8 ht)
  have hφa : AnalyticOnNhd ℂ φ (ball 0 (R / 2)) :=
    (hd.comp (differentiable_line_param a z).differentiableOn hmem).analyticOnNhd isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) (R / 2) := mem_ball_self (by positivity)
  have htop : analyticOrderAt φ 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.mpr (fun u => ?_)
    rw [natCast_le_analyticOrderAt (hφa 0 h0)]
    obtain ⟨G, hG, hFactorEq20⟩ := hFactor49 u
    refine ⟨fun t => G (z + (t - affineLinearForm3 a z) • firstBasisVector3),
      (hG.comp (differentiable_line_param a z).differentiableOn hmem).analyticOnNhd isOpen_ball 0 h0, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds h0] with t ht
    simp only [hφ, sub_zero, smul_eq_mul]
    rw [hFactorEq20 _ (hmem t ht), sliceForm_line_param_eq]
  rw [analyticOrderAt_eq_top] at htop
  have hEqZero6 := hφa.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℂ) (R / 2)).isPreconnected h0 htop
  have hMemBall10 : affineLinearForm3 a z ∈ ball (0 : ℂ) (R / 2) := by
    rw [mem_ball, dist_zero_right]; linarith
  have := hEqZero6 hMemBall10
  simpa [hφ] using this

lemma eval_aeval9 {m : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (F : Fin (n + 1) → MvPolynomial (Fin m) ℂ)
    (η : ComplexVec m) : MvPolynomial.eval η (MvPolynomial.aeval F P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval η (F i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

lemma exists_linearForm_zero_discriminant_ne_zero {X : Type} (U : BranchedDomain X (n + 1)) (a : ComplexVec (n + 1))
    (hDeltaNe19 : (U.slice a).Δ ≠ 0) : ∃ ξ : ComplexVec (n + 1), affineLinearForm3 a ξ = 0 ∧ MvPolynomial.eval ξ U.Δ ≠ 0 := by
  obtain ⟨η, hη⟩ : ∃ η : ComplexVec n, MvPolynomial.eval η (U.slice a).Δ ≠ 0 := by
    by_contra hEvalEq69
    push Not at hEvalEq69
    exact hDeltaNe19 (MvPolynomial.funext (fun η => by simpa using hEvalEq69 η))
  refine ⟨Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η, by simp [affineLinearForm3], ?_⟩
  convert hη using 1
  simp only [BranchedDomain.slice]
  rw [eval_aeval9]
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

end slice_division_holds

theorem slice_division_holds : SliceDivisionImplication := by
  intro l n X _ U a f hU hf
  obtain ⟨hpc, hcard, -, hloc, hLocal, -, -, hcomp⟩ := l.hAddition3 (n + 1) X U hU
  have hTripleForm : ∀ x, U.linearForm9 a x = slice_division_holds.affineLinearForm3 a (U.p x) := fun x => rfl
  have hLocalChart : ∀ x ∈ U.Ω, ∃ O σ, U.IsLocalSection O σ ∧ U.p x ∈ O ∧ σ (U.p x) = x := by
    intro x hx
    obtain ⟨O, σ, hs, h1, h2, -⟩ := (hLocal f).1 hf x hx
    exact ⟨O, σ, hs, h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hz x hx
    obtain ⟨O, σ, hs, h1, h2⟩ := hLocalChart x hx
    have := slice_division_holds.continuousOn_eq_zero_of_off_zeros a hs.1 (G := f ∘ σ) (hf O σ hs).continuousOn
      (fun η hη hl => by
        have h3 := hz (σ η) (hs.2.2 η hη).1
        rw [hTripleForm, (hs.2.2 η hη).2] at h3
        exact (mul_eq_zero.mp h3).resolve_left hl) h1
    simpa [h2] using this
  · intro hDeltaNe19
    have hFactor : ∀ O σ, U.IsLocalSection O σ →
        ∃ G, DifferentiableOn ℂ G O ∧ ∀ η ∈ O, f (σ η) = slice_division_holds.affineLinearForm3 a η * G η := by
      intro O σ hs
      refine slice_division_holds.exists_holomorphic_quotient l.stepBound4 a hs.1 (hf O σ hs) (fun η hη hl => ?_)
      refine hDeltaNe19 _ ⟨(hs.2.2 η hη).1, ?_⟩
      rw [(hs.2.2 η hη).2]
      exact sub_eq_zero.mp hl
    set S' : Set X := {y | y ∈ U.Ω ∧ U.linearForm9 a y ≠ 0} with hS'
    have hSubset : S' ⊆ U.Ω := fun y hy => hy.1
    let g : X → ℂ := fun x => limUnder (𝓝[S'] x) (fun y => f y / U.linearForm9 a y)
    have hg : ∀ O σ, U.IsLocalSection O σ → ∀ G, DifferentiableOn ℂ G O →
        (∀ η ∈ O, f (σ η) = slice_division_holds.affineLinearForm3 a η * G η) → ∀ ξ ∈ O, g (σ ξ) = G ξ := by
      intro O σ hs G hG hFactorEq20 ξ hξ
      have hx := hs.2.2 ξ hξ
      have : (𝓝[S'] (σ ξ)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot]
        have hCont := slice_division_holds.mem_closure_linearForm_ne_zero a hs.1 hξ
        have hc : ContinuousWithinAt σ {η ∈ O | slice_division_holds.affineLinearForm3 a η ≠ 0} ξ :=
          (hs.2.1 ξ hξ).mono (sep_subset _ _)
        refine closure_mono ?_ (hc.mem_closure_image hCont)
        rintro _ ⟨η, ⟨h1, h2⟩, rfl⟩
        exact ⟨(hs.2.2 η h1).1, by rw [hTripleForm, (hs.2.2 η h1).2]; exact h2⟩
      apply Filter.Tendsto.limUnder_eq
      have hTendstoP : Tendsto U.p (𝓝[U.Ω] (σ ξ)) (𝓝 ξ) := by
        have := hpc (σ ξ) hx.1
        rw [ContinuousWithinAt, hx.2] at this
        exact this
      have hTendstoG : Tendsto (G ∘ U.p) (𝓝[U.Ω] (σ ξ)) (𝓝 (G ξ)) :=
        ((hG.continuousOn.continuousAt (hs.1.mem_nhds hξ)).tendsto).comp hTendstoP
      refine (hTendstoG.mono_left (nhdsWithin_mono _ hSubset)).congr' ?_
      have h1 : ∀ᶠ y in 𝓝[U.Ω] (σ ξ), σ (U.p y) = y := hloc O σ hs ξ hξ
      have h2 : ∀ᶠ y in 𝓝[U.Ω] (σ ξ), U.p y ∈ O := hTendstoP (hs.1.mem_nhds hξ)
      filter_upwards [nhdsWithin_mono _ hSubset h1, nhdsWithin_mono _ hSubset h2, self_mem_nhdsWithin]
        with y hy1 hy2 hyNe6
      have e := hFactorEq20 _ hy2
      rw [hy1] at e
      have hTripleNe : U.linearForm9 a y ≠ 0 := hyNe6.2
      rw [Function.comp_apply, eq_div_iff hTripleNe, e, hTripleForm]
      ring
    refine ⟨g, fun O σ hs => ?_, fun x hx => ?_⟩
    · obtain ⟨G, hG, hFactorEq20⟩ := hFactor O σ hs
      exact hG.congr (fun ξ hξ => hg O σ hs G hG hFactorEq20 ξ hξ)
    · obtain ⟨O, σ, hs, h1, h2⟩ := hLocalChart x hx
      obtain ⟨G, hG, hFactorEq20⟩ := hFactor O σ hs
      have e1 := hFactorEq20 _ h1
      have e2 := hg O σ hs G hG hFactorEq20 _ h1
      rw [h2] at e1 e2
      rw [e1, e2, hTripleForm]
  · intro hDeltaNe19 hFactor49 x0 hx0
    by_contra hTripleNe
    set V : BranchedDomain X (n + 1) := ⟨connectedComponentIn U.Ω x0, U.p, U.Δ⟩ with hVDef
    have hV : V.IsConnectedFiniteCover := hcomp x0 hx0
    obtain ⟨-, hCard, -, -, -, -, hComp23, -⟩ := l.hAddition3 (n + 1) X V hV.1
    have hSubOmega : V.Ω ⊆ U.Ω := connectedComponentIn_subset _ _
    have hx0Mem3 : x0 ∈ V.Ω := mem_connectedComponentIn hx0
    obtain ⟨ξ, hXiMem, hXiSpec⟩ := slice_division_holds.exists_linearForm_zero_discriminant_ne_zero U a hDeltaNe19
    have hVNonzero : V.indexWeight ≠ 0 := by
      rw [← hCard (U.p x0) (hU.2.1 x0 hx0)]
      exact ((Set.ncard_pos (hV.1.2.2.2 _)).mpr ⟨x0, hx0Mem3, Set.mem_singleton _⟩).ne'
    obtain ⟨y, hyV, hyp⟩ : (V.stableLead ξ).Nonempty :=
      Set.nonempty_of_ncard_ne_zero (by rw [hCard ξ hXiSpec]; exact hVNonzero)
    have hyp' : U.p y = ξ := hyp
    obtain ⟨O, σ, hs, h1, h2⟩ := hLocalChart y (hSubOmega hyV)
    rw [hyp'] at h1 h2
    have hFactorPow : ∀ u : ℕ, ∃ G, DifferentiableOn ℂ G O ∧
        ∀ η ∈ O, (f ∘ σ) η = slice_division_holds.affineLinearForm3 a η ^ u * G η := by
      intro u
      obtain ⟨g, hg, hgEq⟩ := hFactor49 u
      refine ⟨g ∘ σ, hg O σ hs, fun η hη => ?_⟩
      have := hgEq _ (hs.2.2 η hη).1
      rw [hTripleForm, (hs.2.2 η hη).2] at this
      exact this
    have hEqZero6 := slice_division_holds.eventually_zero_of_all_power_divisible a hs.1 hFactorPow h1 hXiMem
    obtain ⟨r, hr, hBall9⟩ := Metric.eventually_nhds_iff_ball.mp (hEqZero6.and (hs.1.mem_nhds h1))
    have hImageSubV : σ '' ball ξ r ⊆ V.Ω := by
      have hpre : IsPreconnected (σ '' ball ξ r) :=
        (convex_ball ξ r).isPreconnected.image σ (hs.2.1.mono (fun η hη => (hBall9 η hη).2))
      have hImageSubU : σ '' ball ξ r ⊆ U.Ω := by
        rintro _ ⟨η, hη, rfl⟩
        exact (hs.2.2 η (hBall9 η hη).2).1
      have := hpre.subset_connectedComponentIn ⟨ξ, mem_ball_self hr, h2⟩ hImageSubU
      rwa [← connectedComponentIn_eq hyV] at this
    have hvol : 0 < volume (V.p '' {x ∈ V.Ω | f x = 0}) := by
      refine lt_of_lt_of_le (Metric.measure_ball_pos volume ξ hr) (measure_mono ?_)
      intro η hη
      exact ⟨σ η, ⟨hImageSubV ⟨η, hη, rfl⟩, (hBall9 η hη).1⟩, (hs.2.2 η (hBall9 η hη).2).2⟩
    have hVHolo : V.IsRegularAlong f := fun O' σ' hs' => hf O' σ'
      ⟨hs'.1, hs'.2.1, fun η hη => ⟨hSubOmega (hs'.2.2 η hη).1, (hs'.2.2 η hη).2⟩⟩
    exact hvol.ne' (hComp23 isPreconnected_connectedComponentIn f hVHolo ⟨x0, hx0Mem3, hTripleNe⟩).2

end ArithmeticCore.MilnorWood2.Count2
