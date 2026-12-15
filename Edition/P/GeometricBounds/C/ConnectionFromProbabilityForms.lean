/- Reading edition
Defines an orbit kernel from a bounded antisymmetric cocycle and a connection form from
probability weights of local sections, proving base change and deck invariance to assemble
a connection.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Order

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]
  [MulAction G T]

private def orbitKernel (c : T → T → ℝ) (t₀ b : T) (i j : G) : ℝ := cyclicSum c b (i • t₀) (j • t₀)

private lemma abs_orbit_kernel_le_one {c : T → T → ℝ} (hc : OrderKernel c) (t₀ b : T) (i j : G) :
    |orbitKernel c t₀ b i j| ≤ 1 :=
  (hc.bound _ _ _).trans (by norm_num)

private lemma orbit_kernel_antisymm {c : T → T → ℝ} (hc : OrderKernel c) (t₀ b : T) (i j : G) :
    orbitKernel c t₀ b i j = -orbitKernel c t₀ b j i := by
  simp only [orbitKernel, cyclicSum]
  rw [hc.anti b (i • t₀), hc.anti (i • t₀) (j • t₀), hc.anti (j • t₀) b]
  ring

private lemma orbit_kernel_area_bound {c : T → T → ℝ} (hc : OrderKernel c) (t₀ b : T) :
    HasFiniteKernelAreaBound (orbitKernel (G := G) c t₀ b) := by
  intro k x v hWitness
  have hReSum : ∑ i, (v i).re = 0 := by rw [← Complex.re_sum, hWitness, Complex.zero_re]
  have hImSum : ∑ i, (v i).im = 0 := by rw [← Complex.im_sum, hWitness, Complex.zero_im]
  have e1 : ∑ i, ∑ j, c b (x i • t₀) * (v i).re * (v j).im = 0 := by
    simp [← Finset.mul_sum, hImSum]
  have e2 : ∑ i, ∑ j, c (x j • t₀) b * (v i).re * (v j).im = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, ← Finset.mul_sum, hReSum]
  have key : ∑ i, ∑ j, orbitKernel c t₀ b (x i) (x j) * (v i).re * (v j).im =
      ∑ i, ∑ j, c (x i • t₀) (x j • t₀) * (v i).re * (v j).im := by
    simp only [orbitKernel, cyclicSum, add_mul, Finset.sum_add_distrib, e1, e2, zero_add, add_zero]
  rw [key]
  exact hc.lowDegreePacking k (fun i => x i • t₀) v hWitness

private lemma orbit_kernel_base_change {c : T → T → ℝ} (hc : OrderKernel c) (t₀ b b' : T) (i j : G) :
    orbitKernel c t₀ b i j + (c (j • t₀) b' - c (j • t₀) b) - (c (i • t₀) b' - c (i • t₀) b) =
      orbitKernel c t₀ b' i j := by
  simp only [orbitKernel, cyclicSum]
  rw [hc.anti b (i • t₀), hc.anti b' (i • t₀)]
  ring

private lemma orbit_kernel_translate {c : T → T → ℝ} (hInvariant33 : ∀ (g : G) s t, c (g • s) (g • t) = c s t)
    (t₀ b : T) (g i j : G) : orbitKernel c t₀ b (g * i) (g * j) = orbitKernel c t₀ (g⁻¹ • b) i j := by
  have h1 := hInvariant33 g (g⁻¹ • b) (i • t₀)
  have h2 := hInvariant33 g (j • t₀) (g⁻¹ • b)
  rw [smul_inv_smul] at h1 h2
  simp only [orbitKernel, cyclicSum, mul_smul, h1, h2, hInvariant33]

private lemma laplacian_congr_eventually {f f' : ℂ → ℝ} {t : ℂ} (h : f =ᶠ[𝓝 t] f') : laplacian f t = laplacian f' t := by
  simp only [laplacian, h.fderiv.fderiv_eq]

private lemma curl_congr_eventually {a a' : ℂ → ℂ →L[ℝ] ℝ} {t : ℂ} (h : a =ᶠ[𝓝 t] a') :
    curl a t = curl a' t := by
  simp only [curl, h.fderiv_eq]

section Data
variable {C : BranchedDomain X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}

private lemma local_section_probability_data (hL : CurveLiftedSectionFacts) (hD : IsPositivitySetup G C π c s L) {O : Set ℂ} {τ : ℂ → Z}
    (hτ : IsLocalSection2 (C.pull π) O τ) :
    IsRegularFamily O (fun (g : G) t => s (g⁻¹ • τ t)) ∧ (∀ t ∈ O, ∃ g : G, s (g⁻¹ • τ t) ≠ 0) ∧
      ∀ t ∈ O, fiberNormSq π s (π (τ t)) = sumNormSq (fun (g : G) t => s (g⁻¹ • τ t)) t := by
  obtain ⟨-, -, -, -, h⟩ := hL X Z G C π hD.patchState hD.principal
  obtain ⟨-, -, -, hSumData⟩ := h O τ hτ
  obtain ⟨hF, hsum⟩ := hSumData s L hD.hDense12 hD.cont
  refine ⟨hF, fun t ht => ?_, hsum⟩
  obtain ⟨hSMem, hp⟩ := hτ.2.2 t ht
  obtain ⟨z, hz, hs⟩ := hD.alive (point2 t) (π (τ t)) ⟨hSMem, hp⟩
  obtain ⟨g, hg, -⟩ := hD.principal.trans (τ t) z hSMem hz
  exact ⟨g⁻¹, by rwa [inv_inv, hg]⟩

omit [TopologicalSpace X] in
private lemma lift_coordinate_eq {O : Set ℂ} {τ : ℂ → Z} (hτ : IsLocalSection2 (C.pull π) O τ) {t : ℂ} (ht : t ∈ O) :
    C.p (π (τ t)) 0 = t :=
  congrFun (hτ.2.2 t ht).2 0

variable {t₀ : T} {u : Z → T → ℝ}

private lemma potential_shift (hL : CurveLiftedSectionFacts) (hC : ProbabilityFormEstimates) (hD : IsPositivitySetup G C π c s L)
    (hU : IsEquivariantPotential G C π c s t₀ u) (z : Z) (b b' : T) (m : ℝ) (hz : π z ∈ C.Ω)
    (hm : ∀ t, c t b' = c t b + m) : u z b' = u z b + m := by
  obtain ⟨-, -, -, hex, -⟩ := hL X Z G C π hD.patchState hD.principal
  obtain ⟨O, τ, hτ, hO, hTEq⟩ := hex z hz
  generalize C.p (π z) 0 = t at hO hTEq
  subst hTEq
  obtain ⟨hF, hNonzero, hDecay6⟩ := local_section_probability_data hL hD hτ
  have h1 := ((hC G O _ hF hNonzero).2.1 t hO).tsum_eq
  have hp : ∀ g : G, ‖s (g⁻¹ • τ t)‖ ^ 2 / fiberNormSq π s (π (τ t)) =
      normalizedNormSq (fun (g : G) t => s (g⁻¹ • τ t)) t g := by
    intro g
    rw [hDecay6 t hO]
    rfl
  have hsub := hU.sub (τ t) b b' hz
  simp only [hm, add_sub_cancel_left, hp, tsum_mul_left, h1, mul_one] at hsub
  linarith

private def connectionForm (c : T → T → ℝ) (s : Z → ℂ) (t₀ : T) (u : Z → T → ℝ) (τ : ℂ → Z) (b : T)
    (t : ℂ) : ℂ →L[ℝ] ℝ :=
  probabilityPairingDifferential (orbitKernel (G := G) c t₀ b) (normalizedNormSq fun (g : G) t => s (g⁻¹ • τ t)) t -
    fderiv ℝ (fun w => u (τ w) b) t

private lemma connection_form_base_change (hL : CurveLiftedSectionFacts) (hC : ProbabilityFormEstimates) (hD : IsPositivitySetup G C π c s L)
    (hU : IsEquivariantPotential G C π c s t₀ u) {O : Set ℂ} {τ : ℂ → Z} (hτ : IsLocalSection2 (C.pull π) O τ) {t : ℂ}
    (ht : t ∈ O) (b b' : T) : connectionForm (G := G) c s t₀ u τ b' t = connectionForm (G := G) c s t₀ u τ b t := by
  obtain ⟨hF, hNonzero, hDecay6⟩ := local_section_probability_data hL hD hτ
  set κ : G → ℝ := fun g => c (g • t₀) b' - c (g • t₀) b
  have hκ : ∀ g, |κ g| ≤ 1 / 2 + |c b' b| := by
    intro g
    have h1 := hD.orderLaws.bound (g • t₀) b' b
    have h2 : κ g = cyclicSum c (g • t₀) b' b - c b' b := by
      simp only [κ, cyclicSum]
      rw [hD.orderLaws.anti b (g • t₀)]
      ring
    rw [h2]
    exact (abs_sub _ _).trans (by linarith)
  obtain ⟨-, -, -, hconn⟩ := hC G O _ hF hNonzero
  have hg := ((hconn _ (abs_orbit_kernel_le_one hD.orderLaws t₀ b)).2 t ht).2.1 κ _ hκ
  have hKernelEq : (fun i j => orbitKernel c t₀ b i j + κ j - κ i) = orbitKernel c t₀ b' := by
    funext i j
    exact orbit_kernel_base_change hD.orderLaws t₀ b b' i j
  rw [hKernelEq] at hg
  have hLogEq : mean2 κ (normalizedNormSq fun (g : G) t => s (g⁻¹ • τ t)) =ᶠ[𝓝 t] fun w => u (τ w) b' - u (τ w) b := by
    filter_upwards [hτ.1.mem_nhds ht] with w hw
    rw [hU.sub (τ w) b b' (hτ.2.2 w hw).1, hDecay6 w hw]
    rfl
  have hdu : ∀ b, DifferentiableAt ℝ (fun w => u (τ w) b) t := fun b =>
    ((hU.smooth O τ b hτ).differentiableOn (by norm_num)).differentiableAt (hτ.1.mem_nhds ht)
  simp only [connectionForm]
  rw [hg, hLogEq.fderiv_eq, fderiv_fun_sub (hdu b') (hdu b)]
  abel

private lemma connection_form_deck_invariance (hD : IsPositivitySetup G C π c s L) (hU : IsEquivariantPotential G C π c s t₀ u) {O : Set ℂ}
    {τ τ' : ℂ → Z} (hτ : IsLocalSection2 (C.pull π) O τ) {g : G} {t : ℂ} (ht : t ∈ O)
    (h : ∀ᶠ w in 𝓝 t, τ' w = g • τ w) (b : T) :
    connectionForm (G := G) c s t₀ u τ' b t = connectionForm (G := G) c s t₀ u τ (g⁻¹ • b) t := by
  have hf : ∀ w, τ' w = g • τ w → ∀ k : G, s (k⁻¹ • τ' w) = s ((g⁻¹ * k)⁻¹ • τ w) := by
    intro w hw k
    rw [hw, mul_inv_rev, inv_inv, mul_smul]
  have hp : ∀ w, τ' w = g • τ w → ∀ k : G, normalizedNormSq (fun (k : G) t => s (k⁻¹ • τ' t)) w k =
      normalizedNormSq (fun (k : G) t => s (k⁻¹ • τ t)) w (g⁻¹ * k) := by
    intro w hw k
    simp only [normalizedNormSq, sumNormSq, hf w hw]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun k => ‖s (k⁻¹ • τ w)‖ ^ 2)
  have hconn : probabilityPairingDifferential (orbitKernel c t₀ b) (normalizedNormSq fun (k : G) t => s (k⁻¹ • τ' t)) t =
      probabilityPairingDifferential (orbitKernel c t₀ (g⁻¹ • b)) (normalizedNormSq fun (k : G) t => s (k⁻¹ • τ t)) t := by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [h] with w hw
    simp only [hp t h.self_of_nhds, hp w hw]
    rw [← (Equiv.mulLeft g).tsum_eq]
    refine tsum_congr fun i => ?_
    rw [← (Equiv.mulLeft g).tsum_eq]
    refine tsum_congr fun j => ?_
    simp [orbit_kernel_translate hD.compose2]
  have hu : (fun w => u (τ' w) b) =ᶠ[𝓝 t] fun w => u (τ w) (g⁻¹ • b) := by
    filter_upwards [h, hτ.1.mem_nhds ht] with w hw hWMem3
    have := hU.inv g (τ w) (g⁻¹ • b) (hτ.2.2 w hWMem3).1
    rwa [smul_inv_smul, ← hw] at this
  simp only [connectionForm, hconn, hu.fderiv_eq]

end Data

theorem connection_from_probability_forms : ConnectionFromProbabilityForms := by
  intro hL hC X Z G T _ _ _ _ _ C π c s L t₀ u hD hU
  classical
  let w : X → ℝ := fun x => Real.log (fiberNormSq π s x)
  let SharpDegreeWitness : X → (ℂ → Z) → Prop := fun x τ =>
    ∃ O, IsLocalSection2 (C.pull π) O τ ∧ C.p x 0 ∈ O ∧ π (τ (C.p x 0)) = x
  let μ : X → ℝ := fun x =>
    if h : ∃ τ, SharpDegreeWitness x τ then laplacian (fun t => w (π (h.choose t))) (C.p x 0) else 0
  let a : X → ℂ →L[ℝ] ℝ := fun x =>
    if h : ∃ τ, SharpDegreeWitness x τ then connectionForm (G := G) c s t₀ u h.choose t₀ (C.p x 0) else 0
  have key : ∀ O τ, IsLocalSection2 (C.pull π) O τ → ∀ t ∈ O,
      μ (π (τ t)) = laplacian (fun t => w (π (τ t))) t ∧ a (π (τ t)) = connectionForm (G := G) c s t₀ u τ t₀ t := by
    intro O τ hτ t ht
    have hx := lift_coordinate_eq hτ ht
    have h : ∃ τ', SharpDegreeWitness (π (τ t)) τ' := ⟨τ, O, hτ, by rw [hx]; exact ht, by rw [hx]⟩
    obtain ⟨O', hτ', ht', hπ⟩ := h.choose_spec
    rw [hx] at ht' hπ
    obtain ⟨-, -, -, -, hPrincipal⟩ := hL X Z G C π hD.patchState hD.principal
    obtain ⟨g, hg⟩ := ((hPrincipal O' _ hτ').2.2.1 O τ t hτ ht' ht hπ.symm)
    refine ⟨?_, ?_⟩
    · simp only [μ, h, ↓reduceDIte, hx]
      refine laplacian_congr_eventually ?_
      filter_upwards [hg] with v hWitness
      rw [hWitness, hD.principal.inv]
    · simp only [a, h, ↓reduceDIte, hx]
      rw [connection_form_deck_invariance hD hU hτ' ht' hg, connection_form_base_change hL hC hD hU hτ' ht' t₀ (g⁻¹ • t₀)]
  refine ⟨μ, a, hU.inv, fun z b b' m hz hm => potential_shift hL hC hD hU z b b' m hz hm,
    fun O τ hτ => ?_⟩
  obtain ⟨hF, hNonzero, hDecay6⟩ := local_section_probability_data hL hD hτ
  obtain ⟨hFiber, -, -, hconn⟩ := hC G O _ hF hNonzero
  set p := normalizedNormSq fun (g : G) t => s (g⁻¹ • τ t)
  have hw : EqOn (fun t => w (π (τ t))) (fun t => Real.log (sumNormSq (fun (g : G) t => s (g⁻¹ • τ t)) t)) O :=
    fun t ht => by simp only [w, hDecay6 t ht]
  have hu : ∀ b, ContDiffOn ℝ 2 (fun t => u (τ t) b) O := fun b => hU.smooth O τ b hτ
  have hc0 := hconn _ (abs_orbit_kernel_le_one hD.orderLaws t₀ t₀)
  have hContDiff : ContDiffOn ℝ 1 (connectionForm (G := G) c s t₀ u τ t₀) O :=
    hc0.1.sub ((hu t₀).fderiv_of_isOpen hτ.1 (by norm_num))
  refine ⟨hFiber.congr hw, hContDiff.congr fun t ht => (key O τ hτ t ht).2,
    fun b => (hu b).of_le (by norm_num), fun t ht => ⟨(key O τ hτ t ht).1, ?_, fun b => ?_⟩⟩
  · have hDerivEq : laplacian (fun t => w (π (τ t))) t = laplacian (fun t => Real.log (sumNormSq (fun (g : G) t => s (g⁻¹ • τ t)) t)) t :=
      laplacian_congr_eventually (hw.eventuallyEq_of_mem (hτ.1.mem_nhds ht))
    have ha : curl (fun t => a (π (τ t))) t = curl (connectionForm (G := G) c s t₀ u τ t₀) t :=
      curl_congr_eventually (Filter.eventuallyEq_of_mem (hτ.1.mem_nhds ht) fun v hWitness => (key O τ hτ v hWitness).2)
    have hA : DifferentiableAt ℝ (probabilityPairingDifferential (orbitKernel (G := G) c t₀ t₀) p) t :=
      (hc0.1.differentiableOn one_ne_zero).differentiableAt (hτ.1.mem_nhds ht)
    have hB : DifferentiableAt ℝ (fderiv ℝ fun w => u (τ w) t₀) t :=
      (((hu t₀).fderiv_of_isOpen hτ.1 (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        one_ne_zero).differentiableAt (hτ.1.mem_nhds ht)
    have hsymm := ((hu t₀).contDiffAt (hτ.1.mem_nhds ht)).isSymmSndFDerivAt
      (by simp [minSmoothness_of_isRCLikeNormedField])
    have hDerivEqKer : curl (connectionForm (G := G) c s t₀ u τ t₀) t = curl (probabilityPairingDifferential (orbitKernel (G := G) c t₀ t₀) p) t := by
      have : connectionForm (G := G) c s t₀ u τ t₀ = fun v => probabilityPairingDifferential (orbitKernel (G := G) c t₀ t₀) p v -
          fderiv ℝ (fun w => u (τ w) t₀) v := rfl
      rw [this, curl, fderiv_fun_sub hA hB]
      simp only [sub_apply, curl, hsymm 1 Complex.I]
      ring
    rw [(key O τ hτ t ht).1, ha, hDerivEqKer, hDerivEq]
    exact ((hc0.2 t ht).2.2 (orbit_kernel_antisymm hD.orderLaws t₀ t₀) (orbit_kernel_area_bound hD.orderLaws t₀ t₀))
  · rw [(key O τ hτ t ht).1, (key O τ hτ t ht).2, ← connection_form_base_change hL hC hD hU hτ ht t₀ b,
      laplacian_congr_eventually (hw.eventuallyEq_of_mem (hτ.1.mem_nhds ht))]
    have := ((hconn _ (abs_orbit_kernel_le_one hD.orderLaws t₀ b)).2 t ht).1
    simpa [connectionForm] using this

end ArithmeticCore.MilnorWood2.Order
