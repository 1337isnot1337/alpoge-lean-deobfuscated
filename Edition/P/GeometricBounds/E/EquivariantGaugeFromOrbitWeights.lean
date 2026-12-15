/- Reading edition
Constructs an invariant gauge by averaging kernel differences against normalized orbit
weights and combining local choices of reference points using a smooth partition of unity.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec)

variable {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z] [MulAction G T]

private lemma pointToModel_apply_zero (ξ : ComplexVec 1) : point2 (ξ 0) = ξ :=
  funext fun j => by rw [Subsingleton.elim j 0]; rfl

private def orbitProbability (π : Z → X) (s : Z → ℂ) (z : Z) (h : G) : ℝ := ‖s (h⁻¹ • z)‖ ^ 2 / fiberNormSq π s (π z)

private def weightedDifference (c : T → T → ℝ) (t₀ b β : T) (p : G → ℝ) : ℝ := ∑' h : G, (c (h • t₀) b - c (h • t₀) β) * p h

open Classical in
private def localOrbitLabel (G : Type) [Group G] [MulAction G Z] [MulAction G T] (C : BranchedDomain X 1) (π : Z → X)
    (τ : Fin C.indexWeight → ℂ → Z) (t₀ : T) (z : Z) : T :=
  if hz : ∃ q : G × Fin C.indexWeight, q.1 • τ q.2 (C.p (π z) 0) = z then (Classical.choose hz).1 • t₀ else t₀

private lemma abs_kernel_difference_le {c : T → T → ℝ} (hc : OrderKernel c) (r b β : T) :
    |c r b - c r β| ≤ 1 / 2 + |c b β| := by
  have h1 := hc.bound r b β
  have h2 := hc.anti β r
  have h3 : c r b - c r β = cyclicSum c r b β - c b β := by unfold cyclicSum; linarith
  rw [h3]
  exact (abs_sub _ _).trans (by linarith)

omit [TopologicalSpace X] [TopologicalSpace Z] in
private lemma orbit_probability_nonneg (π : Z → X) (s : Z → ℂ) (z : Z) (h : G) : 0 ≤ orbitProbability π s z h :=
  div_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

private lemma summable_weighted_orbit_difference {c : T → T → ℝ} (hc : OrderKernel c) (t₀ b β : T) {p : G → ℝ}
    (hp : HasSum p 1) (hp0 : ∀ h, 0 ≤ p h) : Summable fun h : G => (c (h • t₀) b - c (h • t₀) β) * p h := by
  refine Summable.of_norm_bounded (hp.summable.mul_left (1 / 2 + |c b β|)) fun h => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp0 h)]
  exact mul_le_mul_of_nonneg_right (abs_kernel_difference_le hc _ _ _) (hp0 h)

private lemma orbit_differences_sub {c : T → T → ℝ} (hc : OrderKernel c) (t₀ b b' β : T) {p : G → ℝ}
    (hp : HasSum p 1) (hp0 : ∀ h, 0 ≤ p h) :
    weightedDifference c t₀ b' β p - weightedDifference c t₀ b β p = ∑' h : G, (c (h • t₀) b' - c (h • t₀) b) * p h := by
  unfold weightedDifference
  rw [← (summable_weighted_orbit_difference hc t₀ b' β hp hp0).tsum_sub (summable_weighted_orbit_difference hc t₀ b β hp hp0)]
  exact tsum_congr fun h => by ring

private lemma section_moments_and_orbit_weights {C : BranchedDomain X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hD : IsPositivitySetup G C π c s L) (hL : CurveLiftedSectionFacts) (hC : ProbabilityFormEstimates) {O : Set ℂ} {τ : ℂ → Z}
    (hτ : IsLocalSection2 (C.pull π) O τ) :
    (∀ (κ : G → ℝ) (M : ℝ), (∀ h, |κ h| ≤ M) →
      ContDiffOn ℝ 2 (mean2 κ (normalizedNormSq fun (h : G) t => s (h⁻¹ • τ t))) O) ∧
    ∀ t ∈ O, orbitProbability (G := G) π s (τ t) = normalizedNormSq (fun (h : G) t => s (h⁻¹ • τ t)) t ∧ HasSum (orbitProbability (G := G) π s (τ t)) 1 := by
  obtain ⟨-, -, -, -, hLocal63⟩ := hL X Z G C π hD.patchState hD.principal
  obtain ⟨-, -, -, hSlotSpec⟩ := hLocal63 O τ hτ
  obtain ⟨hf, hSAux⟩ := hSlotSpec s L hD.hDense12 hD.cont
  have hExistsNe : ∀ t ∈ O, ∃ h : G, s (h⁻¹ • τ t) ≠ 0 := by
    intro t ht
    obtain ⟨hMem175, hp⟩ := hτ.2.2 t ht
    obtain ⟨z, hz, hs⟩ := hD.alive (point2 t) (π (τ t)) ⟨hMem175, hp⟩
    obtain ⟨g, hg, -⟩ := hD.principal.trans (τ t) z hMem175 hz
    exact ⟨g⁻¹, by rwa [inv_inv, hg]⟩
  obtain ⟨-, hsum, hAvgSpec, -⟩ := hC G O _ hf hExistsNe
  have heq : ∀ t ∈ O, orbitProbability (G := G) π s (τ t) = normalizedNormSq (fun (h : G) t => s (h⁻¹ • τ t)) t := fun t ht =>
    funext fun h => by simp only [orbitProbability, normalizedNormSq, hSAux t ht]
  exact ⟨hAvgSpec, fun t ht => ⟨heq t ht, heq t ht ▸ hsum t ht⟩⟩

private lemma hasSum_orbit_weights_one {C : BranchedDomain X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hD : IsPositivitySetup G C π c s L) (hL : CurveLiftedSectionFacts) (hC : ProbabilityFormEstimates) {z : Z} (hz : π z ∈ C.Ω) :
    HasSum (orbitProbability (G := G) π s z) 1 := by
  obtain ⟨-, -, -, hLSpec, -⟩ := hL X Z G C π hD.patchState hD.principal
  obtain ⟨O, τ, hτ, hO, hzSpec⟩ := hLSpec z hz
  have := ((section_moments_and_orbit_weights hD hL hC hτ).2 _ hO).2
  rwa [hzSpec] at this

private lemma orbit_weight_smul_mul {C : BranchedDomain X 1} {π : Z → X} (hP : IsPrincipalCoverOn G π C.Ω) (s : Z → ℂ) (z : Z) (g h : G) :
    orbitProbability π s (g • z) (g * h) = orbitProbability π s z h := by
  simp only [orbitProbability, hP.inv, mul_inv_rev, mul_smul, inv_smul_smul]

private lemma exists_smul_section_eq {C : BranchedDomain X 1} {π : Z → X} (hP : IsPrincipalCoverOn G π C.Ω) {O : Set ℂ}
    {τ : Fin C.indexWeight → ℂ → Z} (hτ : ∀ k, IsLocalSection2 (C.pull π) O (τ k))
    (hbij : ∀ t ∈ O, BijOn (fun k => π (τ k t)) univ (C.stableLead (point2 t))) {z : Z} (hz : π z ∈ C.Ω)
    (ht : C.p (π z) 0 ∈ O) : ∃ (g : G) (k : Fin C.indexWeight), g • τ k (C.p (π z) 0) = z := by
  obtain ⟨k, -, hk⟩ := (hbij _ ht).surjOn ⟨hz, (pointToModel_apply_zero _).symm⟩
  obtain ⟨g, hg, -⟩ := hP.trans (τ k (C.p (π z) 0)) z ((hτ k).2.2 _ ht).1 hk.symm
  exact ⟨g, k, hg⟩

private lemma local_orbit_label_eq_smul {C : BranchedDomain X 1} {π : Z → X} (hP : IsPrincipalCoverOn G π C.Ω) {O : Set ℂ}
    {τ : Fin C.indexWeight → ℂ → Z} (hτ : ∀ k, IsLocalSection2 (C.pull π) O (τ k))
    (hbij : ∀ t ∈ O, BijOn (fun k => π (τ k t)) univ (C.stableLead (point2 t))) (t₀ : T) {z : Z}
    (ht : C.p (π z) 0 ∈ O) {g : G} {k : Fin C.indexWeight} (hg : g • τ k (C.p (π z) 0) = z) :
    localOrbitLabel G C π τ t₀ z = g • t₀ := by
  have hex : ∃ q : G × Fin C.indexWeight, q.1 • τ q.2 (C.p (π z) 0) = z := ⟨(g, k), hg⟩
  unfold localOrbitLabel
  split_ifs with hex'
  swap
  · exact absurd hex hex'
  have hq := Classical.choose_spec hex'
  generalize Classical.choose hex' = q at hq ⊢
  obtain ⟨g', k'⟩ := q
  simp only at hq ⊢
  have e₁ := hP.inv g' (τ k' (C.p (π z) 0))
  have e₂ := hP.inv g (τ k (C.p (π z) 0))
  rw [hq] at e₁
  rw [hg] at e₂
  have hk : k' = k := (hbij _ ht).injOn (mem_univ _) (mem_univ _) (e₁.symm.trans e₂)
  subst hk
  have hMem175 := ((hτ k').2.2 _ ht).1
  obtain ⟨g₀, -, huniq⟩ := hP.trans (τ k' (C.p (π z) 0)) z hMem175 e₂
  rw [huniq g' hq, huniq g hg]

theorem equivariant_potential_of_inputs : EquivariantPotentialFromInputs := by
  intro _ hL hC hInvariant X Z G T _ _ _ _ _ C π c s L t₀ hD
  obtain ⟨-, hfin, hframe, -, hLocal63⟩ := hL X Z G C π hD.patchState hD.principal
  have hopen : IsOpen (discriminantZeros C)ᶜ := hfin.isClosed.isOpen_compl
  choose ε hε hball using fun i : {t // t ∉ discriminantZeros C} => Metric.isOpen_iff.1 hopen i.1 i.2
  choose τ hτ hbij using fun i : {t // t ∉ discriminantZeros C} =>
    hframe _ Metric.isOpen_ball (convex_ball i.1 (ε i)) (hball i)
  obtain ⟨χ, hχ⟩ := hInvariant _ (fun i => Metric.ball i.1 (ε i)) fun _ => Metric.isOpen_ball
  have hNotMem : ∀ x ∈ C.Ω, C.p x 0 ∉ discriminantZeros C := fun x hx h => by
    change MvPolynomial.eval (point2 (C.p x 0)) C.Δ = 0 at h
    rw [pointToModel_apply_zero] at h
    exact hD.patchState.2.1 x hx h
  have hloc : ∀ t ∉ discriminantZeros C, ∃ A : Finset {t // t ∉ discriminantZeros C}, (∀ i ∈ A, t ∈ Metric.ball i.1 (ε i)) ∧
      (∀ i, ContDiffAt ℝ 2 (χ i) t) ∧ ∀ᶠ w in 𝓝 t, ∑ i ∈ A, χ i w = 1 ∧ ∀ i ∉ A, χ i w = 0 := fun t ht => by
    obtain ⟨hcd, A, hA, hSupport44⟩ := hχ t (mem_iUnion.2 ⟨⟨t, ht⟩, Metric.mem_ball_self (hε _)⟩)
    exact ⟨A, hA, hcd, hSupport44⟩
  refine ⟨fun z b => ∑' i, χ i (C.p (π z) 0) * weightedDifference c t₀ b (localOrbitLabel G C π (τ i) t₀ z) (orbitProbability (G := G) π s z), ?_, ?_, ?_⟩
  · intro g z b hz
    have hπ : π (g • z) = π z := hD.principal.inv g z
    simp only [hπ]
    refine tsum_congr fun i => ?_
    obtain ⟨A, hA, -, hSupport44⟩ := hloc _ (hNotMem _ hz)
    by_cases hi : i ∈ A
    · congr 1
      have ht := hA i hi
      obtain ⟨g₁, k, hg₁⟩ := exists_smul_section_eq hD.principal (hτ i) (hbij i) hz ht
      have hb₁ := local_orbit_label_eq_smul hD.principal (hτ i) (hbij i) t₀ ht hg₁
      have hb₂ : localOrbitLabel G C π (τ i) t₀ (g • z) = (g * g₁) • t₀ :=
        local_orbit_label_eq_smul hD.principal (hτ i) (hbij i) t₀ (by rwa [hπ]) (by rw [hπ, mul_smul, hg₁])
      rw [hb₁, hb₂]
      unfold weightedDifference
      rw [← (Equiv.mulLeft g).tsum_eq]
      refine tsum_congr fun h => ?_
      simp only [Equiv.coe_mulLeft, orbit_weight_smul_mul hD.principal, mul_smul, hD.compose2]
    · rw [hSupport44.self_of_nhds.2 i hi, zero_mul, zero_mul]
  · intro z b b' hz
    obtain ⟨A, -, -, hSupport44⟩ := hloc _ (hNotMem _ hz)
    have h1 := hSupport44.self_of_nhds
    have hs := hasSum_orbit_weights_one hD hL hC hz
    have hs0 := orbit_probability_nonneg (G := G) π s z
    rw [tsum_eq_sum (s := A) fun i hi => by rw [h1.2 i hi, zero_mul],
      tsum_eq_sum (s := A) fun i hi => by rw [h1.2 i hi, zero_mul], ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl fun i _ => by rw [← mul_sub, orbit_differences_sub hD.orderLaws _ _ _ _ hs hs0],
      ← Finset.sum_mul, h1.1, one_mul]
    rfl
  · intro O τ' b hτ'
    have hO := hτ'.1
    refine fun t₁ ht₁ => ContDiffAt.contDiffWithinAt ?_
    have hTauProp := section_moments_and_orbit_weights hD hL hC hτ'
    obtain ⟨hTauMem, hp₁⟩ := hτ'.2.2 t₁ ht₁
    have hProjEq : ∀ t ∈ O, C.p (π (τ' t)) 0 = t := fun t ht => congrFun (hτ'.2.2 t ht).2 0
    have hr : t₁ ∉ discriminantZeros C := by
      have := hNotMem _ hTauMem
      rwa [hProjEq t₁ ht₁] at this
    obtain ⟨A, hA, hcd, hSupport44⟩ := hloc t₁ hr
    have hContDiff : ∀ i ∈ A, ContDiffAt ℝ 2
        (fun t => weightedDifference c t₀ b (localOrbitLabel G C π (τ i) t₀ (τ' t)) (orbitProbability (G := G) π s (τ' t))) t₁ := by
      intro i hi
      have hti := hA i hi
      obtain ⟨k, -, hk⟩ := (hbij i t₁ hti).surjOn ⟨hTauMem, hp₁⟩
      obtain ⟨-, -, hLocal, -⟩ := hLocal63 _ _ (hτ i k)
      obtain ⟨g, hg⟩ := hLocal O τ' t₁ hτ' hti ht₁ hk.symm
      have hκ : ∀ h : G, |c (h • t₀) b - c (h • t₀) (g • t₀)| ≤ 1 / 2 + |c b (g • t₀)| :=
        fun h => abs_kernel_difference_le hD.orderLaws _ _ _
      refine ((hTauProp.1 _ _ hκ).contDiffAt (hO.mem_nhds ht₁)).congr_of_eventuallyEq ?_
      filter_upwards [hg, hO.mem_nhds ht₁, Metric.isOpen_ball.mem_nhds hti] with w hw hwBall2 hwi
      have hc := hProjEq w hwBall2
      rw [local_orbit_label_eq_smul hD.principal (hτ i) (hbij i) t₀ (by rw [hc]; exact hwi) (by rw [hc, hw]),
        (hTauProp.2 w hwBall2).1]
      rfl
    have hEventuallyEq : (fun t => ∑' i, χ i (C.p (π (τ' t)) 0) *
        weightedDifference c t₀ b (localOrbitLabel G C π (τ i) t₀ (τ' t)) (orbitProbability (G := G) π s (τ' t))) =ᶠ[𝓝 t₁]
        fun t => ∑ i ∈ A, χ i t * weightedDifference c t₀ b (localOrbitLabel G C π (τ i) t₀ (τ' t)) (orbitProbability (G := G) π s (τ' t)) := by
      filter_upwards [hSupport44, hO.mem_nhds ht₁] with w hw hwBall2
      rw [hProjEq w hwBall2]
      exact tsum_eq_sum fun i hi => by rw [hw.2 i hi, zero_mul]
    exact (ContDiffAt.sum fun i hi => (hcd i).mul (hContDiff i hi)).congr_of_eventuallyEq hEventuallyEq

end ArithmeticCore.MilnorWood2.Order
