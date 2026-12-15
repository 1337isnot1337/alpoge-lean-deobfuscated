/- Reading edition
Establishes meromorphicity and punctured-neighborhood bounds for local branch coordinates
together with logarithmic singularity arithmetic to prove the curve degree genus step.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Core

private lemma meromorphicAt_branchCoord (β : Option ℂ) (e : ℕ) : MeromorphicAt (puiseuxCoord β e) 0 := by
  cases β with
  | none =>
    have h := ((MeromorphicAt.id (0 : ℂ)).pow e).inv
    exact h.congr (Eventually.of_forall fun s => by simp [puiseuxCoord])
  | some b =>
    have h : AnalyticAt ℂ (fun s : ℂ => b + s ^ e) 0 := analyticAt_const.add (analyticAt_id.pow e)
    exact h.meromorphicAt.congr (Eventually.of_forall fun s => by simp [puiseuxCoord])

private lemma eventually_branchCoord_ne (β : Option ℂ) {e : ℕ} (he : 0 < e) (c : ℂ) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), puiseuxCoord β e s ≠ c := by
  have hPowTendsto : Tendsto (fun s : ℂ => s ^ e) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have h := (continuous_pow e).tendsto (0 : ℂ)
    rw [zero_pow he.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hNonzero : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  cases β with
  | none =>
    have hSmallPow : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s ^ e‖ < 1 / (‖c‖ + 1) :=
      (tendsto_norm_zero.comp hPowTendsto).eventually (gt_mem_nhds (by positivity))
    filter_upwards [hNonzero, hSmallPow] with s hs hSmall40 h
    simp only [puiseuxCoord, Option.elim] at h
    have hPowNe : s ^ e ≠ 0 := pow_ne_zero _ hs
    have hc : c ≠ 0 := by rintro rfl; exact inv_ne_zero hPowNe h
    have h' : s ^ e = c⁻¹ := by rw [← h, inv_inv]
    rw [h', norm_inv] at hSmall40
    have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc
    rw [inv_eq_one_div, div_lt_div_iff₀ hcpos (by positivity)] at hSmall40
    linarith
  | some b =>
    by_cases hcb : c = b
    · filter_upwards [hNonzero] with s hs h
      simp only [puiseuxCoord, Option.elim, hcb, add_eq_left] at h
      exact pow_ne_zero _ hs h
    · have hpos : 0 < ‖c - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hcb)
      have hSmallPow : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s ^ e‖ < ‖c - b‖ :=
        (tendsto_norm_zero.comp hPowTendsto).eventually (gt_mem_nhds hpos)
      filter_upwards [hSmallPow] with s hSmall40 h
      simp only [puiseuxCoord, Option.elim] at h
      rw [← h, add_sub_cancel_left] at hSmall40
      exact lt_irrefl _ hSmall40

private lemma eventually_mem_branch_disk {e : ℕ} (he : 0 < e) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ puncturedRootDisc e r := by
  have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ≠ 0 := self_mem_nhdsWithin
  have hc : Continuous fun s : ℂ => ‖s‖ ^ e := continuous_norm.pow _
  have h0 : ‖(0 : ℂ)‖ ^ e < r := by rw [norm_zero, zero_pow he.ne']; exact hr
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r := (hc.tendsto 0).eventually (gt_mem_nhds h0)
  filter_upwards [h1, nhdsWithin_le_nhds h2] with s hs1 hSqrtLe4
  exact ⟨hs1, hSqrtLe4⟩

private lemma hasLogOrder_sub_div {X : Type} (σ : ℂ → X) {κ θ : X → ℝ} {a t : ℝ} (m : ℝ) (hκ : HasLogGrowth σ κ a)
    (hθ : HasLogGrowth σ θ t) : HasLogGrowth σ (fun x => κ x - θ x / m) (a - t / m) := by
  obtain ⟨c₁, h₁⟩ := hκ
  obtain ⟨c₂, h₂⟩ := hθ
  refine ⟨c₁ + |m⁻¹| * c₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  have e : κ (σ s) - θ (σ s) / m - (a - t / m) * Real.log (‖s‖ ^ 2) =
      (κ (σ s) - a * Real.log (‖s‖ ^ 2)) - m⁻¹ * (θ (σ s) - t * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  calc _ ≤ |κ (σ s) - a * Real.log (‖s‖ ^ 2)| + |m⁻¹ * (θ (σ s) - t * Real.log (‖s‖ ^ 2))| := abs_sub _ _
    _ ≤ c₁ + |m⁻¹| * c₂ := by rw [abs_mul]; gcongr

private lemma two_mul_div_le_add_of_gt_neg_one (a o : ℤ) {t m : ℝ} (hm : 0 < m) (ht : t = 0 ∨ t ≤ -m)
    (h : -1 < (a : ℝ) - t / m + o) : 2 * t / m ≤ (a : ℝ) + o := by
  rcases ht with rfl | ht
  · have h1 : (-1 : ℝ) < ((a + o : ℤ) : ℝ) := by push_cast; simpa using h
    have h2 : (-1 : ℤ) < a + o := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ ((a + o : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ a + o by omega)
    push_cast at h3
    simpa using h3
  · have hq : t / m ≤ -1 := by rw [div_le_iff₀ hm]; linarith
    have e : 2 * t / m = 2 * (t / m) := by ring
    rw [e]
    linarith

theorem curve_degree_genus_step : CurveDegreeGenusStep := by
  intro l hCommute X _ C κ θ m hC hκ hθ hm hValEq hMass
  obtain ⟨k, β, e, σ, r, hE⟩ := l.top_and_neg_decomposition X C hC
  obtain ⟨hr, -, hEComp, -⟩ := id hE
  obtain ⟨-, -, hInt, hAdmissible, hScoreBound, -, -⟩ := l.restrictAux X C k β e σ r hC hE
  obtain ⟨-, -, -, -, -, hRegularPart, -, -, hPairBound⟩ := l.hData27 1 X C hC
  obtain ⟨hDegreeData, -, -, -, hDegreeAux⟩ := l.degree X C hC
  have hKappaNonvanishing : C.IsAdmissibleFunction κ := by
    obtain ⟨B, B', hB, hB', rfl⟩ := hκ
    exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have hKappaPair := (hPairBound κ hKappaNonvanishing).1
  have hThetaImage := (hPairBound θ hθ).1
  choose ordInt hOrdLe6 using fun i => hInt κ i hκ
  choose ordVal hOrdSpec2 using fun i => hAdmissible θ i hθ
  have hEventuallyMem : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ puncturedRootDisc (e i) r := fun i =>
    eventually_mem_branch_disk (hEComp i).1 hr
  have hSigmaProp : ∀ i, C.IsMeromorphicPuncturedDisk (σ i) := by
    intro i
    have hopen : IsOpen (puncturedRootDisc (e i) r) :=
      isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
    refine ⟨?_, fun j => ?_⟩
    · filter_upwards [hEventuallyMem i] with s hs
      exact ⟨(hEComp i).2.2.1.continuousAt (hopen.mem_nhds hs), ((hEComp i).2.2.2 s hs).1⟩
    · rw [Subsingleton.elim j 0]
      refine (meromorphicAt_branchCoord (β i) (e i)).congr ?_
      filter_upwards [hEventuallyMem i] with s hs
      exact ((hEComp i).2.2.2 s hs).2.symm
  have hAvoidEventually : ∀ i ξ, ∀ᶠ s in 𝓝[≠] (0 : ℂ), C.p (σ i s) ≠ ξ := by
    intro i ξ
    filter_upwards [hEventuallyMem i, eventually_branchCoord_ne (β i) (hEComp i).1 (ξ 0)] with s hs hNonzero h
    exact hNonzero (by rw [← ((hEComp i).2.2.2 s hs).2, h])
  have hThetaDichotomy : ∀ i, ordVal i = 0 ∨ ordVal i ≤ -m := fun i => hValEq (σ i) (ordVal i) (hSigmaProp i) (hAvoidEventually i) (hOrdSpec2 i)
  have hφc : ContinuousOn (fun x => κ x - θ x / m) C.Ω := hKappaPair.sub (hThetaImage.div_const m)
  have hmo := (hCommute.levelGeometry X C k β e σ r (fun x => κ x - θ x / m) hC hE hφc).1
    (fun i => (ordInt i : ℝ) - ordVal i / m) (fun i => hasLogOrder_sub_div (σ i) m (hOrdLe6 i) (hOrdSpec2 i))
  have hlt := hmo.mp hMass
  have hThetaTermLe : ∀ i, 2 * ordVal i / m ≤ (ordInt i : ℝ) + Count2.puiseuxDerivOrder (β i) (e i) := fun i =>
    two_mul_div_le_add_of_gt_neg_one _ _ hm (hThetaDichotomy i) (hlt i)
  have hKappaDegree : C.degree3 κ = -∑ i, (ordInt i : ℝ) := hDegreeData _ _ (hScoreBound κ (fun i => (ordInt i : ℝ)) hKappaPair hOrdLe6)
  have hThetaDegree : C.degree3 θ = -∑ i, ordVal i := hDegreeData _ _ (hScoreBound θ ordVal hThetaImage hOrdSpec2)
  have hg := hCommute.riemann_roch_dimension_formula X C k β e σ r 0 1 hC hE hRegularPart le_rfl
  have d0 : C.degree3 0 = 0 := by
    have := (hDegreeAux 0 (Submodule.zero_mem _)).2.1 0
    simpa using this
  simp only [Nat.cast_one, one_smul, zero_add, d0] at hg
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hThetaTermLe i)
  rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  unfold BranchedDomain.genus2
  rw [hKappaDegree, hThetaDegree]
  push_cast
  have e2 : (2 * -∑ i, ordVal i) / m = -((2 * ∑ i, ordVal i) / m) := by ring
  rw [e2]
  linarith

end ArithmeticCore.MilnorWood2.Core
