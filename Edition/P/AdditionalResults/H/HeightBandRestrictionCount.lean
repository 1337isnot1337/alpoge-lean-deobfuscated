/- Reading edition
Covers a height band of the fundamental strip by unit boxes and combines local disk counts
with uniform dominance to bound restriction counts linearly in the band height.
-/

import Mathlib
import P.AdditionalResults.Q.QExpansionTruncationSetup
import P.AdditionalResults.R.RestrictionCoverCombinators
import P.AdditionalResults.D.DiskRestrictionAssembly
import P.AdditionalResults.C.CauchyTaylorFoundations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.StripRestriction

open Metric ModularUnlikelyIntersections.A.DiskCovering

noncomputable section

theorem abs_re_im_lt_of_mem_ball {z ζ : ℂ} {s : ℝ} (h : z ∈ ball ζ s) : |z.re - ζ.re| < s ∧ |z.im - ζ.im| < s := by
  rw [mem_ball, dist_eq_norm] at h
  exact ⟨lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (z - ζ)) h,
    lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (z - ζ)) h⟩

theorem ball_subset_upper {ζ : ℂ} {s : ℝ} (h : s ≤ ζ.im) : ball ζ s ⊆ upperHalf := fun z hz => by
  have := (abs_re_im_lt_of_mem_ball hz).2
  show 0 < z.im
  rw [abs_lt] at this
  linarith

def unitBox2 (imBase : ℝ) : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ imBase ≤ u.im ∧ u.im ≤ imBase + 1}

theorem isCompact_unitBox (imBase : ℝ) : IsCompact (unitBox2 imBase) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact ((isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
      (isClosed_le Complex.continuous_im continuous_const))))
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨|imBase| + 2, fun u hu => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hu
    rw [mem_closedBall, dist_zero_right]
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_nonneg h1]
    have : |u.im| ≤ |imBase| + 1 := by
      rw [abs_le]
      constructor <;> cases abs_cases imBase <;> linarith
    linarith

theorem restricts_on_height_band (jacobianTransfer : LocalRestrictionCount) (h7 : UniformTaylorDomOnStrip) (N δ : ℕ) (g : Fin N → ℂ → ℂ) (m p : ℕ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (ι : Type) [Fintype ι] (J : ι → Type) [∀ a, Fintype (J a)]
      (c : ∀ a, ℂ → J a → ℂ) (w : ∀ a, J a → Fin (δ + 1) → Fin N → ℂ) (r η : ℝ),
      Fintype.card ι ≤ p → (∀ a, Fintype.card (J a) ≤ m) →
      (∀ a α, ∀ u ∈ upperHalf, c a u α = polyQCombination g (w a α) u) →
      (∀ a, ∃ α, ∃ u ∈ upperHalf, c a u α ≠ 0) →
      0 < r → r ≤ 1 / 4 → 0 < η → η ≤ 1 / 4 → ∀ hyPos imBase : ℝ,
      RestrictsWithDiagonal c r η (R ∩ {u | hyPos ≤ u.im ∧ u.im ≤ imBase})
        ((max (imBase - hyPos) 0 + 2) * (D * r⁻¹ ^ 2 * Real.log (1 / η))) := by
  obtain ⟨μ, κ, hMuKappaSpec⟩ := h7 N δ g hg
  set kappaMax := max κ 1 with hKappaLe
  have hOneLeKappaMax : 1 ≤ kappaMax := le_max_right _ _
  obtain ⟨hDepthBound, hExpLower⟩ := jacobianTransfer μ kappaMax m p
  have hθ : 0 < doubleLowerThreshold μ kappaMax := doubleLowerThreshold_pos μ kappaMax hOneLeKappaMax
  have hThresholdLeOne : doubleLowerThreshold μ kappaMax ≤ 1 := doubleLowerThreshold_le_one μ kappaMax hOneLeKappaMax
  have hε : 0 < doubleLowerThreshold μ kappaMax * (1 / 4) / 2 := by positivity
  obtain ⟨t, hCentersSubset, htf, hcov⟩ := finite_cover_balls_of_compact (isCompact_unitBox 1) hε
  refine ⟨max ((htf.toFinset.card : ℝ) * hDepthBound) 0, le_max_right _ _, ?_⟩
  intro ι _ J _ c w r η hι hJBound hc hWSpec hr0 hr1 hEtaPos hEtaLe hyPos imBase
  have hLogInvEtaNonneg : 0 ≤ Real.log (1 / η) := Real.log_nonneg (by rw [le_div_iff₀ hEtaPos]; linarith)
  have hInvRSqMulLogNonneg : 0 ≤ r⁻¹ ^ 2 * Real.log (1 / η) := by positivity
  have hball : ∀ zeta7 ∈ R, RestrictsWithDiagonal c r η (ball zeta7 (doubleLowerThreshold μ kappaMax * (1 / 4) / 2))
      (hDepthBound * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro zeta7 hZeta
    obtain ⟨auxPoint, hAuxPointSpec, hAuxMap⟩ := hZeta
    have hBallSubset : ball zeta7 (3 * (1 / 4)) ⊆ upperHalf := ball_subset_upper (by linarith)
    apply hExpLower ι J c zeta7 (1 / 4) r η hι hJBound (by norm_num) ?_ ?_ hr0 hr1 hEtaPos hEtaLe
    · intro a α
      by_cases hz : ∃ u ∈ upperHalf, polyQCombination g (w a α) u ≠ 0
      · right
        intro ζ hζ
        obtain ⟨hr, hi⟩ := abs_re_im_lt_of_mem_ball hζ
        rw [abs_lt] at hr hi
        have hInRegion : ζ ∈ HasLocalFactorNetwork := ⟨by nlinarith, by nlinarith, by nlinarith⟩
        have htd := taylorDominated_mono _ _ _ _ _ _ _ (hMuKappaSpec (w a α) hz ζ hInRegion) le_rfl (le_max_left κ 1)
        refine taylorDominated_congr ModularUnlikelyIntersections.A.AnalyticFoundations.is_open_upper_half_plane (by norm_num) (ball_subset_upper ?_) (fun u hu => (hc a α u hu).symm) htd
        have : (3 : ℝ) / 4 ≤ ζ.im := hInRegion.2.2
        linarith
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (hBallSubset hz')]
        exact hz z (hBallSubset hz')
    · intro a
      obtain ⟨α, u, hu, hUSpec⟩ := hWSpec a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ upperHalf, polyQCombination g (w a α) u ≠ 0 := ⟨u, hu, by rwa [← hc a α u hu]⟩
      have hInRegion : zeta7 ∈ HasLocalFactorNetwork := ⟨by linarith, by linarith, by linarith⟩
      obtain ⟨-, -, l, -, hLSpec, -⟩ := hMuKappaSpec (w a α) hz zeta7 hInRegion
      by_contra hEvalZero34
      push Not at hEvalZero34
      apply hLSpec
      refine taylorCoeff_eq_zero_of_locally_zero (s := 3 * (1 / 4)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (hBallSubset hz')]
      exact hEvalZero34 z hz'
  have hForAllYGeOne : ∀ imBase : ℝ, 1 ≤ imBase → RestrictsWithDiagonal c r η (unitBox2 imBase)
      (max ((htf.toFinset.card : ℝ) * hDepthBound) 0 * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro imBase hy1
    let e := htf.toFinset.equivFin
    let shiftedCenters : Fin htf.toFinset.card → ℂ :=
      fun j => ((e.symm j : htf.toFinset) : ℂ) + ((imBase - 1 : ℝ) : ℂ) * Complex.I
    have hShiftedCentersMemR : ∀ j, shiftedCenters j ∈ R := fun j => by
      obtain ⟨h1, h2, h3, -⟩ := hCentersSubset (htf.mem_toFinset.1 (e.symm j).2)
      refine ⟨?_, ?_, ?_⟩ <;> simp [shiftedCenters] <;> linarith
    have hU := restricts_iUnion ι J c r η htf.toFinset.card
      (fun j => ball (shiftedCenters j) (doubleLowerThreshold μ kappaMax * (1 / 4) / 2))
      (fun _ => hDepthBound * r⁻¹ ^ 2 * Real.log (1 / η)) (fun j => hball (shiftedCenters j) (hShiftedCentersMemR j))
    refine restricts_mono c r η hU ?_ ?_
    · intro z hz
      obtain ⟨h1, h2, h3, h4⟩ := hz
      have hShiftBackMem : z - ((imBase - 1 : ℝ) : ℂ) * Complex.I ∈ unitBox2 1 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov hShiftBackMem)
      refine Set.mem_iUnion.2 ⟨e ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
      show z ∈ ball (((e.symm (e ⟨x, htf.mem_toFinset.2 hx⟩) : htf.toFinset) : ℂ) +
        ((imBase - 1 : ℝ) : ℂ) * Complex.I) _
      rw [Equiv.symm_apply_apply]
      rw [mem_ball, dist_eq_norm] at hzx ⊢
      convert hzx using 2
      simp only
      ring
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := le_max_left ((htf.toFinset.card : ℝ) * hDepthBound) 0
      nlinarith
  obtain ⟨S, hS, hSCover⟩ := exists_floor_finset 1 hyPos imBase one_pos
  have := restricts_of_fiberwise c r η (R ∩ {u | hyPos ≤ u.im ∧ u.im ≤ imBase}) (fun u => ⌊u.im / 1⌋) S
    (max (imBase - hyPos) 0 + 2) (max ((htf.toFinset.card : ℝ) * hDepthBound) 0 * r⁻¹ ^ 2 * Real.log (1 / η))
    (fun u hu => hSCover u.im hu.2.1 hu.2.2) (by simpa using hS) (by positivity) ?_
  · convert this using 1
  · intro n _
    refine restricts_mono c r η (hForAllYGeOne (max (n : ℝ) 1) (le_max_right _ _)) ?_ le_rfl
    rintro u ⟨⟨⟨h1, h2, h3⟩, -⟩, hn⟩
    simp only [div_one] at hn
    have hfl := Int.floor_le u.im
    have hlt := Int.lt_floor_add_one u.im
    rw [hn] at hfl hlt
    have hn1 : (1 : ℝ) ≤ n := by
      have : (1 : ℤ) ≤ n := by
        rw [← hn]
        exact Int.le_floor.2 (by simpa using h3)
      exact_mod_cast this
    rw [max_eq_left hn1]
    exact ⟨h1, h2, hfl, by linarith⟩

end

end ModularUnlikelyIntersections.A.StripRestriction
