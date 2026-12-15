/- Reading edition
Shows that an entire function nonzero at c has finitely many zeros in the closed disk of
radius 7/4 around c and factors them out to leave a nonvanishing entire quotient.
-/

module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.DiscreteSubset

@[expose] public section

namespace ZetaTheory.EntireDiskEstimates

open Filter Topology

namespace DiskZeroFactorization

def zerosInClosedBall (c : ℂ) (h : ℂ → ℂ) : Set ℂ := {z | ‖z - c‖ ≤ 7 / 4 ∧ h z = 0}

theorem disk_zeros_finite {h : ℂ → ℂ} {c : ℂ} (hh : Differentiable ℂ h) (hc : h c ≠ 0) :
    (zerosInClosedBall c h).Finite := by
  have hK : IsCompact (Metric.closedBall c (7 / 4)) := isCompact_closedBall c _
  have hU : AnalyticOnNhd ℂ h (Metric.closedBall c (7 / 4)) := fun z _ => hh.analyticAt z
  have hconn : IsConnected (Metric.closedBall c (7 / 4 : ℝ)) :=
    (convex_closedBall c _).isConnected (Metric.nonempty_closedBall.mpr (by norm_num))
  have hs := hU.preimage_zero_mem_codiscreteWithin hc
    (Metric.mem_closedBall_self (by norm_num)) hconn
  refine (hK.finite_sdiff_of_mem_codiscreteWithin hs).subset ?_
  rintro z ⟨hz, hzNe⟩
  refine ⟨?_, by simp [hzNe]⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hz

theorem analytic_order_ne_top_of_ne_zero {h : ℂ → ℂ} (hh : Differentiable ℂ h) (w : ℂ) (hw : h w ≠ 0)
    (z : ℂ) : analyticOrderAt h z ≠ ⊤ := by
  intro htop
  have h0 : h =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
  have hU : AnalyticOnNhd ℂ h Set.univ := fun x _ => hh.analyticAt x
  exact hw (hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) h0 (Set.mem_univ w))

theorem exists_root_pow_factor {h : ℂ → ℂ} {c ρ : ℂ} (hh : Differentiable ℂ h) (hc : h c ≠ 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g ρ ≠ 0 ∧
      (∀ z, z ≠ ρ → (g z = 0 ↔ h z = 0)) ∧ ∀ z, h z = (z - ρ) ^ m * g z := by
  set m := analyticOrderNatAt h ρ
  obtain ⟨g₀, hg₀, hGZeroNe, hfg⟩ :=
    (hh.analyticAt ρ).analyticOrderAt_ne_top.mp (analytic_order_ne_top_of_ne_zero hh c hc ρ)
  classical
  let g : ℂ → ℂ := fun z => if z = ρ then g₀ ρ else h z / (z - ρ) ^ m
  have hgEq : ∀ z, z ≠ ρ → g z = h z / (z - ρ) ^ m := fun z hz => by simp [g, hz]
  have hPowNe : ∀ z, z ≠ ρ → (z - ρ) ^ m ≠ 0 := fun z hz => pow_ne_zero _ (sub_ne_zero.mpr hz)
  refine ⟨m, g, fun z => ?_, by simp [g, hGZeroNe], fun z hz => ?_, fun z => ?_⟩
  · by_cases hz : z = ρ
    · subst hz
      have heq : g =ᶠ[𝓝 z] g₀ := by
        filter_upwards [hfg] with w hw
        by_cases hwz : w = z
        · subst hwz
          simp [g]
        · rw [hgEq w hwz, hw, smul_eq_mul, mul_div_cancel_left₀ _ (hPowNe w hwz)]
      exact hg₀.differentiableAt.congr_of_eventuallyEq heq
    · have heq : g =ᶠ[𝓝 z] fun w => h w / (w - ρ) ^ m := by
        filter_upwards [eventually_ne_nhds hz] with w hw
        exact hgEq w hw
      exact ((hh z).div ((differentiableAt_id.sub_const ρ).pow m)
        (hPowNe z hz)).congr_of_eventuallyEq heq
  · rw [hgEq z hz, div_eq_zero_iff]
    exact ⟨fun h' => h'.resolve_right (hPowNe z hz), Or.inl⟩
  · by_cases hz : z = ρ
    · subst hz
      have h0 := hfg.self_of_nhds
      simp only [smul_eq_mul] at h0
      rw [h0, show g z = g₀ z by simp [g]]
    · rw [hgEq z hz, mul_div_cancel₀ _ (hPowNe z hz)]

theorem factor_disk_zeros_by_ncard (k : ℕ) : ∀ (h : ℂ → ℂ) (c : ℂ), Differentiable ℂ h → h c ≠ 0 →
    (zerosInClosedBall c h).ncard = k →
    ∃ (n : ℕ) (ρ : Fin n → ℂ) (g : ℂ → ℂ), (∀ i, ‖ρ i - c‖ ≤ 7 / 4) ∧ Differentiable ℂ g ∧
      (∀ z, ‖z - c‖ ≤ 7 / 4 → g z ≠ 0) ∧ ∀ z, h z = (∏ i, (z - ρ i)) * g z := by
  induction k with
  | zero =>
    intro h c hh hc hk
    have hempty : zerosInClosedBall c h = ∅ :=
      (Set.ncard_eq_zero (disk_zeros_finite hh hc)).mp hk
    refine ⟨0, Fin.elim0, h, fun i => i.elim0, hh, fun z hz h0 => ?_, fun z => by simp⟩
    have hmem : z ∈ zerosInClosedBall c h := ⟨hz, h0⟩
    rw [hempty] at hmem
    exact hmem
  | succ k ih =>
    intro h c hh hc hk
    have hfin := disk_zeros_finite hh hc
    obtain ⟨ρ, hρ⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hk]; exact Nat.succ_ne_zero k)
    have hRhoNe4 : ρ ≠ c := fun hRhoNe4 => hc (hRhoNe4 ▸ hρ.2)
    obtain ⟨m, g, hg, hGNe, hzSpec, hIdentity⟩ := exists_root_pow_factor (ρ := ρ) hh hc
    have hGcNe : g c ≠ 0 := fun h0 => hc ((hzSpec c hRhoNe4.symm).mp h0)
    have hZeroSetEq : zerosInClosedBall c g = zerosInClosedBall c h \ {ρ} := by
      ext z
      by_cases hz : z = ρ
      · subst hz
        simp [zerosInClosedBall, hGNe]
      · simp [zerosInClosedBall, hz, hzSpec z hz]
    have hNcard : (zerosInClosedBall c g).ncard = k := by
      have := hfin.to_subtype
      rw [hZeroSetEq, Set.ncard_diff_singleton_of_mem hρ, hk]
      rfl
    obtain ⟨n, hn, g', hDerivProp, hg', hDerivSpec3, hgg'⟩ := ih g c hg hGcNe hNcard
    refine ⟨m + n, Fin.append (fun _ : Fin m => ρ) hn, g', ?_, hg', hDerivSpec3, fun z => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_)
      · simpa [Fin.append_left] using hρ.1
      · simpa [Fin.append_right] using hDerivProp i
    · rw [hIdentity z, hgg' z, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      ring

end DiskZeroFactorization

theorem exists_zero_free_factor_on_closed_ball (f : ℂ → ℂ) (c : ℂ) (hf : Differentiable ℂ f) (hc : f c ≠ 0) :
    ∃ (n : ℕ) (ρ : Fin n → ℂ) (g : ℂ → ℂ), (∀ i, ‖ρ i - c‖ ≤ 7 / 4) ∧ Differentiable ℂ g ∧
      (∀ z, ‖z - c‖ ≤ 7 / 4 → g z ≠ 0) ∧ ∀ z, f z = (∏ i, (z - ρ i)) * g z :=
  DiskZeroFactorization.factor_disk_zeros_by_ncard _ f c hf hc rfl

end ZetaTheory.EntireDiskEstimates
