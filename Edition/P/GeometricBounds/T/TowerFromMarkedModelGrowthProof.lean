/- Reading edition
Shows a normal standard curve of positive genus fails the error-subspace condition, and
assembles the earlier steps into the tower-from-growth statement for smooth models over
countable characteristic-zero domains.
-/

import P.GeometricBounds.S.ShiftedPlanePresentationsAndSeparability

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem not_error_of_normal_pos_genus (genusGap : GenusGapProperties) {g : ℕ} {C : SaturatedFiltration ℂ g} (hg : 0 < g) (hC : C.IsStandard)
    (hn : IsIntegrallyClosed C.ring) : ¬ C.errorSubspace := by
  rintro ⟨T, hT, hTSpec⟩
  have hCurveAux := genusGap.1 g C hC
  obtain ⟨B, -, hB, -, -, -, hBA⟩ := (genusGap.2 C.ring g hCurveAux).2.2.2
  have hint : IsIntegral C.ring T :=
    IsIntegral.of_pow (n := 2 * g) (by omega) (isIntegral_algebraMap (x := (⟨_, hTSpec _ le_rfl⟩ : C.ring)))
  have hmem : T ∈ C.ring := hBA.1 hn ▸ (hB T).2 ⟨hint, _, hTSpec _ le_rfl, pow_ne_zero _ hT.ne_zero7,
    pow_succ T (2 * g) ▸ hTSpec _ (Nat.le_succ _)⟩
  have hempty : {j : ℕ | ∀ y ∈ C.ring, y.order ≠ -j} = ∅ := eq_empty_of_forall_notMem fun j hj =>
    hj _ (pow_mem hmem j) (by simpa using (hT.pow j).order_eq_neg)
  have h := hCurveAux.2
  rw [hempty, encard_empty] at h
  exact hg.ne (Nat.cast_injective (R := ℕ∞) h)

theorem tower_step_holds : TowerStep := by
  intro cl genusGap pf mm hShiftExists hShiftAux g R _ _ _ _ C hg hC hs
  have hd : (4 * g + 3) + 2 + 1 = 2 * g + (2 * g + 6) := by ring
  obtain ⟨a, h, hh, hShiftSpec⟩ := hShiftExists g (2 * g + 6) ((4 * g + 3) + 2) R C hC hs le_rfl hd
  refine ⟨h, hh, fun n X _ U ρ ψ θ hρ hPsi hU hLocalData => ?_⟩
  have hMapCurve : ∀ x, (C.map (ρ x)).IsStandard := fun x => ((cl g R C hC).2.2.2.2 ℂ (ρ x)).1
  obtain ⟨y, hy₁, hy₂, -, hy⟩ := pf g (2 * g + 6) ((4 * g + 3) + 2) X continuousSubalgebra C.order_nonpos_and_gap_encard_eq
    (fun x => C.map (ρ x)) (fun _ j => a j) (fun _ => 0) (by omega) (by omega) hd (fun x => ⟨hMapCurve x, rfl⟩)
    (fun j w => hρ (C.c j w)) (fun _ => continuous_const) fun _ => continuous_const
  have hShiftPointwise : ∀ x (φ f : (C.map (ρ x)).ring), φ.1 = shift (C.map (ρ x)) (2 * g + 6) (fun j => a j) →
      f.1 = (C.map (ρ x)).f (2 * g + 6 + 1) → IsPlaneModel2 φ f (y x) := fun x φ f hφ hf =>
    (hy x φ f hφ (hf.trans (shift_zero2 _ _).symm) _).2 rfl
  have hyg : ∀ x, (y x).Good := fun x => by
    obtain ⟨φ, hφ, -⟩ := cl.exists_shift_weighted_dist_le (hMapCurve x) (k := 2 * g + 6) (by omega) fun j => a j
    obtain ⟨f, hf, -⟩ := cl.exists_shift_weighted_dist_le (hMapCurve x) (k := 2 * g + 6 + 1) (by omega) 0
    exact hShiftSpec (ρ x) φ f (y x) (hPsi x) hφ (hShiftPointwise x φ f hφ (hf.trans (shift_zero2 _ _)))
  refine hShiftAux n (2 * g + 6) (4 * g + 3) X U y ψ θ (by omega) (by omega) hU
    ((continuous_pi hy₁).prodMk (continuous_pi hy₂)) hyg fun σ hσ => ?_
  have hmm := fun N e C' hm hb => mm g (2 * g + 6) ((4 * g + 3) + 2) N e ((fun x => C.map (ρ x)) ∘ σ) C'
    (fun j => a j) (y ∘ σ) (by omega) hd hm hb fun s => ⟨hMapCurve _, hyg _, hShiftPointwise _⟩
  obtain ⟨⟨N, e, C', hm, hb, hψ, hθ⟩, hSigmaSpec⟩ := hLocalData σ hσ
  constructor
  · obtain ⟨u, hu, hc, hn⟩ := hmm N e C' hm hb
    exact ⟨N, -e, u, hu, hc, by simpa using hψ, fun he h₀ => hθ (neg_eq_zero.1 he) (hn.1 h₀)⟩
  · intro h₀
    obtain ⟨N, C', hm, hn⟩ := hSigmaSpec h₀
    obtain ⟨r, hr, -, hRSpec, -⟩ := hm.2
    obtain ⟨u, hu, hc, hn'⟩ := hmm N 0 C' hm
      (not_error_of_normal_pos_genus genusGap hg (hRSpec 0 (mem_ball_self hr)).2 hn)
    exact ⟨N, u, by simpa using hu, hc, hn'.2 hn⟩

end ArithmeticCore.MilnorWood2.LaurentBasics
