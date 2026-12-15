/- Reading edition
Assembles imported comparison data, direction bounds, and separating families to derive a
growth bound for directional derivative jets, controlled by coefficient sizes and powers
of integrality certificates.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.E.EliminationWeightedIterateBound

set_option autoImplicit false
open MvPolynomial SmoothHypersurfaces2
namespace ProjectiveVarieties2.B

theorem hTwoLeC.parameterValue_map {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (f : A →+* B) (G : J → Poly2 N A) (φ) :
    coeffEval2 (quarterMin f G) φ = f (coeffEval2 G φ) :=
  RingHom.congr_fun (f := coeffEval2 (quarterMin f G)) (g := f.comp (coeffEval2 G)) (ringHom_ext (fun r => by simp) fun u => by
    simp [coeffEval2, quarterMin, coeff_map]) φ

theorem directional_growth_bound_of_inputs : ImportedFoundations → JetDerivativeGrowthBound := by
  intro o N n d u u' J _ e
  have hOrbitProp := o.comparisonData2
  have sl := o.directionsCover
  have co := o.period_representation_bounds
  obtain ⟨B₂, e₂, hArchBound, ha⟩ := e.arch
  refine ⟨u + e₂ * u', ?_⟩
  intro k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ N' d' r q e' l S J' _ θ ϑ ν G G' P st
  obtain ⟨B₁, hl⟩ := st.iter.link
  obtain ⟨B₀, c₀, hConstBound, hs⟩ := hOrbitProp k E p m A τ δ₀ δ y hb hr hδ
  refine ⟨B₁ * B₂ ^ u', fun φ t j v R ρ hRLarge hRhoPos hc => ?_⟩
  have hOneLeSumNorm : 1 ≤ 1 + ∑ i, ‖φ (y i)‖ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  obtain ⟨Φ, sh, e0, -⟩ := hs φ _ hOneLeSumNorm fun i => (Finset.single_le_sum (f := fun i => ‖φ (y i)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have mem : (fun i => φ (τ i)) ∈ Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ :=
    Metric.mem_ball_self (by positivity)
  generalize Metric.ball (fun i => φ (τ i)) (B₀ * (1 + ∑ i, ‖φ (y i)‖) ^ c₀)⁻¹ = U at sh mem
  clear hOneLeSumNorm
  generalize (fun i => φ (τ i)) = w at e0 mem
  subst e0
  have hSlBound := (sl k E p m A τ δ₀ δ y hb hr hδ U Φ sh).1 w mem
  obtain ⟨c1, c2⟩ := co p k A J J' U Φ sh.1 sh.2.1
  obtain ⟨-, f1, f2⟩ := c1 N n d 0 0 _ st.base
  have hCoTop := ((co p k A J' J' U Φ sh.1 sh.2.1).1 N' (r * n) d' 0 0 G' st.top).2.2
  have hThetaEq : ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), iteratedFamilyDerivative ϑ (fun w => quarterMin (Φ w : A →+* ℂ) G') (fun w => P.quarterMin (Φ w : A →+* ℂ)) w v =
      iteratedDerivativeVector ϑ δ G' P (Φ w) v := fun j v => congrArg _ (_root_.funext fun i => hCoTop p δ (v i) w (v i) fun x => hSlBound x _)
  have cf : ∀ (v : Fin p → ℂ) j α, (derivationDirectional δ G (Φ w) v j).coeff α = ∑ i, v i * Φ w (δ i ((G j).coeff α)) :=
    fun v j α => by simp [derivationDirectional, quarterMin, coeff_sum, coeff_map, fun i G => ((o.subst N A G).2.2.2.2.2.2.2.2.2 k (δ i)).1]
  have p0 : 0 < B₂ * R ^ e₂ := by positivity
  have hNormInvRho : ‖((ρ⁻¹ : ℝ) : ℂ)‖ = ρ⁻¹ := Complex.norm_of_nonneg (inv_pos.2 hRhoPos).le
  have h := hl p U _ _ _ (c2 _ _ G' P st.base st.top st.patch) _ (fun _ => 1) f1 (fun i j => analyticOnNhd_const)
    (fun y _ => ⟨by simp, fun x => by rw [Matrix.one_mulVec]⟩) w mem j (fun i => ((ρ⁻¹ : ℝ) : ℂ) • v i) R
    (‖Φ w (coeffEval2 G (e.φ t))‖ / (B₂ * R ^ e₂)) hRLarge (by positivity) (fun b α => ⟨by
      rw [quarterMin, coeff_map]
      exact (hc _ _).1, fun i => by
      refine (congrArg (fun G : J → ComplexPolynomial N => ‖(G b).coeff α‖) (f2 p δ _ w _ fun x => hSlBound x _)).trans_le ?_
      simp only [cf, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, norm_mul, hNormInvRho]
      exact (inv_mul_le_one₀ hRhoPos).2 ((hc _ _).2 i)⟩) fun x hx x1 => by
      obtain ⟨ι, κ, h⟩ := ha t (quarterMin (Φ w : A →+* ℂ) G) R (fun j => (st.base.1 j).map _) hRLarge
        (fun j α => by rw [quarterMin, coeff_map]; exact (hc j α).1) x hx x1
      rw [hTwoLeC.parameterValue_map] at h
      exact ⟨ι, κ, (div_le_iff₀' p0).2 h⟩
  rw [hThetaEq, hThetaEq, ScaleData2.norm_iteratedDerivativeVector_smul, hNormInvRho] at h
  refine (HeightLemma.mul_pow_le_of_scaled_bound p0 hRhoPos h).trans (le_of_eq ?_)
  congr 2
  ring

end ProjectiveVarieties2.B
