/- Reading edition
Shows the local curvature-type limit condition is stable under eventual equality and Gram
quantities are invariant under isometries, deriving second-order properties of data.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
import P.Varieties.N.NumberFieldLatticeMatrixWords
import P.Varieties.P.ProjectiveTangentTransport
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
namespace secondOrderProps
theorem hasLogSupport_of_eventuallyEq_of_le {Ψ psiAlt2 : ℂ → ℝ} {t₀ : ℂ} {κ : ℝ} (h : HasLogSupport Ψ t₀ κ) (e : ∀ᶠ t in 𝓝 t₀, Ψ t = psiAlt2 t) : HasLogSupport psiAlt2 t₀ κ := by
  obtain ⟨g, C, a, b, c⟩ := h
  exact ⟨g, C, a, b.trans e.self_of_nhds, (c.and e).mono fun _ h => h.1.trans_eq h.2⟩
theorem gramDet_comp_linearIsometry {k m : ℕ} (ι : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EllTwo) (u : Fin m → EuclideanSpace ℂ (Fin k)) :
    gramDet (fun a => ι (u a)) = gramDet u :=
  congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M.det.re) (Matrix.ext fun _ _ => ι.inner_map_map _ _)
end secondOrderProps

open holomorphicProps secondOrderProps in
theorem data_second_order_properties : AnalyticInputs → forallValidData fun _ J _ _ _ D => Cert.GramDeterminantOrder J D.ϑ ∧ Cert.first J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy j m v z pos w => ?_, fun p U G G' P hc y hy n0 w => ?_⟩
  all_goals
    obtain ⟨k, O, θ, x, hx, hi, h⟩ := o.derivativeRepr σ J J' D hD p U G G' P hc y hy
    obtain ⟨-, -, ι, hι⟩ := h y hx
  · have e0 : y + (0 : ℂ) • w = y := by simp
    simp only [hι, gramDet_comp_linearIsometry] at pos
    refine hasLogSupport_of_eventuallyEq_of_le (o.approxLift _ _ k O θ _ (o.C1 _ _ k O θ _ hi).1 m (fun t => y + t • w) 0
      (fun a t => (List.ofFn fun i => θ t (v a i)).prod *ᵥ x t) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      (by simpa only [e0] using hx) (fun a => ⟨holomorphicProps.gen θ x _ j (v a), fun v₀ => ?_⟩) (by simpa only [e0] using pos))
      ((ProjectiveTangentTransport.eventually_line_mem hi.isOpen hx w).mono fun t ht => ?_)
    · have q := z a v₀
      rw [hι, ofFn_prod_mulVec_succ] at q
      simp only [e0]
      exact congrArg WithLp.ofLp (ι.injective (q.trans (map_zero ι).symm))
    · obtain ⟨-, -, ι, hι⟩ := h _ ht
      simp only [hι, gramDet_comp_linearIsometry]
  · have x0 : x y ≠ 0 := fun e => n0 (by
      rw [hι, ofFn_prod_mulVec_zero, e]
      exact map_zero ι)
    have s := o.Scale2 _ _ k O θ _ hi y hx x rfl x0 w
    rw [hι, hι, ofFn_prod_mulVec_succ, ofFn_prod_mulVec_zero, ofFn_prod_mulVec_zero, LinearIsometry.norm_map, LinearIsometry.norm_map, ← normSqSum_eq_norm_sq, ← normSqSum_eq_norm_sq]
    refine hasLogSupport_of_eventuallyEq_of_le s ((ProjectiveTangentTransport.eventually_line_mem hi.isOpen hx w).mono fun t ht => ?_)
    obtain ⟨-, -, ι, hι⟩ := h _ ht
    simp only [hι, ofFn_prod_mulVec_zero, LinearIsometry.norm_map, normSqSum_eq_norm_sq]

end ProjectiveVarieties2.OperatorModel
