/- Reading edition
Uses the geometry inputs and local trivializations of the family to establish a matrix
representation for derivatives of the transported data with respect to the parameter.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
theorem matrix_derivative_rep_of_trivialization : ProjectiveGeometryInputs → localTrivializationExists → matrixDerivativeRepresentation := by
  intro o mv σ J J' _ _ D hD p U G G' P hc s hs
  have h := fun t ht => hD (G' t) (o.holomorphicCharts _ _ _ _ 0 0 J' U G' hc.top t ht)
  have pj : ∀ t ∈ U, IsProjectiveEmbedding σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht => (h t ht).1
  obtain ⟨O, hAffine, hLocalSpec, Φ, μ', mt, hMt, -⟩ := mv σ J J' D hD p U G G' P hc s hs
  obtain ⟨rk, hig⟩ := o.HolomorphicFrameData _ _ D.𝒢 (D.Z (G' s)) (D.K (G' s)) (E p) O (fun t => D.Z (G' t)) (fun t => D.K (G' t)) Φ μ' _ mt
  generalize (D.K (G' s)).subspaceRank = r at rk
  classical
  choose β' ι ι' hβ' using fun t (ht : t ∈ O) => (h t (hLocalSpec ht)).2.1 r (rk t ht).1
  obtain ⟨β, e0⟩ : ∃ β : ∀ t, Fin r → Completion (D.K (G' t)).S, ∀ t ht, β' t ht = β t :=
    ⟨fun t => if ht : t ∈ O then β' t ht else 0, fun t ht => (dif_pos ht).symm⟩
  simp only [e0] at hβ'
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ' t ht).1
  refine ⟨r, O, θ', fun t => co (β t) ((D.K (G' t)).top (D.Ω (G' t) (P t))), hAffine, ⟨hi.isOpen, hi.comm, hi.nil, hi.hasSl2Weights_sumNumberOp,
    fun t ht => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨C, A, Y, a1, a2, a3, hIterLe, hIterAck, hIterAckSix⟩ := hi.frame t ht
    exact ⟨C, A, Y, a1, a2, a3, hIterLe, hIterAck, fun x m => hIterAckSix x ⟨_, rfl, m⟩⟩
  obtain ⟨fr, h1, h2⟩ := hβ' t ht
  choose μ hμ using fun v => (o.cellDecomposition.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj t (hLocalSpec ht) v).1
  have key : ∀ v, θ' t v = selfOpMatrix (β t) ((D.K (G' t)).endoAction (μ v)) := fun v => (e t ht v).trans
    ((o.FormFiber _ _ D.𝒢 _ (D.K (G' t)) r (β t) fr _ (μ v) ((rk t ht).2 v)
      ((o.cellDecomposition.1 _ _ _ J' _ _ _ _ (pj t (hLocalSpec ht))).2.2 _ (hμ v)).1).2.1 (hMt t ht v _ (hμ v)))
  refine ⟨(rk t ht).1, fun v => ?_, ι' t ht, fun j v => (h2 (P t) j _ (fun i => μ (v i)) fun i => hμ (v i)).trans ?_⟩
  · rw [directionalPairing, h1 _ _ (hμ v), ← key, norm_smul, LinearIsometry.norm_map, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rcases r with _ | r
    · rw [Subsingleton.elim (θ' t v) 0, map_zero, norm_zero, mul_zero, mul_zero]
    · rw [mul_inv_cancel_left₀ (by positivity)]
  · rw [funext fun i => key (v i), SectionHilbertModel.wordCoords, List.map_ofFn]
    rfl

end ProjectiveVarieties2.OperatorModel
