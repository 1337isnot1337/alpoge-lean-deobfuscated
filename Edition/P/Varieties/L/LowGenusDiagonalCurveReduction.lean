/- Reading edition
Differentiates the vanishing of a homogeneous polynomial family along a curve to get a
first order identity, then uses local graph parametrizations and idempotence to deduce the
low genus diagonal reduction.
-/

import P.Varieties.P.ProjectiveGeometryInputPackage
import P.Varieties.H.HomogeneousPolynomialDerivatives
import P.Varieties.V.VarietyTangentCurveLifting
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology SmoothHypersurfaces2
namespace ProjectiveVarieties2.OperatorModel
namespace LowGenusReduction
variable {N k : ℕ}

theorem derivative_eval_family {d : ℕ} {G : E k → ComplexPolynomial N} {t v : E k} (hG : ∀ᶠ s in 𝓝 t, (G s).IsHomogeneous d)
    (hc : ∀ α, DifferentiableAt ℂ (fun s => (G s).coeff α) t) {γ : ℂ → E N} {ν : E N} (g : HasDerivAt γ ν 0)
    (z : ∀ᶠ s in 𝓝 (0 : ℂ), eval (γ s) (G (t + s • v)) = 0) : ∑ i, eval (γ 0) (pderiv i (G t)) * ν i +
      eval (γ 0) (∑ α ∈ Finset.finsuppAntidiag Finset.univ d, monomial α (fderiv ℂ (fun s => (G s).coeff α) t v)) = 0 := by
  have l := hasDerivAt_line3 t v
  have e : t = t + (0 : ℂ) • v := by simp
  have a : ∀ α, HasDerivAt (fun s : ℂ => (G (t + s • v)).coeff α - (G t).coeff α)
      (fderiv ℂ (fun s => (G s).coeff α) t v) 0 := fun α => ((hc α).hasFDerivAt.comp_hasDerivAt_of_eq 0 l e).sub_const _
  have F := (cellDecomposition.hasDerivAt_eval_comp_zero g (G t)).fun_add (HasDerivAt.fun_sum (u := Finset.finsuppAntidiag Finset.univ d)
    fun α _ => (a α).fun_mul (cellDecomposition.hasDerivAt_eval_comp_zero g (monomial α 1)))
  have t1 : Tendsto (fun s : ℂ => t + s • v) (𝓝 0) (𝓝 t) := by simpa using l.continuousAt.tendsto
  have := F.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq (by
    filter_upwards [t1.eventually hG, z] with s p q
    rw [cellDecomposition.exp p] at q
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [q, ← cellDecomposition.exp hG.self_of_nhds, zero_sub, add_neg_cancel]))
  simpa only [← e, sub_self, zero_mul, add_zero, map_sum, eval_monomial, one_mul] using this

end LowGenusReduction

theorem low_genus_reduction_of_graph_param : localGraphParamExists → ProjectiveConeFacts → TangentConeCurveCriterion := by
  intro ge cl n N k d a b J _ U G F y hy x hx v ν
  have hCurveTangent : ∀ (γ : ℂ → E N) ν, HasDerivAt γ ν 0 → γ 0 = x → (∀ᶠ t in 𝓝 (0 : ℂ), γ t ∈ vanishingLocus2 (G (y + t • v))) →
      ∀ j, dirDerivAt (G y) x ν j + eval x (isVector_sum_elim d G y v j) = 0 := fun γ ν g e z j => by
    have h := LowGenusReduction.derivative_eval_family (G := fun s => G s j) (d := d) (t := y) (v := v)
      (Eventually.mono (F.isOpen.mem_nhds hy) fun s m => F.form s m j)
      (fun α => (F.holo j α y hy).differentiableAt) g (z.mono fun s m => m.2 j)
    rw [e] at h
    exact h
  refine ⟨fun h => ?_, fun ⟨γ, g, e, z⟩ => hCurveTangent γ ν g e z⟩
  obtain ⟨Ω, D, O, l, L, P, g, hGSpec, hO, sub, hl⟩ := ge n N k d a b J U G F y hy x hx
  exact LowGenusReduction.exists_curve_in_cone g hx hGSpec hl hO
    (fun t m z c s s0 => (((cl N J (G t) z).2.2.2.2 d (F.form t (sub m)) c).2 s s0).1) hCurveTangent h

end ProjectiveVarieties2.OperatorModel
