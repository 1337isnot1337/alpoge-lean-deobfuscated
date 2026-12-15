/- Reading edition
Proves Jacobian determinants of holomorphic charts are nonzero and certain twisted
quantities are continuous, then uses them to lift compatible homeomorphisms of base spaces
to homeomorphisms of cyclic covers.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework
import P.Varieties.R.RootCoverHomeomorphismLift

set_option autoImplicit false
open Filter Topology
namespace ProjectiveVarieties2.OperatorModel
namespace selectionChain
variable {n a : ℕ} {Z Y : KahlerManifold n} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} {c : ComplexChart n Z.M}

theorem det_toP_ne_zero (pl : powerFunctionLocalFacts) (h : IsCoverDatum a Z Γ) (hc : IsHolomorphicChart c) {x : Z.M} (m : x ∈ c.source) : (toMatrix5 (toP c (c x))).det ≠ 0 :=
  (pow_ne_zero_iff h.1.ne').1 (left_ne_zero_of_mul ((pl n a Z Γ h).1 c x hc m).2.1)

theorem continuousAt_det_mul_density (pl : powerFunctionLocalFacts) (cl : CyclicCoverIsCovering) (h : IsCyclicCover a Z Γ Y π Ω) (hc : IsHolomorphicChart c) {y : Y.M} (m : π y ∈ c.source) :
    ContinuousAt (fun w => (toMatrix5 (toP c (c (π w)))).det * Ω w) y := by
  obtain ⟨-, -, k₁, k₂, -⟩ := cl n a Z Γ Y π Ω h
  obtain ⟨c', m', u⟩ := k₁ c y m
  obtain ⟨h', k, -⟩ := k₂ c' c u
  have e : ∀ d : ComplexChart n Y.M, valid4 1 Ω d = chartDensity Ω d := fun d => funext fun z => by rw [valid4, chartDensity, pow_one]
  have p : IsCoverDatum 1 Y Ω := ⟨one_pos, fun w => ⟨(pow_ne_zero_iff h.compat15.1.ne').1 ((h.pow w).trans_ne (h.compat15.2 _).1),
    (h.top w).imp fun d l => ⟨l.1, l.2.1, (e d).symm ▸ l.2.2⟩⟩⟩
  have q : DifferentiableAt ℂ (valid4 1 Ω c') (c' y) := Filter.Eventually.self_of_nhds ((pl n 1 Y Ω p).1 c' y (h' hc) m').1
  refine (q.continuousAt.comp (c'.continuousAt m')).congr ?_
  filter_upwards [c'.open_source.mem_nhds m'] with w l
  rw [Function.comp_apply, valid4, pow_one, c'.left_inv l, (k _ (c'.map_source l)).2.2.1, (u w l).2]
end selectionChain

theorem lift_homeomorph_to_cover : ChartAnalysisLaws → powerFunctionLocalFacts → CyclicCoverIsCovering → coverLiftsHomeomorphisms := by
  intro _ pl cl n a Z Γ Y π Ω h Z₀ Γ₀ Y₀ π₀ Ω₀ Φ h₀ ⟨ρ, r⟩
  have k₀ := (cl n a Z₀ Γ₀ Y₀ π₀ Ω₀ h₀).1
  refine selectionChain.lift Φ k₀ (cl n a Z Γ Y π Ω h).1 h₀.pow h.pow h₀.bij h.bij (fun x => (r x).1)
    (fun x => (pow_ne_zero_iff h.compat15.1.ne').1 (left_ne_zero_of_mul ((r x).1.trans_ne (h.compat15.2 _).1))) fun y => ?_
  obtain ⟨c₀, c, a₀, a₁, m₀, m, k⟩ := (r (π₀ y)).2
  refine ⟨fun x => (toMatrix5 (toP c (c x))).det, selectionChain.det_toP_ne_zero pl h.compat15 a₁ m, fun w e => selectionChain.continuousAt_det_mul_density pl cl h a₁ (e.symm ▸ m),
    ((k.comp k₀.continuousAt).mul (selectionChain.continuousAt_det_mul_density pl cl h₀ a₀ m₀)).congr ?_⟩
  filter_upwards [k₀.continuousAt.preimage_mem_nhds (c₀.open_source.mem_nhds m₀)] with w l
  have d := selectionChain.det_toP_ne_zero pl h₀.compat15 a₀ l
  simp only [Function.comp_apply, Pi.mul_apply]
  field_simp

end ProjectiveVarieties2.OperatorModel
