/- Reading edition
Shows that evaluations of all ring elements are algebraic when the coordinate values are,
and deduces a property of points whose projections are special under the framework
hypotheses.
-/

import P.PureShimura.Q.QuasiPeriodicFieldsAndJetRows
import P.PureShimura.T.TorusCoactionAndInvariantCoordinateRings
import P.PureShimura.S.SpecialPointsInProductDomains

set_option autoImplicit false
noncomputable section
namespace PureShimura2.matrixSubring2.AnalyticBranchSelection
open MatrixGroup (AuxiliaryBounds TorsionExponents Is AlgNumbers)
variable {T : AuxiliaryBounds} {D : Datum2}

theorem eval_mem_algebraic_of_coords (m : T.termModel) {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ AlgNumbers) (f : T.R) : T.ev x f ∈ AlgNumbers := by
  have hA : ∀ a ∈ m.A ⊤ ⊤, T.ev x a ∈ AlgNumbers := fun a ha =>
    m.aLeM (S := AlgNumbers.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ))
      (fun c _ => show T.ev x (algebraMap AlgNumbers T.R c) ∈ AlgNumbers from by rw [AlgHom.commutes]; exact c.2) h ha
  let φ : m.A ⊤ ⊤ →+* AlgNumbers := ((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict AlgNumbers fun a => hA a a.2
  have i : IsIntegral AlgNumbers (T.ev x f) := (m.isIntegral_over_A_top f).map_of_comp_eq φ (T.ev x : T.R →+* ℂ) (by ext; rfl)
  have : Algebra.IsIntegral ℚ AlgNumbers := Algebra.IsAlgebraic.isIntegral
  exact mem_algebraicClosure_iff'.2 (isIntegral_trans _ i)

theorem genericFiberMap (idealUnit : Siegel2.F.GaloisTransitivity) (frameworkInput : F.SpecialPointCountabilityAndDensity) (inertia_of_inputs : F.InertiaFiniteness) {o : TorsionExponents T D} {C : D.ThetaFamilyData} {M : ℕ} {m : T.termModel} (p : 0 < M) (d : 3 ∣ M)
    (hm : Is o 1 C M m) (x : T.X) (h : D.IsSpecialPoint (o.pr x)) : HasBoundedAnnihilatingPolynomial x := by
  obtain ⟨a, e, hz, -⟩ := hm.hVertical
  obtain ⟨s, hs⟩ := hz x
  obtain ⟨I, hI, -⟩ := m.theta_tangent_eq_zero_of_proportional x
  have h0 : T.ev x (m.z (I 0)) ≠ 0 := by rw [map_mul] at hI; exact left_ne_zero_of_mul hI
  have t : normProduct.translateWitt (D := D) (D' := D) 1 (o.pr x) = o.pr x := by simp [normProduct.translateWitt]
  rw [t] at hs
  obtain ⟨u, hu⟩ : ∃ u : ℂˣ, u.1 = (T.ev x (m.z (I 0)))⁻¹ := ⟨.mk0 _ (inv_ne_zero h0), rfl⟩
  have hq : ∀ i, T.ev (u • x) (m.z i) ∈ AlgNumbers := fun i => by
    have : T.ev (u • x) (m.z i) = ∏ j, (C.θ M (o.pr x) (e i j) / C.θ M (o.pr x) (e (I 0) j)) := by
      rw [show T.ev (u • x) (m.z i) = u.1 ^ 1 * T.ev x (m.z i) from m.hOneLeZ2 i u x, Finset.prod_div_distrib, hu, hs, hs]
      rw [hs] at h0
      have := left_ne_zero_of_mul h0
      have := right_ne_zero_of_mul h0
      field_simp
    rw [this]
    exact prod_mem fun j _ => LinearGroup.SubmoduleModel.theta_quotient_algebraic idealUnit frameworkInput inertia_of_inputs C p d h _ _
  rintro a c ⟨j, f, -, g, -, hf, hg, n, -, k⟩
  have : c = T.ev (u • x) f / T.ev (u • x) g := by
    rw [show T.ev (u • x) f = u.1 ^ j * T.ev x f from hf u x, show T.ev (u • x) g = u.1 ^ j * T.ev x g from hg u x, ← k]
    have := u.ne_zero
    field_simp
  rw [this]
  exact mem_algebraicClosure_iff.1 (div_mem (eval_mem_algebraic_of_coords m hq f) (eval_mem_algebraic_of_coords m hq g))

end PureShimura2.matrixSubring2.AnalyticBranchSelection
