/- Reading edition
Constructs algebra homomorphisms realizing plane coordinates and identifies each fiber
away from the exceptional polynomial with the corresponding set of evaluation points.
-/

import P.GeometricBounds.F.FiberRestrictionsOfRegularFunctions

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec)

theorem exists_plane_fiber_eval_bijection (fl : PlaneEquationFacts) (fn : RegularFunctionsOnCurve) {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A}
    (hA : HasGapCount A γ) (hk : 0 < k) (hφ : IsMonicPole k φ.1) (hf : IsMonicPole (k + 1) f.1) (hn : IsIntegrallyClosed A)
    {B : Type} {U : BranchedDomain B 1} {u : B → WeightedPlaneAndMonicCoefficients k d} {T : BranchedDomain (B × ℂ × ℂ) 2} {x : B} (hx : x ∈ U.Ω)
    (hu : residualTerm (u x).1 φ f = 0) (hp : ∀ z, T.p z = ![U.p z.1 0, z.2.1])
    (hOmegaEq14 : T.Ω = {z | z.1 ∈ U.Ω ∧ MvPolynomial.eval (T.p z) T.Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2})
    (hs : ∀ z ∈ T.Ω, ((u z.1).F z.2.1).Separable) : ∃ w : B × ℂ × ℂ → A →ₐ[ℂ] ℂ,
      (∀ z ∈ (fiber4 U T Prod.fst x).Ω, w z φ = z.2.1 ∧ w z f = z.2.2) ∧
      ∀ t, MvPolynomial.eval t (fiber4 U T Prod.fst x).Δ ≠ 0 →
        BijOn w ((fiber4 U T Prod.fst x).stableLead t) (periodPoints2 φ (t 0)) := by
  obtain ⟨-, v, -, -, hvSpec, -⟩ := fn A γ k d φ f (u x) hA hk hφ hf hu hn
  have hF := ((fl A γ k φ f hA hk hφ hf).2.2.2 d (u x) hu).2
  have hw : ∀ z ∈ (fiber4 U T Prod.fst x).Ω, v z.2 φ = z.2.1 ∧ v z.2 f = z.2.2 := by
    rintro z ⟨hz, rfl⟩
    exact hvSpec z.2 ⟨mem_univ _, hs z hz, (hOmegaEq14.subset hz).2.2⟩
  have hFiberMem : ∀ t z, z ∈ (fiber4 U T Prod.fst x).stableLead t ↔ z ∈ (fiber4 U T Prod.fst x).Ω ∧ z.2.1 = t 0 := fun t z => by
    simp [BranchedDomain.stableLead, fiber4, hp, funext_iff, Fin.forall_fin_one]
  refine ⟨fun z => v z.2, hw, fun t ht => ⟨fun z hz => ?_, fun z hz z' hz' h => ?_, fun w hw' => ?_⟩⟩
  · exact (hw z hz.1).1.trans ((hFiberMem t z).1 hz).2
  · refine Prod.ext (hz.1.2.trans hz'.1.2.symm) (Prod.ext ?_ ?_)
    · rw [((hFiberMem t z).1 hz).2, ((hFiberMem t z').1 hz').2]
    · rw [← (hw z hz.1).2, ← (hw z' hz'.1).2]
      exact congrArg (· f) h
  · have hmem : ∀ y, ((u x).F (t 0)).IsRoot y → (x, t 0, y) ∈ T.Ω := fun y hy =>
      hOmegaEq14.superset ⟨hx, by rwa [hp, ← eval_fiber_delta U T Prod.fst], hy⟩
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root ((u x).F (t 0))
      (natDegree_pos_iff_degree_pos.1 (hk.trans_eq (hF (t 0)).2.1.symm)).ne'
    have hb := (hF (t 0)).2.2 (hs (x, t 0, y) (hmem y hy))
    have hz : (x, t 0, w f) ∈ (fiber4 U T Prod.fst x).Ω :=
      ⟨hmem _ (by simpa using (mem_rootSet.1 (hb.mapsTo hw')).2), rfl⟩
    exact ⟨_, (hFiberMem t _).2 ⟨hz, rfl⟩, hb.injOn (hw _ hz).1 hw' (hw _ hz).2⟩

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
