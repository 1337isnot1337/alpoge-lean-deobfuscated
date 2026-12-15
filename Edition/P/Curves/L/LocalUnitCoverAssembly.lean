/- Reading edition
Shows that each point of a family admits an open neighbourhood where chosen local
equations stay units, using the atlas and local equation data from the assembled
ingredient bundle.
-/

import P.Curves.L.LogHeightEstimateAssembly

namespace ArithmeticCore.SmoothCurveData.MainAssembly
open CategoryTheory AlgebraicGeometry WeightedCopyFamily NodalFamily2 Filter

namespace local_unit_cover_holds
variable {X : Scheme.{0}} [IsIntegral X] {y : X} {f g : X.functionField}

theorem mul (h : IsUnitAt2 y f) (h' : IsUnitAt2 y g) : IsUnitAt2 y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

end local_unit_cover_holds
open local_unit_cover_holds

theorem local_unit_cover_holds : AffineCoverFromDerivativeUnits := by
  intro b E S Φ
  have l := b.localEquation Φ.X
  obtain ⟨n, P, hP⟩ := b.atlas2 Φ.toNodalFamily2
  have : ∀ y, ∃ (U : Φ.X.Opens) (P : Φ.SmoothChartsGiveLogCharts) (a : P.B), y ∈ U ∧ IsAffineOpen U ∧ U ≤ P.U ∧
      (∀ z ∈ U, IsUnitAt2 z (P.ι a / Φ.f z)) ∧
        ((∀ z ∈ U, IsUnitAt2 z (P.ι a)) ∨ ∀ z ∈ U, IsUnitAt2 z (P.ι (P.δ a))) := fun y => by
    obtain ⟨j, hy⟩ := TopologicalSpace.Opens.mem_iSup.1 (hP.ge (Set.mem_univ y))
    obtain ⟨_, ⟨_, s, rfl⟩, s0, s1, _, a, e⟩ :=
      ((b.sections' ℚ Φ.X (Φ.π ≫ Φ.b) (P j).U (P j).mem).2.2 (P j).affine).1 y hy _ ((E Φ).2.2 y).1
    have e' : (P j).ι a = (P j).ι s * Φ.f y := e
    have hPhiFyNeZero : Φ.f y ≠ 0 := (div_ne_zero_iff.1 ((E Φ).1 y).self_of_nhds.1).1
    have u : IsUnitAt2 y ((P j).ι s) := ⟨s0, (l.2.2 _ _ s y hy).1, s1⟩
    have : ∃ w, IsUnitAt2 y w ∧ (w = (P j).ι a ∨ w = (P j).ι ((P j).δ a)) := by
      by_cases m : y ∈ Set.range Φ.z
      · exact ⟨_, S Φ (P j).toGaussianRayAgreement a y hy m (by rwa [e', mul_div_cancel_right₀ _ hPhiFyNeZero]), .inr rfl⟩
      · exact ⟨_, mul u (((E Φ).2.2 y).2.2 m), .inl e'.symm⟩
    obtain ⟨w, hw, hw'⟩ := this
    have : ∀ᶠ z in nhds y, z ∈ (P j).U ∧ IsUnitAt2 z ((P j).ι a / Φ.f z) ∧ IsUnitAt2 z w := by
      filter_upwards [(P j).U.2.mem_nhds hy, (E Φ).1 y, (l.1 _).2.1.mem_nhds u, (l.1 _).2.1.mem_nhds hw] with z a b c d
      exact ⟨a, by rw [e', mul_div_assoc]; exact mul c b, d⟩
    obtain ⟨O, h1, h2, h3⟩ := eventually_nhds_iff.1 this
    obtain ⟨U, hU, m, le⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨O, h2⟩) h3
    exact ⟨U, P j, a, m, hU, fun z hz => (h1 z (le hz)).1, fun z hz => (h1 z (le hz)).2.1,
      hw'.imp (fun e z hz => by rw [← e]; exact (h1 z (le hz)).2.2) fun e z hz => by
        rw [← e]; exact (h1 z (le hz)).2.2⟩
  choose U Q a m h using this
  have := QuasiCompact.compactSpace_of_compactSpace (Φ.π ≫ Φ.b)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => (U y : Set Φ.X)) (fun y => (U y).2)
    fun y _ => Set.mem_iUnion.2 ⟨y, m y⟩
  refine ⟨t.card, fun j => U (t.equivFin.symm j), fun j => Q _, fun j => a _, top_le_iff.1 fun y _ => ?_, fun j => h _⟩
  obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨t.equivFin ⟨x, hx⟩, by simpa using hy⟩

end ArithmeticCore.SmoothCurveData.MainAssembly
