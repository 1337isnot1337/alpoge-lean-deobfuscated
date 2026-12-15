/- Reading edition
Combines uniform degree models, finiteness of forms up to linear change and finiteness of
twists to derive weighted perturbation finiteness from coefficient control for positive
weights.
-/

import P.Varieties.H.HypothesisPackagesAndMainAssembly

set_option autoImplicit false
noncomputable section
open MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2.D
attribute [local irreducible] multiDegreeSupport linearSubst4 ofCoeffs2 defectIdeal

theorem finiteness_of_core_hypotheses : CoreHypotheses → uniformDegreeModel → formsFiniteUpToGL → finiteTwistsOverField → ∀ a b, 0 < a → coefficientControl a b → ProjectiveFiniteness.ControlledApproximation a b := by
  classical
  intro o up hNormalize hSlotDegree a b a0 hWeightedMono N n d K _ _ T fg
  obtain ⟨D, up⟩ := up N d
  choose c hc using fun s => hNormalize a b a0 hWeightedMono s N n D K T fg
  have cl : ∀ s (z : MultiForm s N (AlgebraicClosure K)), ∃ c' : Finset (MultiForm s N K), ∀ F, IsEverywhereIntegralForm n D a b T F → ∀ h : GL (Fin N) (AlgebraicClosure K),
      linearSubst4 h.val (map (algebraMap K _) F) = z → ∃ (u : Kˣ) (γ : GL (Fin N) K), C (u : K) * linearSubst4 γ.val F ∈ c' := fun s z => by
    by_cases ex : ∃ F, IsEverywhereIntegralForm n D a b T F ∧ ∃ h : GL (Fin N) (AlgebraicClosure K), linearSubst4 h.val (map (algebraMap K _) F) = z
    · obtain ⟨F₀, f₀, h₀, e₀⟩ := ex
      refine (hSlotDegree s N n D a b K (AlgebraicClosure K) T F₀ a0 (o.finiteContainment K fg) f₀).imp fun c' q F f h e => q F f ⟨h₀ * h⁻¹, ?_⟩
      rw [Units.val_mul, ← (o.linearSubst4 s N _ _).2.1, e₀, ← e, (o.linearSubst4 s N _ _).2.1, ← Units.val_mul, mul_inv_cancel, Units.val_one, (o.linearSubst4 s N _ _).1]
    · exact ⟨∅, fun F f h e => (ex ⟨F, f, h, e⟩).elim⟩
  choose c' hc' using cl
  refine ⟨insert ⊥ ((Finset.range (degreeMonomials N D).card).biUnion fun s => (c s).biUnion fun z => (c' s z).image (defectIdeal D)), fun I h ln hMem => ?_⟩
  obtain ⟨h', hUp⟩ := up n a b K I h
  rcases o.stabilizerProperty N n D a b K I a0 h' ln with rfl | ⟨s, hs, F, interp, rfl⟩
  · exact ⟨1, Finset.mem_insert.2 (.inl (o.move N K ⊥ 1).1)⟩
  have e : ∀ (u : Kˣ) (g : GL (Fin N) K), defectIdeal D (C (u : K) * linearSubst4 g.val F) = move g (defectIdeal D F) := fun u g =>
    (((o.combineInputs s N n D a b K _).1 (((o.combineInputs s N n D a b K F).1 interp).1 g).1).2.1 u).2.trans (((o.combineInputs s N n D a b K F).1 interp).1 g).2
  have f : IsEverywhereIntegralForm n D a b T F := ⟨interp, fun O hO => by
    obtain ⟨g, m⟩ := hUp O (hMem O hO)
    have ge := (((o.combineInputs s N n D a b K F).1 interp).1 g).1
    obtain ⟨u, p⟩ := ((o.pointCriterion s N n D a b K O _ ge.isMultihomogeneous_action).1 ge.ne).1
    exact ⟨u, g, p, by rwa [e]⟩⟩
  obtain ⟨k, m⟩ := hc s F f
  obtain ⟨u, γ, w⟩ := hc' s _ F f k rfl
  exact ⟨γ, Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 hs, Finset.mem_biUnion.2 ⟨_, m, Finset.mem_image.2 ⟨_, w, e u γ⟩⟩⟩)⟩

end ProjectiveVarieties2.D
