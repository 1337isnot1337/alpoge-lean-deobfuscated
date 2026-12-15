/- Reading edition
Constructs Jacobian coordinates for f whenever the differentials of f are linearly
independent and W times every Kähler differential lies in their span, using the dual
coordinate maps.
-/

module
public import P.AbelianHeights.P.ProjectiveChartsAndCechStatements

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

theorem exists_jacobian_coordinates : existsPartialDerivations := by
  intro O B σ _ _ _ _ _ f W hli hSpan
  let coord : σ → Ω[B⁄O] →ₗ[B] B := fun i =>
    (Finsupp.lapply i).comp <| hli.repr.comp <|
      LinearMap.codRestrict _ (W • LinearMap.id) fun ω => hSpan ω
  have coord_apply (i : σ) (ω : Ω[B⁄O]) :
      coord i ω = hli.repr ⟨W • ω, hSpan ω⟩ i := rfl
  have comp_apply (i : σ) (b : B) :
      (coord i).compDer (KaehlerDifferential.D O B) b = coord i (KaehlerDifferential.D O B b) :=
    rfl
  refine ⟨⟨fun i => (coord i).compDer (KaehlerDifferential.D O B), fun i j => ?_, fun b => ?_⟩⟩
  · have hj : (⟨W • KaehlerDifferential.D O B (f j), hSpan _⟩ :
        Submodule.span B (Set.range fun i => KaehlerDifferential.D O B (f i))) =
          W • ⟨_, Submodule.subset_span (Set.mem_range_self j)⟩ := rfl
    rw [comp_apply, coord_apply, hj, map_smul,
      hli.repr_eq_single j _ rfl, Finsupp.smul_apply, Finsupp.single_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  · have := hli.linearCombination_repr ⟨_, hSpan (KaehlerDifferential.D O B b)⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa [comp_apply, coord_apply] using this.symm

end ArithmeticCore.AbelianHeights2.SlotRelation
