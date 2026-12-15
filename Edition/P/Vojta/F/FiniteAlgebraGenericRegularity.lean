/- Reading edition
Shows that all elements of a finitely generated rational subalgebra of a model’s function
field are regular outside a common proper closed subset.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry SmoothProjModel

private theorem is_regular_at_generic_germ_of_mem {k : Type} [Field k] (V : SmoothProjModel k)
    (U : V.X.Opens) (s : Γ(V.X, U)) (hη : genericPoint V.X ∈ U) {x : V.X} (hx : x ∈ U) :
    IsRegularAt2 x (V.X.presheaf.germ U (genericPoint V.X) hη s) := by
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  exact ⟨V.X.presheaf.germ U x hx s,
    Scheme.algebraMap_germ_eq_germToFunctionField (X := V.X) hx s⟩

private theorem exists_open_regular_at_of_function_field {k : Type} [Field k] (V : SmoothProjModel k)
    (y : V.K) : ∃ U : V.X.Opens, genericPoint V.X ∈ U ∧ ∀ x ∈ U, IsRegularAt2 x y := by
  obtain ⟨U, hU, s, rfl⟩ := V.X.presheaf.exists_germ_eq y
  exact ⟨U, hU, fun x hx => is_regular_at_generic_germ_of_mem V U s hU hx⟩

private theorem isRegularAt_rat_algebraMap {k : Type} [Field k] [NumberField k]
    (V : SmoothProjModel k) (x : V.X) (q : ℚ) : IsRegularAt2 x (algebraMap ℚ V.K q) := by
  have h : algebraMap ℚ V.K q =
      V.X.presheaf.germ ⊤ (genericPoint V.X) trivial (V.const (q : k)) := by
    rw [eq_ratCast (algebraMap ℚ V.K) q, ← map_ratCast (algebraMap k V.K) q, V.algebraMap_eq]
    rfl
  rw [h]
  exact is_regular_at_generic_germ_of_mem V ⊤ _ trivial trivial

theorem fg_algebra_regular_off_closed : FGAlgebraRegularOffClosed := by
  intro k _ _ V A hA
  obtain ⟨s, rfl⟩ := hA
  choose U hGenMem3 hU using exists_open_regular_at_of_function_field V
  refine ⟨⟨⋃ y ∈ s, ((U y : Set V.X))ᶜ,
    isClosed_biUnion_finset fun y _ => (U y).isOpen.isClosed_compl⟩, ?_, ?_⟩
  · intro h
    have hη : genericPoint V.X ∈ ((⊤ : TopologicalSpace.Closeds V.X) : Set V.X) := trivial
    rw [← h] at hη
    obtain ⟨y, _, hy⟩ := Set.mem_iUnion₂.mp hη
    exact hy (hGenMem3 y)
  · intro x hx a ha
    have hxU : ∀ y ∈ s, x ∈ U y := fun y hy => by
      by_contra hn
      exact hx (Set.mem_iUnion₂.mpr ⟨y, hy, hn⟩)
    induction ha using Algebra.adjoin_induction with
    | mem y hy => exact hU y x (hxU y hy)
    | algebraMap q => exact isRegularAt_rat_algebraMap V x q
    | add y z _ _ hy hz => exact (algebraMap (V.X.presheaf.stalk x) V.K).range.add_mem hy hz
    | mul y z _ _ hy hz => exact (algebraMap (V.X.presheaf.stalk x) V.K).range.mul_mem hy hz

end ArithmeticCore.V.SchemeSetting2
