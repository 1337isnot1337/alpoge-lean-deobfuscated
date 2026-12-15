/- Reading edition
Studies places of a constant field base change. Each place either restricts to a place or
makes all old functions regular, and each old place extends uniquely. Riemann–Roch spaces
and derivations also transfer.
-/

import P.Arithmetic.T.TensorProductBaseChangeMap
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2.BaseChangePlaces

open IntermediateField

section

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] [Algebra k k'] [Algebra k F'] [Algebra F F'] [IsScalarTower k k' F']
  [IsScalarTower k F F'] [IsCurveFunctionField k F] [IsCurveFunctionField k' F']

theorem comap_valuationRing_eq_top (c : FunctionFieldInputs) (P' : Place5 k' F') (h : ∀ f, P'.OrderAtLeast3 0 (algebraMap F F' f)) :
    P'.R.comap (algebraMap F F') = ⊤ := by
  ext f
  simp only [ValuationSubring.mem_comap, ValuationSubring.mem_top, iff_true]
  exact (c.hMemIff k' F' P' _).mpr (h f)


theorem comap_eq_iff_order_eq (c : FunctionFieldInputs) (hce : isBaseExtension k F k' F') (P : Place5 k F) (P' : Place5 k' F') :
    P'.R.comap (algebraMap F F') = P.R ↔ ∀ f, P'.order3 (algebraMap F F' f) = P.order3 f := by
  have hBase82 := c.localBase k F k' F' ‹_› ‹_› hce
  constructor
  · intro h
    rcases hBase82.1 P' with ⟨P0, h0, hRegular64⟩ | hreg
    · have : P0 = P := Place5.ext_of_valuation_subring_eq (h0.symm.trans h)
      subst this
      exact hRegular64
    · exact absurd (h.symm.trans (comap_valuationRing_eq_top c P' hreg)) P.ne_top
  · intro h
    ext f
    rw [ValuationSubring.mem_comap, c.hMemIff k' F' P', c.hMemIff k F P]
    by_cases hf : f = 0
    · subst hf
      simp [Place5.OrderAtLeast3]
    · have hf' : algebraMap F F' f ≠ 0 := (map_ne_zero _).mpr hf
      rw [Place5.upperTail_iff_of_ne_zero _ hf', Place5.upperTail_iff_of_ne_zero _ hf, h f]


theorem place_restricts_or_trivial (c : FunctionFieldInputs) (hce : isBaseExtension k F k' F') (P' : Place5 k' F') :
    (∃ P : Place5 k F, ∀ f, P'.order3 (algebraMap F F' f) = P.order3 f) ∨
      ∀ f, P'.OrderAtLeast3 0 (algebraMap F F' f) := by
  rcases (c.localBase k F k' F' ‹_› ‹_› hce).1 P' with ⟨P0, -, hRegular64⟩ | hreg
  · exact Or.inl ⟨P0, hRegular64⟩
  · exact Or.inr hreg


theorem existsUnique_place_extension (c : FunctionFieldInputs) (hce : isBaseExtension k F k' F') (P : Place5 k F) :
    ∃! P' : Place5 k' F', ∀ f, P'.order3 (algebraMap F F' f) = P.order3 f := by
  obtain ⟨P', hP', huniq⟩ := (c.localBase k F k' F' ‹_› ‹_› hce).2 P
  exact ⟨P', (comap_eq_iff_order_eq c hce P P').mp hP', fun Q hQ => huniq Q ((comap_eq_iff_order_eq c hce P Q).mpr hQ)⟩


theorem riemannRoch_space_baseChange (c : FunctionFieldInputs) (hce : isBaseExtension k F k' F')
    (hLinIndep22 : ∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (algebraMap F F' ∘ v))
    (E : Divisor2 k F) (E' : Divisor2 k' F')
    (h1 : ∀ P P', (∀ f, P'.order3 (algebraMap F F' f) = P.order3 f) → E' P' = E P)
    (h2 : ∀ P', (∀ f, P'.OrderAtLeast3 0 (algebraMap F F' f)) → E' P' = 0) :
    riemannRochSpace2 k' E' = .span k' (algebraMap F F' '' riemannRochSpace2 k E) := by
  have hBase82 := c.localBase k F k' F' ‹_› ‹_› hce
  have := c.finiteDim k F E
  have := c.finiteDim k' F' E'
  have hrank := c.frameLocal k F k' F' ‹_› ‹_› hce E E'
    (fun P P' h => h1 P P' ((comap_eq_iff_order_eq c hce P P').mp h))
    (fun P' h => by
      rcases hBase82.1 P' with ⟨P0, h0, -⟩ | hreg
      · exact absurd h0 (h P0)
      · exact h2 P' hreg)
  have hle : Submodule.span k' (algebraMap F F' '' riemannRochSpace2 k E) ≤ riemannRochSpace2 k' E' := by
    rw [Submodule.span_le]
    rintro _ ⟨f, hf, rfl⟩
    rw [SetLike.mem_coe, c.spaceMono k' F' E']
    rw [SetLike.mem_coe, c.spaceMono k F E] at hf
    intro P'
    by_cases hZero53 : f = 0
    · subst hZero53
      simp [Place5.OrderAtLeast3]
    have hMapNeZero : algebraMap F F' f ≠ 0 := (map_ne_zero _).mpr hZero53
    rcases hBase82.1 P' with ⟨P0, -, hRegular64⟩ | hreg
    · rw [h1 P0 P' hRegular64, Place5.upperTail_iff_of_ne_zero _ hMapNeZero, hRegular64]
      exact (Place5.upperTail_iff_of_ne_zero _ hZero53).mp (hf P0)
    · rw [h2 P' hreg, neg_zero]
      exact hreg f
  let b := Module.finBasis k (riemannRochSpace2 k E)
  let v : Fin (Module.finrank k (riemannRochSpace2 k E)) → F := fun i => (b i : F)
  have hWitness : LinearIndependent k v := b.linearIndependent.map' _ (Submodule.ker_subtype _)
  have hSmulCompat : ∀ (r : k) (g : F), algebraMap F F' (r • g) = algebraMap k k' r • algebraMap F F' g := by
    intro r g
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have hSpanImageEq : Submodule.span k' (algebraMap F F' '' riemannRochSpace2 k E) =
      Submodule.span k' (Set.range (algebraMap F F' ∘ v)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      have hsum : f = ∑ i, b.repr ⟨f, hf⟩ i • v i := by
        have h := congrArg (riemannRochSpace2 k E).subtype (b.sum_repr ⟨f, hf⟩)
        rw [map_sum] at h
        simp only [map_smul, Submodule.subtype_apply] at h
        exact h.symm
      rw [SetLike.mem_coe, hsum, map_sum]
      refine sum_mem fun i _ => ?_
      rw [hSmulCompat]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨v i, (b i).2, rfl⟩)
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [hrank, hSpanImageEq, finrank_span_eq_card (hLinIndep22 _ v hWitness), Fintype.card_fin]


theorem exists_derivation_lift_baseChange (c : FunctionFieldInputs) (hce : isBaseExtension k F k' F') (d : Derivation ℤ k k)
    (a : Derivation ℤ F F) (d' : Derivation ℤ k' k') (hl : ExtendsDerivation d a)
    (hd : ∀ x, d' (algebraMap k k' x) = algebraMap k k' (d x)) :
    ∃ a' : Derivation ℤ F' F', ExtendsDerivation d' a' ∧ ∀ f, a' (algebraMap F F' f) = algebraMap F F' (a f) := by
  obtain ⟨A, hA1, hA2⟩ := (c.frameSetup k F k' F' ‹_› ‹_› hce).2 a d' d hl hd
  exact ⟨A, hA2, hA1⟩


end

end BaseChangePlaces

open BaseChangePlaces in
theorem base_change_properties : ScalarExtensionBasicsStep := by
  intro c k F k' F' _ _ _ _ _ _ _ _ i j hij
  let : Algebra k k' := i.toAlgebra
  let : Algebra F F' := j.toAlgebra
  let : Algebra k F' := (j.comp (algebraMap k F)).toAlgebra
  have : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k k' F' := IsScalarTower.of_algebraMap_eq hij.comm
  have hinj : Function.Injective (baseChangeHom2 k F k' F') :=
    tensor_map_injective c.auxD hij.free
  have hgen : IntermediateField.adjoin k' (Set.range (algebraMap F F')) = ⊤ := hij.gen
  have hF' : IsCurveFunctionField k' F' := curveFunctionField_of_injective hinj hgen
  have hce : isBaseExtension k F k' F' :=
    ⟨hgen, fun a b h => hinj (by rwa [sectionProductBilinear_eq_productMap, sectionProductBilinear_eq_productMap])⟩
  have hLinIndep22 : ∀ (ι : Type) (v : ι → F), LinearIndependent k v →
      LinearIndependent k' (algebraMap F F' ∘ v) := fun ι v hWitness => linearIndependent_map_of_injective hinj v hWitness
  exact ⟨hF', c.localLift2 k F k' F' ‹_› hF' hce, fun x hx => transcendental_of_injective_base_change hinj x hx, hLinIndep22,
    place_restricts_or_trivial c hce, existsUnique_place_extension c hce, fun E E' h1 h2 => riemannRoch_space_baseChange c hce hLinIndep22 E E' h1 h2,
    fun d a d' hl hd => exists_derivation_lift_baseChange c hce d a d' hl hd⟩


end ArithmeticCore.ValuedFunctionFields.curve2
