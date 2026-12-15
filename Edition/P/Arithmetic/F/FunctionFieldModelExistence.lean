/- Reading edition
Constructs a function field model for an irreducible bivariate polynomial as the adjoined
root over the fraction field of ℚ[X], showing the base variable is transcendental and the
degree matches.
-/

module
public import P.Arithmetic.C.CurveCountingInputStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
open Polynomial IntermediateField

namespace FunctionFieldModelExists

abbrev mapToFractionField (G : ℚ[X][X]) : (FractionRing ℚ[X])[X] := G.map (algebraMap ℚ[X] (FractionRing ℚ[X]))

abbrev baseVariable3 (G : ℚ[X][X]) : AdjoinRoot (mapToFractionField G) := algebraMap ℚ[X] _ X

theorem irreducible_map_fraction {G : ℚ[X][X]} (hG : Irreducible G) (hpos : 0 < G.natDegree) :
    Irreducible (mapToFractionField G) :=
  (hG.isPrimitive hpos.ne').irreducible_iff_irreducible_map_fraction_map.mp hG

theorem aeval_base_eq_algebraMap (G : ℚ[X][X]) (p : ℚ[X]) : aeval (baseVariable3 G) p = algebraMap ℚ[X] _ p := by
  rw [baseVariable3, aeval_algebraMap_apply, aeval_X_left_apply]


theorem transcendental_base_variable (G : ℚ[X][X]) [Fact (Irreducible (mapToFractionField G))] : Transcendental ℚ (baseVariable3 G) := by
  have hinj : Function.Injective (algebraMap ℚ[X] (AdjoinRoot (mapToFractionField G))) := by
    rw [IsScalarTower.algebraMap_eq ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (mapToFractionField G))]
    exact (algebraMap (FractionRing ℚ[X]) _).injective.comp (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))
  rw [baseVariable3, transcendental_algebraMap_iff hinj]
  exact transcendental_X ℚ

theorem eval_root_eq_zero (G : ℚ[X][X]) :
    G.eval₂ (aeval (baseVariable3 G) : ℚ[X] →ₐ[ℚ] _).toRingHom (AdjoinRoot.root (mapToFractionField G)) = 0 := by
  have h : (aeval (baseVariable3 G) : ℚ[X] →ₐ[ℚ] _).toRingHom =
      (AdjoinRoot.of (mapToFractionField G)).comp (algebraMap ℚ[X] (FractionRing ℚ[X])) := by
    ext p
    · exact DFunLike.congr_fun (RingHom.ext_rat _ _) p
    · simp [baseVariable3, IsScalarTower.algebraMap_apply ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (mapToFractionField G))]
  rw [h, ← eval₂_map, AdjoinRoot.eval₂_root]

theorem mem_adjoin_base_iff (G : ℚ[X][X]) [Fact (Irreducible (mapToFractionField G))] (z : AdjoinRoot (mapToFractionField G)) :
    z ∈ ℚ⟮baseVariable3 G⟯ ↔ ∃ f, algebraMap (FractionRing ℚ[X]) _ f = z := by
  constructor
  · intro hz
    have hle : ℚ⟮baseVariable3 G⟯ ≤ (IsScalarTower.toAlgHom ℚ (FractionRing ℚ[X]) (AdjoinRoot (mapToFractionField G))).fieldRange :=
      adjoin_simple_le_iff.mpr ⟨algebraMap ℚ[X] _ X,
        (IsScalarTower.algebraMap_apply ℚ[X] (FractionRing ℚ[X]) (AdjoinRoot (mapToFractionField G)) X).symm⟩
    exact hle hz
  · rintro ⟨f, rfl⟩
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective ℚ[X] f
    have hmem (p : ℚ[X]) : algebraMap (FractionRing ℚ[X]) (AdjoinRoot (mapToFractionField G))
        (algebraMap ℚ[X] _ p) ∈ ℚ⟮baseVariable3 G⟯ := by
      rw [← IsScalarTower.algebraMap_apply, ← aeval_base_eq_algebraMap]
      exact algebra_adjoin_le_adjoin ℚ _ (aeval_mem_adjoin_singleton ℚ (baseVariable3 G))
    rw [map_div₀]
    exact div_mem (hmem a) (hmem b)

theorem natDegree_eq_finrank (G : ℚ[X][X]) [Fact (Irreducible (mapToFractionField G))] :
    G.natDegree = Module.finrank ℚ⟮baseVariable3 G⟯ (AdjoinRoot (mapToFractionField G)) := by
  let i : FractionRing ℚ[X] ≃+* ℚ⟮baseVariable3 G⟯ := RingEquiv.ofBijective
    ((algebraMap (FractionRing ℚ[X]) _).codRestrict ℚ⟮baseVariable3 G⟯
      fun f => (mem_adjoin_base_iff G _).mpr ⟨f, rfl⟩)
    ⟨fun f g h => (algebraMap (FractionRing ℚ[X]) (AdjoinRoot (mapToFractionField G))).injective
      (congrArg Subtype.val h),
     fun z => by
      obtain ⟨f, hf⟩ := (mem_adjoin_base_iff G z).mp z.2
      exact ⟨f, Subtype.ext hf⟩⟩
  have hMappedGNeZero : mapToFractionField G ≠ 0 := (Fact.out : Irreducible (mapToFractionField G)).ne_zero
  rw [← Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl _) (RingHom.ext fun _ => rfl),
    (AdjoinRoot.powerBasis hMappedGNeZero).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_map_eq_of_injective (IsFractionRing.injective ℚ[X] (FractionRing ℚ[X]))]

theorem adjoin_base_variable_root_eq_top (G : ℚ[X][X]) [Fact (Irreducible (mapToFractionField G))] :
    ℚ⟮baseVariable3 G, AdjoinRoot.root (mapToFractionField G)⟯ = ⊤ := by
  refine eq_top_iff.mpr fun z _ => AdjoinRoot.induction_on _ z fun p => ?_
  have hcoeff (f : FractionRing ℚ[X]) : algebraMap (FractionRing ℚ[X]) _ f ∈
      ℚ⟮baseVariable3 G, AdjoinRoot.root (mapToFractionField G)⟯ :=
    adjoin.mono ℚ _ _ (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
      ((mem_adjoin_base_iff G _).mpr ⟨f, rfl⟩)
  have hRootMemAdjoin : AdjoinRoot.root (mapToFractionField G) ∈ ℚ⟮baseVariable3 G, AdjoinRoot.root (mapToFractionField G)⟯ :=
    subset_adjoin ℚ _ (Set.mem_insert_of_mem _ rfl)
  rw [← AdjoinRoot.aeval_eq, aeval_eq_sum_range]
  exact sum_mem fun i _ => by
    rw [Algebra.smul_def]
    exact mul_mem (hcoeff _) (pow_mem hRootMemAdjoin _)

end FunctionFieldModelExists

open FunctionFieldModelExists in
theorem function_field_model_exists : FunctionFieldModelExists := by
  intro G hG hpos
  have : Fact (Irreducible (mapToFractionField G)) := ⟨irreducible_map_fraction hG hpos⟩
  exact ⟨AdjoinRoot (mapToFractionField G), inferInstance, inferInstance, baseVariable3 G, AdjoinRoot.root (mapToFractionField G),
    { transcendental := transcendental_base_variable G
      adjoin_eq := adjoin_base_variable_root_eq_top G
      root := eval_root_eq_zero G
      natDegree_pos := hpos
      natDegree_eq := natDegree_eq_finrank G }⟩

end ArithmeticCore.IntegralPointCounting2.SaturatedFiltration
