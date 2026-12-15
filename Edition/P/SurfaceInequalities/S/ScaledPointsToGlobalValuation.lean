/- Reading edition
Builds finite extensions by adjoining one element and records their membership facts. Then
matches scaled points with a nontrivial valuation subring and assembles a single real
valuation that agrees with them.
-/

import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.SurfaceInequalities.I.InputStatementsForUniformityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section ValuationTheory2

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def adjoinFiniteExtension (hb : FunctionFieldBase L t) (a : Ω) : FiniteIntermediateField L t :=
  ⟨IntermediateField.adjoin L⟮t⟯ {a},
    IntermediateField.adjoin.finiteDimensional (hb.alg.isAlgebraic a).isIntegral⟩

theorem mem_adjoinFiniteExtension_self (hb : FunctionFieldBase L t) (a : Ω) : a ∈ (adjoinFiniteExtension hb a).1 :=
  IntermediateField.mem_adjoin_simple_self _ a

theorem adjoinFiniteExtension_le_of_mem (hb : FunctionFieldBase L t) {a : Ω} {N : FiniteIntermediateField L t} (ha : a ∈ N.1) :
    (adjoinFiniteExtension hb a).1 ≤ N.1 :=
  IntermediateField.adjoin_simple_le_iff.mpr ha

theorem generator_mem_extension (N : FiniteIntermediateField L t) : t ∈ N.1 :=
  N.1.algebraMap_mem (⟨t, IntermediateField.mem_adjoin_simple_self L t⟩ : L⟮t⟯)

theorem algebraMap_mem_extension (N : FiniteIntermediateField L t) (c : L) : algebraMap L Ω c ∈ N.1 :=
  N.1.algebraMap_mem (algebraMap L L⟮t⟯ c)

theorem exists_surjective_place_projection (hc : FunctionFieldInputs) (hm : MeanValueAxioms L t) (N : FiniteIntermediateField L t) :
    ∃ π : NormalizedPlace L t → Place5 L N.1, Function.Surjective π ∧
      (∀ b b', π b = π b' ↔ NormalizedPlace.MutuallyComparable N b b') ∧ IsCurveFunctionField L N.1 ∧
      ∀ b (a : N.1), (a ∈ (π b).R ↔ b.1 a ≤ 1) := by
  obtain ⟨hRes5, π, hs, hUnit30, hAgreement2, -⟩ := hm.slot_optional_label_card_le N
  refine ⟨π, hs, hUnit30, hRes5, fun b a => ?_⟩
  rw [hc.hMemIff L N.1 (π b) a]
  by_cases ha : a = 0
  · subst ha
    simp [Place5.OrderAtLeast3]
  · rw [Place5.upperTail_iff_of_ne_zero (π b) ha]
    have hu := (hm.exists_local_uniformizer_pow_factorization N b).1
    have h := hAgreement2 b a
    have e1 : (0 : ℤ) ≤ (π b).order3 a ↔ 0 ≤ size2 (b.1 a) := by
      rw [h, mul_nonneg_iff_of_pos_right hu]
      exact Int.cast_nonneg_iff.symm
    rw [e1, size2, neg_nonneg, Real.log_nonpos_iff (NNReal.coe_nonneg _)]
    exact NNReal.coe_le_one

def matchesValuationRing (V : ValuationSubring Ω) (N : FiniteIntermediateField L t) (b : NormalizedPlace L t) : Prop :=
  ∀ a ∈ N.1, (b.1 a ≤ 1 ↔ a ∈ V)

theorem exists_matching_scaled_point (hb : FunctionFieldBase L t) (hc : FunctionFieldInputs) (hm : MeanValueAxioms L t)
    (V : ValuationSubring Ω) (hV : ∀ c : L, algebraMap L Ω c ∈ V) (hNonzero : V ≠ ⊤)
    (N : FiniteIntermediateField L t) : ∃ b, matchesValuationRing V N b := by
  obtain ⟨π, hs, -, hRes5, hr⟩ := exists_surjective_place_projection hc hm N
  have := hRes5
  let R : ValuationSubring N.1 := V.comap (algebraMap N.1 Ω)
  have hAlgebraMapMem2 : ∀ c : L, algebraMap L N.1 c ∈ R := fun c =>
    ValuationSubring.mem_comap.mpr (hV c)
  have hNeTop : R ≠ ⊤ := by
    intro h
    apply hNonzero
    have hF : ∀ a : N.1, algebraMap N.1 Ω a ∈ V := fun a => by
      have : a ∈ R := by rw [h]; exact ValuationSubring.mem_top a
      exact ValuationSubring.mem_comap.mp this
    let _ : Algebra N.1 V := ((algebraMap N.1 Ω).codRestrict V hF).toAlgebra
    have : IsScalarTower N.1 V Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have := hb.alg
    have : Algebra.IsAlgebraic N.1 Ω := Algebra.IsAlgebraic.tower_top (K := L⟮t⟯) N.1
    rw [eq_top_iff]
    intro e _
    have hi : IsIntegral N.1 e := (Algebra.IsAlgebraic.isAlgebraic e).isIntegral
    have hi' : IsIntegral V e := hi.tower_top
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi'
    rw [← hy]
    exact y.2
  obtain ⟨b, hb'⟩ := hs ⟨R, hAlgebraMapMem2, hNeTop⟩
  refine ⟨b, fun a ha => ?_⟩
  rw [← hr b ⟨a, ha⟩, hb']
  exact ValuationSubring.mem_comap

theorem matching_points_agree_on_extension (hc : FunctionFieldInputs) (hm : MeanValueAxioms L t) {V : ValuationSubring Ω}
    {N : FiniteIntermediateField L t} {b b' : NormalizedPlace L t} (h : matchesValuationRing V N b) (h' : matchesValuationRing V N b') :
    ∀ a ∈ N.1, b.1 a = b'.1 a := by
  obtain ⟨π, -, hUnit30, hRes5, hr⟩ := exists_surjective_place_projection hc hm N
  have := hRes5
  have e : π b = π b' := by
    apply Place5.ext_of_valuation_subring_eq
    ext x
    rw [hr b x, hr b' x, h x x.2, h' x x.2]
  exact (hUnit30 b b').1 e

theorem exists_global_valuation_matching (hb : FunctionFieldBase L t) (hc : FunctionFieldInputs) (hm : MeanValueAxioms L t)
    (V : ValuationSubring Ω) (hV : ∀ c : L, algebraMap L Ω c ∈ V) (hNonzero : V ≠ ⊤) :
    ∃ v : Valuation Ω ℝ≥0, ∀ (N : FiniteIntermediateField L t) (b : NormalizedPlace L t), matchesValuationRing V N b →
      ∀ a ∈ N.1, v a = b.1 a := by
  have good := exists_matching_scaled_point hb hc hm V hV hNonzero
  choose bN hGen25 using good
  let f : Ω → ℝ≥0 := fun a => (bN (adjoinFiniteExtension hb a)).1 a
  have key : ∀ (N : FiniteIntermediateField L t) (b : NormalizedPlace L t), matchesValuationRing V N b → ∀ a ∈ N.1, f a = b.1 a := by
    intro N b h a ha
    exact matching_points_agree_on_extension hc hm (hGen25 (adjoinFiniteExtension hb a))
      (fun x hx => h x (adjoinFiniteExtension_le_of_mem hb ha hx)) a (mem_adjoinFiniteExtension_self hb a)
  have two : ∀ a a' : Ω, ∃ N : FiniteIntermediateField L t, a ∈ N.1 ∧ a' ∈ N.1 := by
    intro a a'
    obtain ⟨N', hle, hs, -⟩ := hm.level (adjoinFiniteExtension hb a) {a'}
    exact ⟨N', hle (mem_adjoinFiniteExtension_self hb a), hs a' (Finset.mem_singleton_self a')⟩
  refine ⟨{
      toFun := f
      map_zero' := ?_
      map_one' := ?_
      map_mul' := ?_
      map_add_le_max' := ?_ }, ?_⟩
  · rw [key _ _ (hGen25 (adjoinFiniteExtension hb 0)) 0 (mem_adjoinFiniteExtension_self hb 0)]
    exact map_zero _
  · rw [key _ _ (hGen25 (adjoinFiniteExtension hb 1)) 1 (mem_adjoinFiniteExtension_self hb 1)]
    exact map_one _
  · intro a a'
    obtain ⟨N, ha, ha'⟩ := two a a'
    have hG := hGen25 N
    rw [key N _ hG _ (N.1.mul_mem ha ha'), key N _ hG a ha, key N _ hG a' ha']
    exact map_mul _ _ _
  · intro a a'
    obtain ⟨N, ha, ha'⟩ := two a a'
    have hG := hGen25 N
    rw [key N _ hG _ (N.1.add_mem ha ha'), key N _ hG a ha, key N _ hG a' ha']
    exact Valuation.map_add _ _ _
  · exact key

end ValuationTheory2

theorem valuation_ring_realized_by_points : PlaceFromBase := by
  rintro ⟨hc, hA⟩ L Ω _ _ _ t hb V hV
  have hm := hA.mean L Ω t hb
  by_cases hNonzero : V = ⊤
  · obtain ⟨π, hs, -, hRes5, -⟩ := exists_surjective_place_projection hc hm (adjoinFiniteExtension hb t)
    have := hRes5
    have := hc.liftExt L (adjoinFiniteExtension hb t).1
    obtain ⟨P⟩ := (inferInstance : Nonempty (Place5 L (adjoinFiniteExtension hb t).1))
    obtain ⟨b, -⟩ := hs P
    exact ⟨b, fun a _ => hNonzero ▸ ValuationSubring.mem_top a⟩
  obtain ⟨v, hV2⟩ := exists_global_valuation_matching hb hc hm V hV hNonzero
  have good := exists_matching_scaled_point hb hc hm V hV hNonzero
  obtain ⟨b₀, h₀⟩ := good (adjoinFiniteExtension hb t)
  have e₀ := hV2 _ _ h₀
  refine ⟨⟨v, fun c hc0 => ?_, ?_⟩, fun a ha => ?_⟩
  · rw [e₀ _ (algebraMap_mem_extension _ c)]
    exact b₀.2.1 c hc0
  · rcases b₀.2.2 with h | ⟨c, h⟩
    · left
      rw [e₀ _ (generator_mem_extension _)]
      exact h
    · right
      refine ⟨c, ?_⟩
      rw [e₀ _ (IntermediateField.sub_mem _ (generator_mem_extension _) (algebraMap_mem_extension _ c))]
      exact h
  · obtain ⟨b, hG⟩ := good (adjoinFiniteExtension hb a)
    have e := hV2 _ _ hG a (mem_adjoinFiniteExtension_self hb a)
    exact (hG a (mem_adjoinFiniteExtension_self hb a)).1 (e ▸ ha)

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
