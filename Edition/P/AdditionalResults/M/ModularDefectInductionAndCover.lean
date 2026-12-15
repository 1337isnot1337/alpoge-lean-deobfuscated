/- Reading edition
Runs the induction on dimension for modular rank and transcendence bounds, analyses
minimal witness sets and defect drops of prime ideals, and combines these into finite
cover and special point assembly statements.
-/

import Mathlib
import P.AdditionalResults.M.ModularDefectAndFinitenessStatements
import P.AdditionalResults.U.UltrapowerModularRankReduction
import P.AdditionalResults.M.ModularUnlikelyIntersectionsSetup
import P.AdditionalResults.M.ModularPolynomialFromNorms
import P.AdditionalResults.J.JInvariantAnalyticProperties
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs
import P.AdditionalResults.H.HeckeFixedPointsAlgebraicInstance
import P.AdditionalResults.D.DifferentialFrameDefinitions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.Z.ExplicitBoundsAndTwoVarietyInputs

open ModularUnlikelyIntersections (IsModularRelated IsCM2 complexZeroLocus)
open Classical

theorem dimension_bound_step {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : CyclicIsogenyBounds.UniformHeightInequality A B) (hPrem : CountingGivesAnalyticArc)
    (hDichotomy5 : ModularFiniteness.DifferentialModularRankDichotomy) (hK2 : OperatorAnticommutators) (hProdNorm3 : ProductExpansionNormBounds) (hClifford : DimensionBoundStatement) (n : ℕ) (ih : ∀ n' < n, UnlikelyIntersectionBound n') :
    AlgebraicDimensionBound n := by
  intro K0 hK0 x r hTransc4 halg
  by_cases hrn : r < n
  · obtain ⟨x', T, hCentralizer, a, hDominance, -, hDistSq, hrk, hT, hGProperty, hEventually25⟩ :=
      hK2 A B hA hU hPrem n K0 hK0 x r hrn hTransc4 halg
    rw [← hrk]
    refine hClifford hDichotomy5 n ih K0 hK0 x' r hDistSq T hCentralizer a hDominance hT hGProperty ?_
    filter_upwards [hEventually25] with m hm
    obtain ⟨hFormula, g, z, hAlong, hZNe2⟩ := hm
    exact ⟨hFormula, g, z, hAlong, hZNe2, hProdNorm3 hDichotomy5 n K0 hK0 T hCentralizer a (baseChangeGenerators hDominance) g z (x' m) hFormula hAlong hZNe2⟩
  · have h1 : (n : ℕ∞) ≤ (r : ℕ∞) := by exact_mod_cast (not_lt.mp hrn)
    exact le_trans h1 le_self_add

theorem dimension_bound_all {A : ℝ} {B : ℕ} (hA : 1 ≤ A) (hU : CyclicIsogenyBounds.UniformHeightInequality A B) (hPrem : CountingGivesAnalyticArc)
    (hDichotomy5 : ModularFiniteness.DifferentialModularRankDichotomy) (hK1 : AdjointPairs) (hK2 : OperatorAnticommutators) (hProdNorm3 : ProductExpansionNormBounds) (hClifford : DimensionBoundStatement) : ∀ n, UnlikelyIntersectionBound n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih => exact hK1 n (dimension_bound_step hA hU hPrem hDichotomy5 hK2 hProdNorm3 hClifford n ih)

theorem induction_gives_bound : InductionGivesUniformBound := by
  intro hDichotomy5 hK1 hK2 hProdNorm3 hClifford A B hA hU hPrem n
  exact dimension_bound_all hA hU hPrem hDichotomy5 hK1 hK2 hProdNorm3 hClifford n

theorem isModularRelated_one_refl (z : ℂ) : IsModularRelated 1 z z := by
  obtain ⟨τ, hτ⟩ := ModularUnlikelyIntersections.J.siegel_action_properties z
  exact ⟨τ, τ, by simp, hτ.symm, hτ.symm⟩

theorem hasModularRank_card {n : ℕ} (Y : Set (Fin n → ℂ)) : ModularFiniteness.HasModularRankAtMost Y n :=
  ⟨Finset.univ, by simp, fun i =>
    Or.inr ⟨i, Finset.mem_univ i, 1, fun x _ => isModularRelated_one_refl (x i)⟩⟩

theorem quotientTrdeg_le {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ModularFiniteness.quotientTranscendenceDegree q ≤ n := by
  unfold ModularFiniteness.quotientTranscendenceDegree
  have h1 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q) ≤
      Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) :=
    trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ q) Ideal.Quotient.mk_surjective
  have h2 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) = n := by
    rw [MvPolynomial.trdeg_of_isDomain]
    simp
  rw [h2] at h1
  have h3 := Cardinal.toNat_le_toNat h1 Cardinal.natCast_lt_aleph0
  simpa using h3

theorem sectionMassDefect_bounds {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) :
    -(n : ℤ) ≤ ModularFiniteness.sectionMassDefect q ∧ ModularFiniteness.sectionMassDefect q ≤ n := by
  unfold ModularFiniteness.sectionMassDefect
  have h1 : sInf {r : ℕ | ModularFiniteness.HasModularRankAtMost (complexZeroLocus q) r} ≤ n := Nat.sInf_le (hasModularRank_card _)
  have h2 := quotientTrdeg_le q
  generalize sInf {r : ℕ | ModularFiniteness.HasModularRankAtMost (complexZeroLocus q) r} = s at h1 ⊢
  generalize ModularFiniteness.quotientTranscendenceDegree q = d at h2 ⊢
  constructor <;> omega

theorem finite_basis_gives_minimal : ModularFiniteness.Z.FiniteBasisGivesFiniteMinimal := by
  intro hDataZ n p hp
  choose Qs hQs hcov using fun e : ℤ => hDataZ n p hp e
  refine Set.Finite.subset ((Finset.Icc (-(n : ℤ) + 1) (n + 1)).finite_toSet.biUnion
    fun e _ => (Qs e).finite_toSet) ?_
  rintro q ⟨hq, hpq, hqBound⟩
  have hb := sectionMassDefect_bounds q
  obtain ⟨q', hqMem2, hqProp3⟩ := hcov (ModularFiniteness.sectionMassDefect q + 1) q hq hpq (by omega)
  have hqEq : q' = q := by
    by_contra hNonzero
    have hlt : q' < q := lt_of_le_of_ne hqProp3 hNonzero
    have h1 := hqBound q' (hQs _ q' hqMem2).1 (hQs _ q' hqMem2).2.1 hlt
    have h2 := (hQs _ q' hqMem2).2.2
    omega
  rw [hqEq] at hqMem2
  exact Set.mem_biUnion (x := ModularFiniteness.sectionMassDefect q + 1)
    (by rw [Finset.coe_Icc, Set.mem_Icc]; constructor <;> omega) (Finset.mem_coe.mpr hqMem2)


theorem modular_related_trans {N M : ℕ} {x y w : ℂ} (h1 : IsModularRelated N x y) (h2 : IsModularRelated M y w) :
    ∃ K : ℕ, IsModularRelated K x w :=
  ModularUnlikelyIntersections.J.isogeny_trans_spec N M x y w h1 h2

theorem cm_of_related {N : ℕ} {x y : ℂ} (h : IsModularRelated N x y) (hx : IsCM2 x) : IsCM2 y :=
  (ModularUnlikelyIntersections.J.isogeny_preserves_cm_spec N x y h).1 hx

theorem cm_of_self_related {N : ℕ} {x : ℂ} (hN : 2 ≤ N) (h : IsModularRelated N x x) : IsCM2 x :=
  (ModularUnlikelyIntersections.J.cm_iff_self_isogeny_spec x).2 ⟨N, hN, h⟩

theorem cm_algebraic {x : ℂ} (hx : IsCM2 x) : x ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨N, hN, h⟩ := (ModularUnlikelyIntersections.J.cm_iff_self_isogeny_spec x).1 hx
  exact ModularUnlikelyIntersections.C.modular_result N hN x h

theorem countable_adjoin_finset (s : Finset ℂ) :
    Countable (IntermediateField.adjoin ℚ (s : Set ℂ)) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le (F := ℚ) (s : Set ℂ)).trans ?_
  exact sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl

theorem adjoin_finset_fg (s : Finset ℂ) : (IntermediateField.adjoin ℚ (s : Set ℂ)).FG := ⟨s, rfl⟩

theorem hasModularRank_iff {n : ℕ} (x : Fin n → ℂ) (r : ℕ) :
    hasModularRankAtMost x r ↔ ∃ T : Finset (Fin n), T.card ≤ r ∧
      ∀ i, IsCM2 (x i) ∨ ∃ a ∈ T, ∃ N : ℕ, IsModularRelated N (x a) (x i) := by
  unfold hasModularRankAtMost ModularFiniteness.HasModularRankAtMost
  constructor
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i => ?_⟩
    rcases h i with ⟨c, hc, hcx⟩ | ⟨a, ha, N, hN⟩
    · left
      rw [hcx x (Set.mem_singleton x)]
      exact hc
    · exact Or.inr ⟨a, ha, N, hN x (Set.mem_singleton x)⟩
  · rintro ⟨T, hT, h⟩
    refine ⟨T, hT, fun i => ?_⟩
    rcases h i with hc | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨x i, hc, fun y hy => by rw [Set.mem_singleton_iff.mp hy]⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hN⟩

theorem minimal_witness_no_translation {n : ℕ} (hCountableFieldInput : GenericPointExists) (hResidueSeparation : EffectiveResidueSeparation) (p : Ideal (MvPolynomial (Fin n) ℂ))
    (hp : p.IsPrime) (T' : Finset (Fin n)) (hT' : IsMinimalRankWitness p T') :
    ∀ i ∈ T', ∀ k ∈ T', ∀ N : ℕ, ¬ ∀ y ∈ complexZeroLocus p, ModularUnlikelyIntersections.IsTranslationBound N y i k := by
  intro i hi k hk N hEvalZero34
  obtain ⟨x, hxV, -, hxg⟩ := hCountableFieldInput n p hp _ (countable_adjoin_finset ∅)
  have hMinRank := (hResidueSeparation n p hp x hxV hxg).2
  have hrel := hEvalZero34 x hxV
  have hle : hasModularRankAtMost x (T'.card - 1) := by
    rw [hasModularRank_iff]
    by_cases hik : i = k
    · rw [← hik] at hrel
      have map6 : IsCM2 (x i) := cm_of_self_related (hrel.2 rfl) hrel.1
      refine ⟨T'.erase i, by rw [Finset.card_erase_of_mem hi], fun j => ?_⟩
      rcases hT'.1 j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
      · left
        rw [hcx x hxV]
        exact hc
      · by_cases hai : a = i
        · rw [hai] at haM
          exact Or.inl (cm_of_related (haM x hxV) map6)
        · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hai, ha⟩, M, haM x hxV⟩
    · refine ⟨T'.erase k, by rw [Finset.card_erase_of_mem hk], fun j => ?_⟩
      rcases hT'.1 j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
      · left
        rw [hcx x hxV]
        exact hc
      · by_cases hak : a = k
        · rw [hak] at haM
          obtain ⟨K, hK⟩ := modular_related_trans hrel.1 (haM x hxV)
          exact Or.inr ⟨i, Finset.mem_erase.mpr ⟨hik, hi⟩, K, hK⟩
        · exact Or.inr ⟨a, Finset.mem_erase.mpr ⟨hak, ha⟩, M, haM x hxV⟩
  have h1 : ModularFiniteness.HasModularRankAtMost (complexZeroLocus p) (T'.card - 1) := (hMinRank _).mpr hle
  have h2 := Nat.sInf_le (show T'.card - 1 ∈ {r : ℕ | ModularFiniteness.HasModularRankAtMost (complexZeroLocus p) r} from h1)
  rw [← hT'.2] at h2
  have h3 : 0 < T'.card := Finset.card_pos.mpr ⟨i, hi⟩
  omega

noncomputable def restrictToFinset {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) : Fin T'.card → ℂ :=
  fun a => u (T'.equivFin.symm a)

theorem slotPoint_apply {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) (ht : t ∈ T') :
    restrictToFinset T' u (T'.equivFin ⟨t, ht⟩) = u t := by
  simp [restrictToFinset]

noncomputable def slotSource {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) :
    Finset (Fin T'.card) :=
  if h : t ∈ T' then {T'.equivFin ⟨t, h⟩}
  else if h2 : ∃ b, b ∈ T' ∧ ∃ M : ℕ, IsModularRelated M (u b) (u t) then
    {T'.equivFin ⟨h2.choose, h2.choose_spec.1⟩}
  else ∅

theorem slotSource_card_le {n : ℕ} (T' : Finset (Fin n)) (u : Fin n → ℂ) (t : Fin n) :
    (slotSource T' u t).card ≤ 1 := by
  unfold slotSource
  split_ifs <;> simp

theorem rank_slotPoint {n : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} {T' : Finset (Fin n)}
    (hT : IsCoveredBySpecialOrIsogenous (complexZeroLocus p) T') {u : Fin n → ℂ} (hu : u ∈ complexZeroLocus p) {r : ℕ} (hr : hasModularRankAtMost u r) :
    hasModularRankAtMost (restrictToFinset T' u) r := by
  rw [hasModularRank_iff] at hr ⊢
  obtain ⟨coverSet, hTm, hMinRank⟩ := hr
  refine ⟨coverSet.biUnion (slotSource T' u), ?_, fun j => ?_⟩
  · refine le_trans Finset.card_biUnion_le (le_trans ?_ hTm)
    calc ∑ t ∈ coverSet, (slotSource T' u t).card ≤ ∑ _t ∈ coverSet, 1 :=
          Finset.sum_le_sum fun t _ => slotSource_card_le T' u t
      _ = coverSet.card := by simp
  · rcases hMinRank (T'.equivFin.symm j) with map6 | ⟨t, ht, N, hN⟩
    · exact Or.inl map6
    · by_cases htT : t ∈ T'
      · refine Or.inr ⟨T'.equivFin ⟨t, htT⟩, Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩, N, ?_⟩
        · unfold slotSource
          rw [dif_pos htT]
          exact Finset.mem_singleton_self _
        · rw [slotPoint_apply]
          exact hN
      · by_cases h2 : ∃ b, b ∈ T' ∧ ∃ M : ℕ, IsModularRelated M (u b) (u t)
        · obtain ⟨K, hK⟩ := modular_related_trans h2.choose_spec.2.choose_spec hN
          refine Or.inr ⟨T'.equivFin ⟨h2.choose, h2.choose_spec.1⟩,
            Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩, K, ?_⟩
          · unfold slotSource
            rw [dif_neg htT, dif_pos h2]
            exact Finset.mem_singleton_self _
          · rw [slotPoint_apply]
            exact hK
        · rcases hT t with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
          · rw [hcx u hu] at hN
            exact Or.inl (cm_of_related hN hc)
          · exact absurd ⟨a, ha, M, haM u hu⟩ h2

theorem isAlgebraic_mono_field {K1 K2 : Type} [Field K1] [Field K2] [Algebra K1 ℂ] [Algebra K2 ℂ]
    (S1 : IntermediateField K1 ℂ) (WeightedMaximum : IntermediateField K2 ℂ) (h : ∀ z ∈ S1, z ∈ WeightedMaximum) {y : ℂ}
    (hy : IsAlgebraic S1 y) : IsAlgebraic WeightedMaximum y := by
  let i : S1 →+* WeightedMaximum :=
    { toFun := fun a => ⟨a.1, h a.1 a.2⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ => Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  obtain ⟨P, hP, hEvalZero⟩ := hy
  refine ⟨P.map i, (Polynomial.map_ne_zero_iff i.injective).mpr hP, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hEvalZero
  have hc : (algebraMap WeightedMaximum ℂ).comp i = algebraMap S1 ℂ := RingHom.ext fun _ => rfl
  rw [hc]
  exact hEvalZero

theorem isAlgebraic_over_slots {n : ℕ} (hAux59 : relationAxioms) {p : Ideal (MvPolynomial (Fin n) ℂ)} {T' : Finset (Fin n)}
    (hT : IsCoveredBySpecialOrIsogenous (complexZeroLocus p) T') {u : Fin n → ℂ} (hu : u ∈ complexZeroLocus p) (K0 : IntermediateField ℚ ℂ) :
    ∀ z ∈ Set.range u, IsAlgebraic (IntermediateField.adjoin K0 (Set.range (restrictToFinset T' u))) z := by
  set E := IntermediateField.adjoin K0 (Set.range (restrictToFinset T' u)) with hE
  let algClosure : IntermediateField E ℂ := algebraicClosure E ℂ
  have hSubset : ∀ z ∈ E, z ∈ algClosure := fun z hz => by
    have h1 : IsAlgebraic E (algebraMap E ℂ ⟨z, hz⟩) := isAlgebraic_algebraMap _
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mpr h1
  have hqb : ∀ z ∈ algebraicClosure ℚ ℂ, z ∈ algClosure := fun z hz => by
    have h1 : IsAlgebraic ℚ z := (mem_algebraicClosure_iff (F := ℚ) (E := ℂ)).mp hz
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mpr (h1.tower_top E)
  have hAlgRestrict : ∀ y : ℂ, IsAlgebraic algClosure y → IsAlgebraic E y := fun y hy => hy.restrictScalars (R := E)
  let intermediateField3 : IntermediateField ModularUnlikelyIntersections.AlgNumbers ℂ :=
    { carrier := (algClosure : Set ℂ)
      mul_mem' := fun ha hb => algClosure.mul_mem ha hb
      one_mem' := algClosure.one_mem
      add_mem' := fun ha hb => algClosure.add_mem ha hb
      zero_mem' := algClosure.zero_mem
      algebraMap_mem' := fun z => hqb z z.2
      inv_mem' := fun x hx => algClosure.inv_mem hx }
  rintro _ ⟨j, rfl⟩
  by_cases hj : j ∈ T'
  · have h1 : u j ∈ E := by
      apply IntermediateField.subset_adjoin
      exact ⟨T'.equivFin ⟨j, hj⟩, slotPoint_apply T' u j hj⟩
    exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mp (hSubset _ h1)
  · rcases hT j with ⟨c, hc, hcx⟩ | ⟨a, ha, M, haM⟩
    · rw [← hcx u hu] at hc
      exact (mem_algebraicClosure_iff (F := E) (E := ℂ)).mp (hqb _ (cm_algebraic hc))
    · have h1 := hAux59 M (u a) (u j) (haM u hu)
      have hua : u a ∈ algClosure := hSubset _ (IntermediateField.subset_adjoin _ _
        ⟨T'.equivFin ⟨a, ha⟩, slotPoint_apply T' u a ha⟩)
      have hle : IntermediateField.adjoin ModularUnlikelyIntersections.AlgNumbers {u a} ≤ intermediateField3 :=
        IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hua)
      exact hAlgRestrict _ (isAlgebraic_mono_field _ algClosure (fun z hz => hle hz) h1)

theorem trdeg_range_le_slots {n : ℕ} (hSystemInput : ModularFiniteness.S.AlgebraicUnionPreservesDegree) (hAux59 : relationAxioms) {p : Ideal (MvPolynomial (Fin n) ℂ)}
    {T' : Finset (Fin n)} (hT : IsCoveredBySpecialOrIsogenous (complexZeroLocus p) T') {u : Fin n → ℂ} (hu : u ∈ complexZeroLocus p)
    (K0 : IntermediateField ℚ ℂ) :
    ModularFiniteness.growthRate K0 (Set.range u) ≤ ModularFiniteness.growthRate K0 (Set.range (restrictToFinset T' u)) := by
  have h := hSystemInput K0 ℂ (Set.range u) (Set.range (restrictToFinset T' u)) (isAlgebraic_over_slots hAux59 hT hu K0)
  rw [← h]
  exact Matroid.eRk_mono _ Set.subset_union_left

theorem aeval_germ {K0 : Type} [Field K0] [Algebra K0 ℂ] [Algebra K0 (Germs ℂ)]
    (h0 : ∀ a : K0, algebraMap K0 (Germs ℂ) a =
      (Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ a) : Germs ℂ))
    {σ : Type} (v : σ → ℕ → ℂ) (F : MvPolynomial σ K0) :
    MvPolynomial.aeval (fun a => (Filter.Germ.ofFun (v a) : Germs ℂ)) F =
      (Filter.Germ.ofFun (fun m => MvPolynomial.aeval (fun a => v a m) F) : Germs ℂ) := by
  induction F using MvPolynomial.induction_on
  next a =>
    simp only [MvPolynomial.aeval_C, h0]
  next f g hf hg =>
    simp only [map_add, hf, hg]
    rfl
  next f i hf =>
    simp only [map_mul, MvPolynomial.aeval_X, hf]
    rfl

theorem eRk_le_of_no_indep {K L : Type} [Field K] [Field L] [Algebra K L] {ι : Type} (v : ι → L)
    (d : ℕ) (hNotIndep3 : ∀ S : Finset ι, S.card = d + 1 → ¬ AlgebraicIndependent K (fun a : S => v a)) :
    (AlgebraicIndependent.matroid K L).eRk (Set.range v) ≤ d := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨I, hI⟩ := (AlgebraicIndependent.matroid K L).exists_isBasis' (Set.range v)
  have hIc := hI.encard_eq_eRk
  have hk : ((d + 1 : ℕ) : ℕ∞) ≤ I.encard := by
    rw [hIc]
    push_cast
    exact Order.add_one_le_of_lt hlt
  obtain ⟨J, hJI, hJCard⟩ := Set.exists_subset_encard_eq hk
  have hJIndep : AlgebraicIndependent K (fun z : J => (z : L)) := hI.indep.subset hJI
  have hJRange : J ⊆ Set.range v := hJI.trans hI.subset
  have hJFinite : J.Finite := Set.finite_of_encard_eq_coe hJCard
  have hJNonempty : J.Nonempty := Set.nonempty_of_encard_ne_zero (by rw [hJCard]; simp)
  obtain ⟨z0, hZNe2⟩ := hJNonempty
  obtain ⟨i0, -⟩ := hJRange hZNe2
  have : Nonempty ι := ⟨i0⟩
  have hg : ∀ z ∈ J, v (Function.invFun v z) = z := fun z hz => Function.invFun_eq (hJRange hz)
  let S : Finset ι := hJFinite.toFinset.image (Function.invFun v)
  have hinj : Set.InjOn (Function.invFun v) J := fun z hz z' hz' h => by
    rw [← hg z hz, ← hg z' hz', h]
  have hS : S.card = d + 1 := by
    rw [Finset.card_image_of_injOn (by rw [Set.Finite.coe_toFinset]; exact hinj)]
    have h1 := hJFinite.encard_eq_coe_toFinset_card
    rw [hJCard] at h1
    exact_mod_cast h1.symm
  apply hNotIndep3 S hS
  have hS' : ∀ a ∈ S, v a ∈ J ∧ Function.invFun v (v a) = a := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    have hzJ : z ∈ J := (Set.Finite.mem_toFinset hJFinite).mp hz
    rw [hg z hzJ]
    exact ⟨hzJ, rfl⟩
  let φ : S → J := fun a => ⟨v a, (hS' a.1 a.2).1⟩
  have hφ : Function.Injective φ := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    have h1 : v a = v b := congrArg Subtype.val h
    apply Subtype.ext
    change a = b
    rw [← (hS' a ha).2, ← (hS' b hb).2, h1]
  exact hJIndep.comp φ hφ

theorem germTrdeg_le_of_relations {K0 : IntermediateField ℚ ℂ} {m : ℕ} (x : ℕ → Fin m → ℂ) (d : ℕ)
    (hNotIndep3 : ∀ S : Finset (Fin m), S.card = d + 1 → ∃ F : MvPolynomial S K0, F ≠ 0 ∧
      ∀ k, MvPolynomial.aeval (fun a : S => x k a) F = 0) :
    germTrdeg K0 (Set.range (germPoint x)) ≤ d := by
  letI : Algebra K0 (Germs ℂ) := (constGerm.comp (algebraMap K0 ℂ)).toAlgebra
  refine eRk_le_of_no_indep (K := K0) (germPoint x) d ?_
  intro S hS hind
  obtain ⟨F, hF, hFSpec⟩ := hNotIndep3 S hS
  apply hF
  refine (algebraicIndependent_iff.mp hind) F ?_
  have h1 := aeval_germ (K0 := K0) (fun _ => rfl) (fun (a : S) (k : ℕ) => x k a) F
  have h2 : (fun a : S => germPoint x a) =
      (fun a : S => (Filter.Germ.ofFun (fun k => x k a) : Germs ℂ)) := rfl
  rw [h2, h1]
  simp only [hFSpec]
  rfl

theorem exists_relation_of_trdeg {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) {m : ℕ} (e : Fin m → Fin n)
    (S : Finset (Fin m)) (hS : S.card = ModularFiniteness.quotientTranscendenceDegree p + 1) :
    ∃ G : MvPolynomial S ℂ, G ≠ 0 ∧ MvPolynomial.rename (fun a : S => e a) G ∈ p := by
  by_contra hcon
  have hRenameNotMem : ∀ G : MvPolynomial S ℂ, G ≠ 0 → MvPolynomial.rename (fun a : S => e a) G ∉ p :=
    fun G hG hmem => hcon ⟨G, hG, hmem⟩
  have key : ∀ G : MvPolynomial S ℂ,
      MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G =
        Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
    intro G
    calc MvPolynomial.aeval (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) G
        = MvPolynomial.aeval ((fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i)) ∘
            fun a : S => e a) G := rfl
      _ = MvPolynomial.aeval (fun i => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X i))
            (MvPolynomial.rename (fun a : S => e a) G) := (MvPolynomial.aeval_rename _ _ _).symm
      _ = Ideal.Quotient.mkₐ ℂ p (MvPolynomial.rename (fun a : S => e a) G) := by
          rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, MvPolynomial.aeval_X_left_apply]
  have hind : AlgebraicIndependent ℂ
      (fun a : S => Ideal.Quotient.mkₐ ℂ p (MvPolynomial.X (e a))) := by
    rw [algebraicIndependent_iff]
    intro G hG
    by_contra hNonzero
    apply hRenameNotMem G hNonzero
    rw [key, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hG
    exact hG
  have h1 := hind.cardinalMk_le_trdeg
  have hTrdegLe : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤ n := by
    have h3 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ p) ≤
        Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) :=
      trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ p) Ideal.Quotient.mk_surjective
    have h4 : Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ) = n := by
      rw [MvPolynomial.trdeg_of_isDomain]
      simp
    rwa [h4] at h3
  rw [Cardinal.mk_coe_finset] at h1
  have h5 := Cardinal.toNat_le_toNat h1 (lt_of_le_of_lt hTrdegLe Cardinal.natCast_lt_aleph0)
  rw [Cardinal.toNat_natCast] at h5
  unfold ModularFiniteness.quotientTranscendenceDegree at hS
  omega

theorem mem_zeroLocus_mono {n : ℕ} {p q : Ideal (MvPolynomial (Fin n) ℂ)} (h : p ≤ q) {y : Fin n → ℂ}
    (hy : y ∈ complexZeroLocus q) : y ∈ complexZeroLocus p := fun F hF => hy F (h hF)

theorem defect_drop_contradiction {n : ℕ} (hCountableFieldInput : GenericPointExists) (hResidueSeparation : EffectiveResidueSeparation) (hAux59 : relationAxioms) (hSystemInput : ModularFiniteness.S.AlgebraicUnionPreservesDegree) (hSeparationInput : UltrafilterFiniteRangeConst)
    (hC : ∀ n : ℕ, UnlikelyIntersectionBound n) (p : Ideal (MvPolynomial (Fin n) ℂ))
    (T' : Finset (Fin n)) (hT' : IsMinimalRankWitness p T') (q : ℕ → Ideal (MvPolynomial (Fin n) ℂ))
    (hq : ∀ m, (q m).IsPrime) (hpq : ∀ m, p ≤ q m)
    (hDerivDom : ∀ m, ModularFiniteness.sectionMassDefect (q m) < ModularFiniteness.sectionMassDefect p)
    (hno : ∀ m : ℕ, ∀ i ∈ T', ∀ k ∈ T', ∀ N ≤ m, ¬ ∀ y ∈ complexZeroLocus (q m), ModularUnlikelyIntersections.IsTranslationBound N y i k) : False := by
  have hG : ∀ S : Finset (Fin T'.card), ∃ G : MvPolynomial S ℂ, S.card = ModularFiniteness.quotientTranscendenceDegree p + 1 →
      G ≠ 0 ∧ MvPolynomial.rename (fun a : S => (T'.equivFin.symm a : Fin n)) G ∈ p := by
    intro S
    by_cases hS : S.card = ModularFiniteness.quotientTranscendenceDegree p + 1
    · obtain ⟨G, h1, h2⟩ := exists_relation_of_trdeg p (fun a => (T'.equivFin.symm a : Fin n)) S hS
      exact ⟨G, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose G hG using hG
  let coeffSet : Finset ℂ := Finset.univ.biUnion (fun S => (G S).coeffs)
  let K0 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (coeffSet : Set ℂ)
  have hCountable : Countable K0 := countable_adjoin_finset coeffSet
  have hKFG : K0.FG := adjoin_finset_fg coeffSet
  have hx := fun m => hCountableFieldInput n (q m) (hq m) K0 hCountable
  choose x hxV hGrowthLe4 hxg using hx
  have hxp : ∀ m, x m ∈ complexZeroLocus p := fun m => mem_zeroLocus_mono (hpq m) (hxV m)
  have hInfLt : ∀ m, sInf {r : ℕ | ModularFiniteness.HasModularRankAtMost (complexZeroLocus (q m)) r} < n + 1 := fun m =>
    Nat.lt_succ_of_le (Nat.sInf_le (hasModularRank_card _))
  have hww : ∀ m, ModularFiniteness.quotientTranscendenceDegree (q m) < n + 1 := fun m => Nat.lt_succ_of_le (quotientTrdeg_le (q m))
  obtain ⟨⟨hFirst, hSecond⟩, hrw⟩ := hSeparationInput (Fin (n + 1) × Fin (n + 1))
    (fun m => (⟨sInf {r : ℕ | ModularFiniteness.HasModularRankAtMost (complexZeroLocus (q m)) r}, hInfLt m⟩, ⟨ModularFiniteness.quotientTranscendenceDegree (q m), hww m⟩))
  have hEventuallyInf : ∀ᶠ m in hyp, sInf {r : ℕ | ModularFiniteness.HasModularRankAtMost (complexZeroLocus (q m)) r} = hFirst.val ∧
      ModularFiniteness.quotientTranscendenceDegree (q m) = hSecond.val := by
    filter_upwards [hrw] with m hm
    rw [Prod.mk.injEq] at hm
    exact ⟨congrArg Fin.val hm.1, congrArg Fin.val hm.2⟩
  let x' : ℕ → Fin T'.card → ℂ := fun m => restrictToFinset T' (x m)
  have hTransc4 : isGenericRankSequence K0 x' hFirst.val hSecond.val := by
    refine ⟨?_, ?_⟩
    · filter_upwards [hEventuallyInf] with m hm
      refine ⟨?_, ?_⟩
      · have hNonzero : {r : ℕ | ModularFiniteness.HasModularRankAtMost (complexZeroLocus (q m)) r}.Nonempty := ⟨n, hasModularRank_card _⟩
        have h1 := Nat.sInf_mem hNonzero
        rw [hm.1] at h1
        have h2 := ((hResidueSeparation n (q m) (hq m) (x m) (hxV m) (hxg m)).2 hFirst.val).mp h1
        exact rank_slotPoint hT'.1 (hxp m) h2
      · rw [← hm.2]
        exact (hGrowthLe4 m).trans (trdeg_range_le_slots hSystemInput hAux59 hT'.1 (hxp m) K0)
    · intro N a b hab
      have hEventually25 : ∀ᶠ m in hyp, N ≤ m :=
        Filter.Eventually.filter_mono Filter.hyperfilter_le_cofinite
          (by rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_ge_atTop N)
      filter_upwards [hEventually25] with m hm hCongr3
      refine hno m _ (T'.equivFin.symm a).2 _ (T'.equivFin.symm b).2 N hm fun y hy => ⟨?_, ?_⟩
      · exact (hResidueSeparation n (q m) (hq m) (x m) (hxV m) (hxg m)).1 N _ _ hCongr3 y hy
      · intro hab'
        have hEqOfRepr : a = b := T'.equivFin.symm.injective (Subtype.ext hab')
        rcases hab with h | h
        · exact absurd hEqOfRepr h
        · exact h
  have hC' := hC T'.card K0 hKFG x' hFirst.val hSecond.val hTransc4
  have hrk : germTrdeg K0 (Set.range (germPoint x')) ≤ ModularFiniteness.quotientTranscendenceDegree p := by
    refine germTrdeg_le_of_relations x' (ModularFiniteness.quotientTranscendenceDegree p) fun S hS => ?_
    obtain ⟨h1, h2⟩ := hG S hS
    have hsub : ((G S).coeffs : Set ℂ) ⊆ Set.range (algebraMap K0 ℂ) := fun c hc =>
      ⟨⟨c, IntermediateField.subset_adjoin ℚ _
        (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨S, Finset.mem_univ _, hc⟩))⟩, rfl⟩
    obtain ⟨F, hF⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.mpr hsub
    refine ⟨F, fun hF0 => ?_, fun k => ?_⟩
    · rw [hF0, map_zero] at hF
      exact h1 hF.symm
    · rw [← MvPolynomial.aeval_map_algebraMap (A := ℂ), hF]
      have h3 : (fun a : S => x' k a) = (x k ∘ fun a : S => (T'.equivFin.symm a : Fin n)) := rfl
      rw [h3, ← MvPolynomial.aeval_rename]
      exact hxV k _ (hpq k h2)
  obtain ⟨m, hm⟩ := hEventuallyInf.exists
  have h1 := hDerivDom m
  unfold ModularFiniteness.sectionMassDefect at h1
  rw [hm.1, hm.2, ← hT'.2] at h1
  have h2 : ((T'.card + hSecond.val : ℕ) : ℕ∞) ≤ ((hFirst.val + ModularFiniteness.quotientTranscendenceDegree p : ℕ) : ℕ∞) := by
    push_cast
    exact hC'.trans (add_le_add le_rfl hrk)
  have h3 : T'.card + hSecond.val ≤ hFirst.val + ModularFiniteness.quotientTranscendenceDegree p := by exact_mod_cast h2
  omega

theorem defect_drop_gives_relation (hCountableFieldInput : GenericPointExists) (hResidueSeparation : EffectiveResidueSeparation) (hAux59 : relationAxioms) (hSystemInput : ModularFiniteness.S.AlgebraicUnionPreservesDegree) (hSeparationInput : UltrafilterFiniteRangeConst) : ModularRelationFromDefectDrop := by
  intro hC n p hp T' hT'
  refine ⟨minimal_witness_no_translation hCountableFieldInput hResidueSeparation p hp T' hT', ?_⟩
  by_contra hcon
  have hq : ∀ X : ℕ, ∃ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime ∧ p ≤ q ∧
      ModularFiniteness.sectionMassDefect q < ModularFiniteness.sectionMassDefect p ∧
        ∀ i ∈ T', ∀ k ∈ T', ∀ N ≤ X, ¬ ∀ y ∈ complexZeroLocus q, ModularUnlikelyIntersections.IsTranslationBound N y i k := by
    intro X
    by_contra h'
    apply hcon
    refine ⟨X, fun q hq hpq hDerivDom => ?_⟩
    by_contra h''
    exact h' ⟨q, hq, hpq, hDerivDom, fun i hi k hk N hN hEvalZero34 => h'' ⟨i, hi, k, hk, N, hN, hEvalZero34⟩⟩
  choose q hqp hpq hDerivDom hno using hq
  exact defect_drop_contradiction hCountableFieldInput hResidueSeparation hAux59 hSystemInput hSeparationInput hC p T' hT' q hqp hpq hDerivDom hno

noncomputable def bivariatePoly2 {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (i k : Fin n) :
    MvPolynomial (Fin n) ℂ :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i))
    (MvPolynomial.X k) Φ

theorem eval_bivariatePoly {n : ℕ} (Φ : Polynomial (Polynomial ℂ)) (i k : Fin n) (y : Fin n → ℂ) :
    MvPolynomial.eval y (bivariatePoly2 Φ i k) = Polynomial.evalEval (y i) (y k) Φ := by
  unfold bivariatePoly2
  rw [Polynomial.hom_eval₂]
  have hc : (MvPolynomial.eval y).comp
      (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X i)) =
        Polynomial.evalRingHom (y i) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp
    · simp
  rw [hc]
  induction Φ using Polynomial.induction_on with
  | C a => simp [Polynomial.evalEval]
  | add f g hf hg => simp only [Polynomial.eval₂_add, hf, hg, Polynomial.evalEval_add]
  | monomial k a _ => simp [Polynomial.evalEval]

theorem mem_of_vanishes_on_zeroLocus {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime)
    (F : MvPolynomial (Fin n) ℂ) (hF : ∀ y ∈ complexZeroLocus q, MvPolynomial.eval y F = 0) : F ∈ q := by
  have h := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) q
  rw [hq.radical] at h
  rw [← h, MvPolynomial.mem_vanishingIdeal_iff]
  intro y hy
  simpa [MvPolynomial.coe_aeval_eq_eval] using hF y hy

theorem zeroLocus_nonempty {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) :
    (complexZeroLocus q).Nonempty := by
  by_contra hNonzero
  rw [Set.not_nonempty_iff_eq_empty] at hNonzero
  have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ q :=
    mem_of_vanishes_on_zeroLocus hq 1 (fun y hy => by rw [hNonzero] at hy; exact absurd hy (Set.notMem_empty y))
  exact hq.ne_top ((Ideal.eq_top_iff_one q).mpr h1)

theorem exists_minimal_witness {n : ℕ} (p : Ideal (MvPolynomial (Fin n) ℂ)) : ∃ T', IsMinimalRankWitness p T' := by
  have hNonzero : {r : ℕ | ModularFiniteness.HasModularRankAtMost (complexZeroLocus p) r}.Nonempty := ⟨n, hasModularRank_card _⟩
  obtain ⟨T, hT, hMinRank⟩ := Nat.sInf_mem hNonzero
  exact ⟨T, hMinRank, le_antisymm hT (Nat.sInf_le ⟨T, le_rfl, hMinRank⟩)⟩

theorem exists_finite_minimal_primes {n : ℕ} (hReduce14 : DefectDropForcesBoundedRelation) (e : ℤ) (p : Ideal (MvPolynomial (Fin n) ℂ)) :
    p.IsPrime →
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ ModularFiniteness.sectionMassDefect q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → ModularFiniteness.sectionMassDefect q < e →
            ∃ q' ∈ Qs, q' ≤ q := by
  induction p using WellFoundedGT.induction with
  | _ p ih =>
  intro hp
  by_cases hd : ModularFiniteness.sectionMassDefect p < e
  · refine ⟨{p}, ?_, fun q _ hpq _ => ⟨p, Finset.mem_singleton_self p, hpq⟩⟩
    intro q hq
    rw [Finset.mem_singleton] at hq
    subst hq
    exact ⟨hp, le_rfl, hd⟩
  rw [not_lt] at hd
  obtain ⟨T', hT'⟩ := exists_minimal_witness p
  obtain ⟨hno, X, hX⟩ := hReduce14 n p hp T' hT'
  let S : Finset (Fin n × Fin n × ℕ) :=
    (T' ×ˢ T' ×ˢ Finset.Icc 1 X).filter (fun a => a.1 = a.2.1 → 2 ≤ a.2.2)
  have key : ∀ a ∈ S, ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
      (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ ModularFiniteness.sectionMassDefect q < e) ∧
        ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → ModularFiniteness.sectionMassDefect q < e →
          (∀ y ∈ complexZeroLocus q, ModularUnlikelyIntersections.IsTranslationBound a.2.2 y a.1 a.2.1) → ∃ q' ∈ Qs, q' ≤ q := by
    rintro ⟨i, k, N⟩ ha
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ha
    obtain ⟨⟨hi, hk, hN1, -⟩, hRest⟩ := ha
    obtain ⟨Φ, -, hΦ⟩ := ModularUnlikelyIntersections.J.modular_polynomial_exists_spec N hN1
    let I : Ideal (MvPolynomial (Fin n) ℂ) := p ⊔ Ideal.span {bivariatePoly2 Φ i k}
    have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
    have hnot : bivariatePoly2 Φ i k ∉ p := by
      intro hmem
      refine hno i hi k hk N fun y hy => ⟨?_, hRest⟩
      have h0 := hy _ hmem
      rw [← hΦ, ← eval_bivariatePoly]
      simpa [MvPolynomial.coe_aeval_eq_eval] using h0
    have hDecomp : ∀ P ∈ hfin.toFinset, ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ ModularFiniteness.sectionMassDefect q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → P ≤ q → ModularFiniteness.sectionMassDefect q < e →
            ∃ q' ∈ Qs, q' ≤ q := by
      intro P hP
      rw [Set.Finite.mem_toFinset] at hP
      have hPprime : P.IsPrime := hP.1.1
      have hIP : I ≤ P := hP.1.2
      have hpP : p ≤ P := le_trans le_sup_left hIP
      have hPhiMem : bivariatePoly2 Φ i k ∈ P :=
        hIP (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
      have hlt : p < P := lt_of_le_of_ne hpP (fun h => hnot (h ▸ hPhiMem))
      obtain ⟨Qs, h1, h2⟩ := ih P hlt hPprime
      exact ⟨Qs, fun q hq => ⟨(h1 q hq).1, hlt.le.trans (h1 q hq).2.1, (h1 q hq).2.2⟩, h2⟩
    choose f hf1 hf2 using hDecomp
    refine ⟨hfin.toFinset.attach.biUnion (fun P => f P.1 P.2), ?_, ?_⟩
    · intro q hq
      rw [Finset.mem_biUnion] at hq
      obtain ⟨P, -, hLe⟩ := hq
      exact hf1 P.1 P.2 q hLe
    · intro q hq hpq hDerivDom hrel
      have hPhiMemQ : bivariatePoly2 Φ i k ∈ q := by
        refine mem_of_vanishes_on_zeroLocus hq _ fun y hy => ?_
        rw [eval_bivariatePoly, hΦ]
        exact (hrel y hy).1
      have hIq : I ≤ q := sup_le hpq (by
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact hPhiMemQ)
      obtain ⟨P, hPMinimal, hPLe⟩ := Ideal.exists_minimalPrimes_le hIq
      have hPFinset : P ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr hPMinimal
      obtain ⟨q', hqMem, hqProp3⟩ := hf2 P hPFinset q hq hPLe hDerivDom
      exact ⟨q', Finset.mem_biUnion.mpr ⟨⟨P, hPFinset⟩, Finset.mem_attach _ _, hqMem⟩, hqProp3⟩
  choose g hg1 hg2 using key
  refine ⟨S.attach.biUnion (fun a => g a.1 a.2), ?_, ?_⟩
  · intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨a, -, hqa⟩ := hq
    exact hg1 a.1 a.2 q hqa
  · intro q hq hpq hDerivDom
    obtain ⟨i, hi, k, hk, N, hNX, hrel⟩ := hX q hq hpq (lt_of_lt_of_le hDerivDom hd)
    obtain ⟨hy2, hy0⟩ := zeroLocus_nonempty hq
    have hN1 : 1 ≤ N := (hrel hy2 hy0).one_le_one_add_norm3
    have hmem : ((i, k, N) : Fin n × Fin n × ℕ) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hi, hk, hN1, hNX⟩, (hrel hy2 hy0).2⟩
    obtain ⟨q', hQPrimeMem6, hqProp3⟩ := hg2 _ hmem q hq hpq hDerivDom hrel
    exact ⟨q', Finset.mem_biUnion.mpr ⟨⟨_, hmem⟩, Finset.mem_attach _ _, hQPrimeMem6⟩, hqProp3⟩

theorem defect_drop_finite_basis : ModularFiniteness.Z.implication2 := fun hReduce14 _ p hp e => exists_finite_minimal_primes hReduce14 e p hp

noncomputable def hMax2 {n : ℕ} (x : Fin n → ℂ) : Ideal (MvPolynomial (Fin n) ℂ) :=
  RingHom.ker (MvPolynomial.eval x)

theorem pointIdeal_isPrime {n : ℕ} (x : Fin n → ℂ) : (hMax2 x).IsPrime := RingHom.ker_isPrime _

theorem eq_of_mem_pointIdeal_locus {n : ℕ} {x y : Fin n → ℂ} (hy : y ∈ complexZeroLocus (hMax2 x)) : y = x := by
  funext i
  have h := hy (MvPolynomial.X i - MvPolynomial.C (x i)) (by simp [hMax2, RingHom.mem_ker])
  simpa [sub_eq_zero] using h

theorem le_maximalIdeal_of_mem {n : ℕ} {p : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → ℂ} (hx : x ∈ complexZeroLocus p) :
    p ≤ hMax2 x := by
  intro F hF
  have h := hx F hF
  simpa [hMax2, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval] using h

theorem mem_locus_of_le_pointIdeal {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → ℂ}
    (h : q ≤ hMax2 x) : x ∈ complexZeroLocus q := by
  intro F hF
  have h' := h hF
  simpa [hMax2, RingHom.mem_ker, MvPolynomial.coe_aeval_eq_eval] using h'

theorem defect_nonpos_of_cm {n : ℕ} {x : Fin n → ℂ} (map6 : ∀ i, IsCM2 (x i)) :
    ModularFiniteness.sectionMassDefect (hMax2 x) ≤ 0 := by
  have h0 : ModularFiniteness.HasModularRankAtMost (complexZeroLocus (hMax2 x)) 0 :=
    ⟨∅, by simp, fun i => Or.inl ⟨x i, map6 i, fun y hy => by rw [eq_of_mem_pointIdeal_locus hy]⟩⟩
  have hs : sInf {r : ℕ | ModularFiniteness.HasModularRankAtMost (complexZeroLocus (hMax2 x)) r} = 0 := Nat.sInf_eq_zero.2 (Or.inl h0)
  unfold ModularFiniteness.sectionMassDefect
  rw [hs]
  simp

theorem finite_cover_special_points : ModularFiniteness.Z.FiniteCoverGivesSpecialPoints := by
  intro hDataZ A B hA hU n p hp
  obtain ⟨Qs, hQs, hcov⟩ := hDataZ A B hA hU n p hp 1
  refine ⟨Qs, fun q hq => ⟨(hQs q hq).1, (hQs q hq).2.1, ?_⟩, ?_⟩
  · have := (hQs q hq).2.2
    omega
  · intro x hx map6
    obtain ⟨q', hq', hle⟩ := hcov (hMax2 x) (pointIdeal_isPrime x) (le_maximalIdeal_of_mem hx)
      (lt_of_le_of_lt (defect_nonpos_of_cm map6) one_pos)
    exact ⟨q', hq', mem_locus_of_le_pointIdeal hle⟩

theorem assembly_finite_cover : ModularFiniteness.Z.AssemblyFiniteCover := by
  intro hBase59 hDichotomy5 hPointEq7 hK1 hK2 hProdNorm3 hClifford hReduce14 hFinal35 A B hA hU
  exact hFinal35 (hReduce14 (dimension_bound_all hA hU (hPointEq7 hBase59) hDichotomy5 hK1 hK2 hProdNorm3 hClifford))

theorem assembly_finite_minimal : ModularFiniteness.Z.AssemblyFiniteMinimal := by
  intro hBase59 hDichotomy5 hPointEq7 hK1 hK2 hProdNorm3 hClifford hReduce14 hFinal35 hHyp2 A B hA hU
  exact hHyp2 (hFinal35 (hReduce14 (dimension_bound_all hA hU (hPointEq7 hBase59) hDichotomy5 hK1 hK2 hProdNorm3 hClifford)))

theorem assembly_special_points : ModularFiniteness.Z.AssemblySpecialPoints := by
  intro hBase59 hDichotomy5 hPointEq7 hK1 hK2 hProdNorm3 hClifford hReduce14 hFinal35 hHyp
  exact hHyp (assembly_finite_cover hBase59 hDichotomy5 hPointEq7 hK1 hK2 hProdNorm3 hClifford hReduce14 hFinal35)

end ModularFiniteness.Z.ExplicitBoundsAndTwoVarietyInputs
