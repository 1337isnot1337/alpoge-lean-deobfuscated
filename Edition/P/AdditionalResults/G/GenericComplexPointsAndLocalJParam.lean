/- Reading edition
Use field embeddings to construct generic complex points of prime ideals. Lift a point
from germs on a transcendence basis to germs on all coordinates, preserving the polynomial
relations, then realize the coordinates locally as shifted values of the modular function j.
-/

import Mathlib
import P.AdditionalResults.U.UltrapowerModularRankReduction
import P.AdditionalResults.C.ComplexFieldAutomorphismTools
import P.AdditionalResults.M.ModularRelationOverAlgebraicNumbers
import P.AdditionalResults.H.HeckeFixedPointsAlgebraicInstance
import P.AdditionalResults.D.DegreeLevelBoundAssembly
import P.AdditionalResults.I.IsogenyMatrixArithmeticProofs
import P.AdditionalResults.A.AnalyticGermRingStructure
import P.AdditionalResults.G.GermRootLiftingFromSimpleRoots
import P.AdditionalResults.A.AnalyticReparametrizationOfGerms
import P.AdditionalResults.L.LocalSectorCoverNearInteriorPoint
import P.AdditionalResults.Q.QExpansionBranchAnalysis
import P.AdditionalResults.J.JInvariantAnalyticProperties
import P.AdditionalResults.C.CauchyTaylorFoundations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.Z.GenericPoints

open ModularUnlikelyIntersections (IsModularRelated IsCM2 complexZeroLocus AlgNumbers)

noncomputable section

def bivariatePolynomial {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial AlgNumbers)) : MvPolynomial (Fin n) AlgNumbers :=
  MvPolynomial.rename (Sum.elim Fin.elim0 ![i, k]) (ModularUnlikelyIntersections.C.Reduction17.bivariateToMvPolynomial (r := 0) Ψ)

theorem aeval_relation_eq_evalEval {n : ℕ} (i k : Fin n) (Ψ : Polynomial (Polynomial AlgNumbers)) (v : Fin n → ℂ) :
    MvPolynomial.aeval v (bivariatePolynomial i k Ψ) =
      Polynomial.evalEval (v i) (v k) (ModularUnlikelyIntersections.C.mapBivariate AlgNumbers Ψ) := by
  unfold bivariatePolynomial
  rw [MvPolynomial.aeval_rename, ModularUnlikelyIntersections.C.Reduction17.aeval_bivariate_eq_eval_eval]
  rfl

theorem modular_relation_of_generic_point {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) (x : Fin n → ℂ)
    (hgen : ∀ F : MvPolynomial (Fin n) AlgNumbers, MvPolynomial.aeval x F = 0 →
      MvPolynomial.map (algebraMap AlgNumbers ℂ) F ∈ q)
    (N : ℕ) (i k : Fin n) (hN : IsModularRelated N (x i) (x k)) (y : Fin n → ℂ) (hy : y ∈ complexZeroLocus q) :
    IsModularRelated N (y i) (y k) := by
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; exact absurd hN (ModularUnlikelyIntersections.not_isModularRelated_zero _ _)
    · exact h
  obtain ⟨m, Ψ, hΨ⟩ := ModularUnlikelyIntersections.C.field_embedding_transfer4 N hN1
  rw [hΨ] at hN ⊢
  intro j
  have h1 := hgen (bivariatePolynomial i k (Ψ j)) (by rw [aeval_relation_eq_evalEval]; exact hN j)
  have h2 := hy _ h1
  rw [MvPolynomial.aeval_map_algebraMap, aeval_relation_eq_evalEval] at h2
  exact h2

theorem residue_separation_holds : ModularFiniteness.Z.EffectiveResidueSeparation := by
  intro n q _ x hx hgen
  have hRelPreserved : ∀ (N : ℕ) (i k : Fin n), IsModularRelated N (x i) (x k) → ∀ y ∈ complexZeroLocus q, IsModularRelated N (y i) (y k) :=
    fun N i k hN y hy => modular_relation_of_generic_point q x hgen N i k hN y hy
  refine ⟨hRelPreserved, fun r => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, hConst11⟩ | ⟨a, ha, N, hN⟩
    · exact Or.inl ⟨c, hc, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hConst11 x hx⟩
    · exact Or.inr ⟨a, ha, N, fun y hy => by rw [Set.mem_singleton_iff.1 hy]; exact hN x hx⟩
  · obtain ⟨T, hT, hi⟩ := h
    refine ⟨T, hT, fun i => ?_⟩
    rcases hi i with ⟨c, hc, hConst11⟩ | ⟨a, ha, N, hN⟩
    · left
      refine ⟨c, hc, fun y hy => ?_⟩
      have hxc : x i = c := hConst11 x (Set.mem_singleton x)
      obtain ⟨N, hN2, hcMem⟩ := (ModularUnlikelyIntersections.J.cm_iff_self_isogeny_spec c).1 hc
      have hcAlg : c ∈ algebraicClosure ℚ ℂ := ModularUnlikelyIntersections.C.modular_result N hN2 c hcMem
      have h1 := hgen (MvPolynomial.X i - MvPolynomial.C (⟨c, hcAlg⟩ : AlgNumbers)) (by
        rw [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hxc]
        exact sub_eq_zero.2 rfl)
      have h2 := hy _ h1
      rw [MvPolynomial.aeval_map_algebraMap, map_sub, MvPolynomial.aeval_X,
        MvPolynomial.aeval_C] at h2
      exact sub_eq_zero.1 h2
    · right
      exact ⟨a, ha, N, fun y hy => hRelPreserved N a i (hN x (Set.mem_singleton x)) y hy⟩

end

end ModularFiniteness.Z.GenericPoints

namespace ModularFiniteness.Z.GenericPoints

open ModularUnlikelyIntersections (IsModularRelated IsCM2 complexZeroLocus AlgNumbers)

noncomputable section

theorem aeval_map_inclusion {σ : Type} {K0 k1_2 : IntermediateField ℚ ℂ} (h : K0 ≤ k1_2) (y : σ → ℂ)
    (P : MvPolynomial σ K0) :
    MvPolynomial.aeval y (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* k1_2) P) =
      MvPolynomial.aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

theorem map_map_inclusion {σ : Type} {K0 k1_2 : IntermediateField ℚ ℂ} (h : K0 ≤ k1_2)
    (P : MvPolynomial σ K0) :
    MvPolynomial.map (algebraMap k1_2 ℂ)
        (MvPolynomial.map (IntermediateField.inclusion h : K0 →+* k1_2) P) =
      MvPolynomial.map (algebraMap K0 ℂ) P := by
  rw [MvPolynomial.map_map]
  rfl

theorem algebraicIndependent_of_le {ι : Type} {K0 k1_2 : IntermediateField ℚ ℂ} (h : K0 ≤ k1_2) {y : ι → ℂ}
    (hy : AlgebraicIndependent k1_2 y) : AlgebraicIndependent K0 y := by
  rw [algebraicIndependent_iff] at hy ⊢
  intro P hP
  have h1 := hy _ (by rw [aeval_map_inclusion h]; exact hP)
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [h1, map_zero])

theorem aeval_mk_X {R : Type} [CommRing R] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) R))
    (F : MvPolynomial (Fin n) R) :
    MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) F =
      Ideal.Quotient.mk p F := by
  have h : (MvPolynomial.aeval (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) :
      MvPolynomial (Fin n) R →ₐ[R] _) = Ideal.Quotient.mkₐ R p := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [MvPolynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk]
  rw [h, Ideal.Quotient.mkₐ_eq_mk]

theorem exists_trdeg_independent_coords {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) [q.IsPrime] :
    ∃ (FrobeniusProjectiveFiltration : Type) (_ : Finite FrobeniusProjectiveFiltration) (g : FrobeniusProjectiveFiltration → Fin n), Nat.card FrobeniusProjectiveFiltration = ModularFiniteness.quotientTranscendenceDegree q ∧
      AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s))) := by
  classical
  let xC : Fin n → MvPolynomial (Fin n) ℂ ⧸ q := fun i => Ideal.Quotient.mk q (MvPolynomial.X i)
  haveI : FaithfulSMul ℂ (MvPolynomial (Fin n) ℂ ⧸ q) :=
    (faithfulSMul_iff_algebraMap_injective ℂ _).2 (RingHom.injective _)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range xC)) (MvPolynomial (Fin n) ℂ ⧸ q) := by
    constructor
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hmem : Ideal.Quotient.mk q F ∈ Algebra.adjoin ℂ (Set.range xC) := by
      rw [← aeval_mk_X, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨F, rfl⟩
    exact isAlgebraic_algebraMap (⟨_, hmem⟩ : Algebra.adjoin ℂ (Set.range xC))
  obtain ⟨FrobeniusProjectiveFiltration, hSC, hB⟩ := exists_isTranscendenceBasis_subset (R := ℂ) (Set.range xC)
  haveI : Finite FrobeniusProjectiveFiltration := ((Set.finite_range xC).subset hSC).to_subtype
  have hdim : ModularFiniteness.quotientTranscendenceDegree q = Nat.card FrobeniusProjectiveFiltration := by
    unfold ModularFiniteness.quotientTranscendenceDegree
    rw [← hB.cardinalMk_eq_trdeg]
    rfl
  let g : FrobeniusProjectiveFiltration → Fin n := fun s => (hSC s.2).choose
  have hg : ∀ s, xC (g s) = s := fun s => (hSC s.2).choose_spec
  have h5 : (fun s => xC (g s)) = ((↑) : FrobeniusProjectiveFiltration → MvPolynomial (Fin n) ℂ ⧸ q) := funext hg
  refine ⟨FrobeniusProjectiveFiltration, inferInstance, g, hdim.symm, ?_⟩
  show AlgebraicIndependent ℂ (fun s => xC (g s))
  rw [h5]
  exact hB.1

theorem algebraicIndependent_comap {n : ℕ} (k1_2 : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ))
    {FrobeniusProjectiveFiltration : Type} (g : FrobeniusProjectiveFiltration → Fin n)
    (hC : AlgebraicIndependent ℂ (fun s => Ideal.Quotient.mk q (MvPolynomial.X (g s)))) :
    AlgebraicIndependent k1_2 (fun s => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap k1_2 ℂ))) (MvPolynomial.X (g s))) := by
  rw [algebraicIndependent_iff] at hC ⊢
  intro P hP
  have h1 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk
      (q.comap (MvPolynomial.map (algebraMap k1_2 ℂ))) (MvPolynomial.X i))
      (MvPolynomial.rename g P) = 0 := by
    rw [MvPolynomial.aeval_rename]
    exact hP
  rw [aeval_mk_X, Ideal.Quotient.eq_zero_iff_mem] at h1
  have h4 : MvPolynomial.aeval (fun i => Ideal.Quotient.mk q (MvPolynomial.X i))
      (MvPolynomial.rename g (MvPolynomial.map (algebraMap k1_2 ℂ) P)) = 0 := by
    rw [← MvPolynomial.map_rename, aeval_mk_X]
    exact Ideal.Quotient.eq_zero_iff_mem.2 h1
  rw [MvPolynomial.aeval_rename] at h4
  have h6 := hC _ h4
  exact MvPolynomial.map_injective _ (RingHom.injective _) (by rw [h6, map_zero])

theorem fractionRing_algebraic_over_adjoin {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (hWitness : ∀ a : A, a ∈ Algebra.adjoin K (Set.range v)) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))))
      (FractionRing A) := by
  have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈
      IntermediateField.adjoin K (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    intro c
    apply IntermediateField.algebra_adjoin_le_adjoin
    have h1 : (IsScalarTower.toAlgHom K A (FractionRing A)) c ∈
        (Algebra.adjoin K (Set.range v)).map (IsScalarTower.toAlgHom K A (FractionRing A)) :=
      Subalgebra.mem_map.2 ⟨c, hWitness c, rfl⟩
    rw [AlgHom.map_adjoin, ← Set.range_comp] at h1
    exact h1
  have htop : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    exact div_mem (hmem a) (hmem b)
  apply IntermediateField.isAlgebraic_adjoin_iff_top.1
  constructor
  intro z
  have hz : z ∈ IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))) := by
    rw [htop]; exact IntermediateField.mem_top
  exact isAlgebraic_algebraMap (⟨z, hz⟩ : IntermediateField.adjoin K
      (Set.range (fun i => algebraMap A (FractionRing A) (v i))))

theorem exists_embedding_preserving_indep (h3a : ExistsAlgIndepOverCountable) (hBase43 : EmbedOverTranscendenceBasis) (k1_2 : IntermediateField ℚ ℂ) (hkBound5 : Countable k1_2)
    {L : Type} [Field L] [Algebra k1_2 L] {n : ℕ} (hxPowPos : Fin n → L)
    [Algebra.IsAlgebraic (Algebra.adjoin k1_2 (Set.range hxPowPos)) L] {FrobeniusProjectiveFiltration : Type} (g : FrobeniusProjectiveFiltration → Fin n)
    (hu : AlgebraicIndependent k1_2 (fun s => hxPowPos (g s))) :
    ∃ ι : L →ₐ[k1_2] ℂ, AlgebraicIndependent k1_2 (fun s => ι (hxPowPos (g s))) := by
  classical
  obtain ⟨u, hsSub, hut, hBasis⟩ := exists_isTranscendenceBasis_between (R := k1_2)
    (Set.range (fun s => hxPowPos (g s))) (Set.range hxPowPos) (by rintro _ ⟨s, rfl⟩; exact ⟨g s, rfl⟩)
    hu.to_subtype_range
  haveI : Finite u := ((Set.finite_range hxPowPos).subset hut).to_subtype
  let e : u ≃ Fin (Nat.card u) := Finite.equivFin u
  let b : Fin (Nat.card u) → L := fun j => (e.symm j : L)
  have hb : AlgebraicIndependent k1_2 b := hBasis.1.comp e.symm e.symm.injective
  have hRangeEq : Set.range b = Set.range ((↑) : u → L) := e.symm.surjective.range_comp _
  have hAlgebraicAdjoin : Algebra.IsAlgebraic (IntermediateField.adjoin k1_2 (Set.range b)) L := by
    rw [hRangeEq]
    exact hBasis.isAlgebraic_field
  obtain ⟨t, ht⟩ := h3a k1_2 hkBound5 (Nat.card u)
  obtain ⟨ι, hι⟩ := hBase43 k1_2 L (Nat.card u) b hb hAlgebraicAdjoin t ht
  have hmem : ∀ s, hxPowPos (g s) ∈ u := fun s => hsSub ⟨s, rfl⟩
  let φ : FrobeniusProjectiveFiltration → Fin (Nat.card u) := fun s => e ⟨hxPowPos (g s), hmem s⟩
  have hφ : Function.Injective φ := by
    intro s s' h
    have h1 := e.injective h
    have h2 : hxPowPos (g s) = hxPowPos (g s') := congrArg Subtype.val h1
    exact hu.injective h2
  have hxφ : ∀ s, ι (hxPowPos (g s)) = t (φ s) := by
    intro s
    rw [← hι (φ s)]
    have hb' : b (φ s) = hxPowPos (g s) := by
      show ((e.symm (e ⟨hxPowPos (g s), hmem s⟩) : u) : L) = hxPowPos (g s)
      rw [Equiv.symm_apply_apply]
    rw [hb']
  have h3 : (fun s => ι (hxPowPos (g s))) = t ∘ φ := funext hxφ
  refine ⟨ι, ?_⟩
  rw [h3]
  exact ht.comp φ hφ

theorem algebraicIndependent_fractionRing {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] {ι : Type}
    (v : ι → A) (h : AlgebraicIndependent K v) :
    AlgebraicIndependent K (fun i => algebraMap A (FractionRing A) (v i)) :=
  h.map' (f := IsScalarTower.toAlgHom K A (FractionRing A)) (IsFractionRing.injective A _)

theorem aeval_fractionRing_comp {K A B : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A] [CommRing B]
    [Algebra K B] {σ : Type} (v : σ → A) (ι : FractionRing A →ₐ[K] B) (F : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => ι (algebraMap A (FractionRing A) (v i))) F =
      ι (algebraMap A (FractionRing A) (MvPolynomial.aeval v F)) :=
  (DFunLike.congr_fun (MvPolynomial.comp_aeval v (ι.comp (IsScalarTower.toAlgHom K A
    (FractionRing A)))) F).symm

theorem exists_generic_complex_point2 (h3a : ExistsAlgIndepOverCountable) (hBase43 : EmbedOverTranscendenceBasis) {n : ℕ} (k1_2 : IntermediateField ℚ ℂ)
    (hkBound5 : Countable k1_2) (p : Ideal (MvPolynomial (Fin n) k1_2)) [p.IsPrime]
    {FrobeniusProjectiveFiltration : Type} (g : FrobeniusProjectiveFiltration → Fin n)
    (hind : AlgebraicIndependent k1_2 (fun s => Ideal.Quotient.mk p (MvPolynomial.X (g s)))) :
    ∃ x : Fin n → ℂ, (∀ F : MvPolynomial (Fin n) k1_2, MvPolynomial.aeval x F = 0 → F ∈ p) ∧
      (∀ F ∈ p, MvPolynomial.aeval x F = 0) ∧ AlgebraicIndependent k1_2 (fun s => x (g s)) := by
  classical
  haveI := fractionRing_algebraic_over_adjoin (K := k1_2) (fun i => Ideal.Quotient.mk p (MvPolynomial.X i)) (by
    intro a
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [← aeval_mk_X, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨F, rfl⟩)
  have hu := algebraicIndependent_fractionRing (K := k1_2) _ hind
  obtain ⟨ι, hι⟩ := exists_embedding_preserving_indep h3a hBase43 k1_2 hkBound5
    (fun i => algebraMap (MvPolynomial (Fin n) k1_2 ⧸ p) (FractionRing (MvPolynomial (Fin n) k1_2 ⧸ p))
      (Ideal.Quotient.mk p (MvPolynomial.X i))) g hu
  have hax : ∀ F : MvPolynomial (Fin n) k1_2,
      MvPolynomial.aeval (fun i => ι (algebraMap (MvPolynomial (Fin n) k1_2 ⧸ p)
        (FractionRing (MvPolynomial (Fin n) k1_2 ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i)))) F =
        ι (algebraMap (MvPolynomial (Fin n) k1_2 ⧸ p) (FractionRing (MvPolynomial (Fin n) k1_2 ⧸ p))
          (Ideal.Quotient.mk p F)) := by
    intro F
    rw [aeval_fractionRing_comp, aeval_mk_X]
  refine ⟨fun i => ι (algebraMap (MvPolynomial (Fin n) k1_2 ⧸ p)
      (FractionRing (MvPolynomial (Fin n) k1_2 ⧸ p)) (Ideal.Quotient.mk p (MvPolynomial.X i))),
    fun F hF => ?_, fun F hF => ?_, hι⟩
  · rw [hax] at hF
    have h1 := ι.toRingHom.injective (hF.trans (map_zero ι).symm)
    have h2 : Ideal.Quotient.mk p F = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin n) k1_2 ⧸ p) _ (h1.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.1 h2
  · rw [hax, Ideal.Quotient.eq_zero_iff_mem.2 hF, map_zero, map_zero]

theorem exists_independent_specialization (h3a : ExistsAlgIndepOverCountable) (hBase43 : EmbedOverTranscendenceBasis) {n : ℕ} (k1_2 : IntermediateField ℚ ℂ)
    (hkBound5 : Countable k1_2) (q : Ideal (MvPolynomial (Fin n) ℂ)) (hq : q.IsPrime)
    (inverseTransformation : Finset (MvPolynomial (Fin n) ℂ))
    (hgs : Ideal.span (inverseTransformation : Set (MvPolynomial (Fin n) ℂ)) = q)
    (hk : ∀ g ∈ inverseTransformation, g ∈ Set.range (MvPolynomial.map (algebraMap k1_2 ℂ))) :
    ∃ x ∈ complexZeroLocus q, (∃ (FrobeniusProjectiveFiltration : Type) (_ : Finite FrobeniusProjectiveFiltration) (y : FrobeniusProjectiveFiltration → Fin n), Nat.card FrobeniusProjectiveFiltration = ModularFiniteness.quotientTranscendenceDegree q ∧
        AlgebraicIndependent k1_2 (fun s => x (y s))) ∧
      ∀ F : MvPolynomial (Fin n) k1_2, MvPolynomial.aeval x F = 0 →
        MvPolynomial.map (algebraMap k1_2 ℂ) F ∈ q := by
  have : q.IsPrime := hq
  have : (q.comap (MvPolynomial.map (algebraMap k1_2 ℂ))).IsPrime := Ideal.IsPrime.comap _
  obtain ⟨FrobeniusProjectiveFiltration, hfin, g, hcard, hC⟩ := exists_trdeg_independent_coords q
  obtain ⟨x, hrel, hxSpec, hind⟩ :=
    exists_generic_complex_point2 h3a hBase43 k1_2 hkBound5 (q.comap (MvPolynomial.map (algebraMap k1_2 ℂ))) g (algebraicIndependent_comap k1_2 q g hC)
  refine ⟨x, ?_, ⟨FrobeniusProjectiveFiltration, hfin, g, hcard, hind⟩, fun F hF => hrel F hF⟩
  intro F hF
  have hle : Ideal.span (inverseTransformation : Set (MvPolynomial (Fin n) ℂ)) ≤
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ) := by
    rw [Ideal.span_le]
    intro G hG
    obtain ⟨G', rfl⟩ := hk G hG
    have hG' : G' ∈ q.comap (MvPolynomial.map (algebraMap k1_2 ℂ)) := by
      rw [Ideal.mem_comap, ← hgs]
      exact Ideal.subset_span hG
    rw [SetLike.mem_coe, RingHom.mem_ker, MvPolynomial.aeval_map_algebraMap]
    exact hxSpec G' hG'
  rw [← hgs] at hF
  exact RingHom.mem_ker.1 (hle hF)

theorem generic_point_exists_of_hyps (h3a : ExistsAlgIndepOverCountable) (hBase43 : EmbedOverTranscendenceBasis) : GenericPointExists := by
  intro n q hq K0 hK0
  classical
  obtain ⟨inverseTransformation, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let coeffSet : Finset ℂ := inverseTransformation.biUnion (fun g => g.coeffs)
  let fieldGens : Set ℂ := (K0 : Set ℂ) ∪ (algebraicClosure ℚ ℂ : Set ℂ) ∪ (coeffSet : Set ℂ)
  let k1_2 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ fieldGens
  have hGensCountable : fieldGens.Countable := by
    refine ((Set.countable_coe_iff.1 hK0).union ?_).union coeffSet.countable_toSet
    exact (Algebraic.countable ℚ ℂ).mono
      (fun z hz => (ModularUnlikelyIntersections.C.Reduction17.isIntegral_of_mem_algebraicClosure z hz).isAlgebraic)
  have hkBound5 : Countable k1_2 := by
    have e : (k1_2 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ fieldGens) : Set ℂ) := by
      show ((k1_2.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ fieldGens)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ fieldGens) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union hGensCountable)
    have h3 : ((k1_2 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have hKZeroLe2 : K0 ≤ k1_2 := fun z hz => IntermediateField.subset_adjoin ℚ fieldGens (Or.inl (Or.inl hz))
  have hAlgClosLe : algebraicClosure ℚ ℂ ≤ k1_2 :=
    fun z hz => IntermediateField.subset_adjoin ℚ fieldGens (Or.inl (Or.inr hz))
  have hk : ∀ g ∈ inverseTransformation, g ∈ Set.range (MvPolynomial.map (algebraMap k1_2 ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    have hc1 : c ∈ k1_2 :=
      IntermediateField.subset_adjoin ℚ fieldGens (Or.inr (Finset.mem_biUnion.2 ⟨g, hg, hc⟩))
    exact ⟨⟨c, hc1⟩, rfl⟩
  obtain ⟨x, hx, ⟨FrobeniusProjectiveFiltration, _, y, hcard, hind⟩, hrel⟩ := exists_independent_specialization h3a hBase43 k1_2 hkBound5 q hq inverseTransformation hgs hk
  refine ⟨x, hx, ?_, ?_⟩
  · have hIndep : AlgebraicIndependent K0 (fun s => x (y s)) := algebraicIndependent_of_le hKZeroLe2 hind
    unfold ModularFiniteness.growthRate
    rw [← hcard]
    calc ((Nat.card FrobeniusProjectiveFiltration : ℕ) : ℕ∞) = ENat.card FrobeniusProjectiveFiltration := (ENat.card_eq_coe_natCard FrobeniusProjectiveFiltration).symm
      _ ≤ (Set.range (fun s => x (y s))).encard := hIndep.injective.encard_range.ge
      _ ≤ (AlgebraicIndependent.matroid K0 ℂ).eRk (Set.range x) := by
        refine Matroid.le_eRk_iff.2 ⟨Set.range (fun s => x (y s)), ?_, ?_, rfl⟩
        · rintro _ ⟨s, rfl⟩
          exact ⟨y s, rfl⟩
        · rw [AlgebraicIndependent.matroid_indep_iff]
          exact hIndep.to_subtype_range
  · intro F hF
    have h1 := hrel (MvPolynomial.map (IntermediateField.inclusion hAlgClosLe : _ →+* k1_2) F)
      (by rw [aeval_map_inclusion hAlgClosLe]; exact hF)
    rwa [map_map_inclusion] at h1

end

end ModularFiniteness.Z.GenericPoints

namespace ModularFiniteness.Z.GenericPoints

open ModularUnlikelyIntersections.P

noncomputable section

def constGerm2 : ℂ →+* analyticGerms where
  toFun := analyticGerms.const
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

theorem ev_constGerm (c : ℂ) : ev (constGerm2 c) = c := rfl

theorem ev_comp_constGerm : ev.comp constGerm2 = RingHom.id ℂ := RingHom.ext fun _ => rfl

theorem isUnit_of_ev_ne_zero {f : analyticGerms} (hf : ev f ≠ 0) : IsUnit f := by
  have hfNe : f ≠ 0 := fun h => hf (by rw [h, map_zero])
  obtain ⟨k, u, hu, rfl⟩ := ModularUnlikelyIntersections.P.germ_ring_structure.2.1 f hfNe
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, pow_zero, one_mul]; exact hu
  · exfalso
    apply hf
    rw [map_mul, map_pow, ev_germVar, zero_pow (Nat.pos_iff_ne_zero.1 hk), zero_mul]

theorem ev_eval_constGerm {hK6 σ : Type} [Field hK6] [Algebra hK6 ℂ] (Y : σ → analyticGerms) (F : MvPolynomial σ hK6) :
    ev (MvPolynomial.eval₂ (constGerm2.comp (algebraMap hK6 ℂ)) Y F) =
      MvPolynomial.aeval (fun i => ev (Y i)) F := by
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  rfl

theorem exists_field_embedding_lift (hK6 : Type) [Field hK6] [Algebra hK6 ℂ] {n : ℕ} (x0 : Fin n → ℂ)
    (I : Finset (Fin n)) (hind : AlgebraicIndependent hK6 (fun i : I => x0 i))
    (Y : I → analyticGerms) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ innerFn : IntermediateField.adjoin hK6 (x0 '' (I : Set (Fin n))) →+* analyticGerms,
      (∀ a, ev (innerFn a) = a) ∧
      (∀ i : I, innerFn ⟨x0 i, IntermediateField.subset_adjoin hK6 _ (Set.mem_image_of_mem x0 i.2)⟩ = Y i) ∧
      ∀ c : hK6, innerFn (algebraMap hK6 _ c) = constGerm2 (algebraMap hK6 ℂ c) := by
  classical
  have hK : IntermediateField.adjoin hK6 (Set.range (fun i : I => x0 i)) =
      IntermediateField.adjoin hK6 (x0 '' (I : Set (Fin n))) := by
    congr 1
    ext z
    simp
  let E : FractionRing (MvPolynomial I hK6) ≃ₐ[hK6] IntermediateField.adjoin hK6 (x0 '' (I : Set (Fin n))) :=
    hind.aevalEquivField.trans (IntermediateField.equivOfEq hK)
  have hE : ∀ F : MvPolynomial I hK6,
      ((E (algebraMap (MvPolynomial I hK6) (FractionRing (MvPolynomial I hK6)) F) : ℂ)) =
        MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ((hind.aevalEquivField (algebraMap _ _ F) : ℂ)) = _
    exact hind.aevalEquivField_algebraMap_apply_coe F
  let ψ : MvPolynomial I hK6 →+* analyticGerms := MvPolynomial.eval₂Hom (constGerm2.comp (algebraMap hK6 ℂ)) Y
  have hψ : ∀ F, ev (ψ F) = MvPolynomial.aeval (fun i : I => x0 i) F := by
    intro F
    show ev (MvPolynomial.eval₂ _ Y F) = _
    rw [ev_eval_constGerm]
    simp only [hY]
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial I hK6), IsUnit (ψ y) := by
    intro y
    apply isUnit_of_ev_ne_zero
    rw [hψ]
    intro h0
    exact nonZeroDivisors.coe_ne_zero y ((algebraicIndependent_iff.1 hind) _ h0)
  let lift : FractionRing (MvPolynomial I hK6) →+* analyticGerms :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial I hK6)) hunit
  have hlift : ∀ F, lift (algebraMap _ _ F) = ψ F := fun F => IsLocalization.lift_eq hunit F
  have hEventually25 : ev.comp lift = (algebraMap (IntermediateField.adjoin hK6 (x0 '' (I : Set (Fin n)))) ℂ).comp
      (E : FractionRing (MvPolynomial I hK6) →+* _) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial I hK6))
    ext F
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
    · simp only [RingHom.comp_apply]
      rw [hlift, hψ]
      exact (hE _).symm
  refine ⟨lift.comp (E.symm : _ →+* FractionRing (MvPolynomial I hK6)), fun a => ?_, fun i => ?_, fun c => ?_⟩
  · have h1 := RingHom.congr_fun hEventually25 (E.symm a)
    simp only [RingHom.comp_apply] at h1
    show ev (lift (E.symm a)) = (a : ℂ)
    rw [h1]
    show algebraMap _ ℂ (E (E.symm a)) = (a : ℂ)
    rw [AlgEquiv.apply_symm_apply]
    rfl
  · have h1 : E.symm ⟨x0 i, IntermediateField.subset_adjoin hK6 _ (Set.mem_image_of_mem x0 i.2)⟩ =
        algebraMap (MvPolynomial I hK6) (FractionRing (MvPolynomial I hK6)) (MvPolynomial.X i) := by
      apply E.injective
      rw [AlgEquiv.apply_symm_apply]
      apply Subtype.ext
      rw [hE, MvPolynomial.aeval_X]
    rw [RingHom.comp_apply]
    erw [h1]
    rw [hlift]
    exact MvPolynomial.eval₂_X _ _ _
  · rw [RingHom.comp_apply]
    erw [AlgEquiv.commutes]
    rw [IsScalarTower.algebraMap_apply hK6 (MvPolynomial I hK6) (FractionRing (MvPolynomial I hK6)), hlift]
    exact MvPolynomial.eval₂_C _ _ _

end

end ModularFiniteness.Z.GenericPoints

namespace ModularFiniteness.Z.GenericPoints

open ModularUnlikelyIntersections.P

noncomputable section

theorem exists_finite_extension_lift {K1 : Type} [Field K1] [Algebra K1 ℂ] (L : IntermediateField K1 ℂ)
    [FiniteDimensional K1 L] (innerFn : K1 →+* analyticGerms) (hEvalComp7 : ∀ a, ev (innerFn a) = algebraMap K1 ℂ a) :
    ∃ η : L →+* analyticGerms, (∀ z : L, ev (η z) = z) ∧ ∀ a : K1, η (algebraMap K1 L a) = innerFn a := by
  haveI : CharZero K1 := ⟨fun a b h => by
    have h' := congrArg (algebraMap K1 ℂ) h
    rw [map_natCast, map_natCast] at h'
    exact Nat.cast_injective h'⟩
  haveI : Algebra.IsSeparable K1 L := inferInstance
  let pb := Field.powerBasisOfFiniteOfSeparable K1 L
  let _ : Algebra K1 analyticGerms := innerFn.toAlgebra
  have hint : IsIntegral K1 pb.gen := pb.isIntegral_gen
  have hsep : (minpoly K1 pb.gen).Separable := Algebra.IsSeparable.isSeparable K1 pb.gen
  have hMinpolyMap : ((minpoly K1 pb.gen).map innerFn).map ev =
      (minpoly K1 pb.gen).map (algebraMap K1 ℂ) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext hEvalComp7
  have hIsRoot : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).IsRoot (pb.gen : ℂ) := by
    rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
    have h1 : (pb.gen : ℂ) = algebraMap L ℂ pb.gen := rfl
    rw [h1, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
  have hNonzero : (minpoly K1 pb.gen).map (algebraMap K1 ℂ) ≠ 0 :=
    Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hRootMult : ((minpoly K1 pb.gen).map (algebraMap K1 ℂ)).rootMultiplicity (pb.gen : ℂ) = 1 := by
    have h1 := Polynomial.rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap K1 ℂ)) (pb.gen : ℂ)
    have h2 := (Polynomial.rootMultiplicity_pos hNonzero).2 hIsRoot
    omega
  obtain ⟨y, hy0, hyr⟩ := ModularUnlikelyIntersections.P.simple_root_lift_holds ((minpoly K1 pb.gen).map innerFn) (pb.gen : ℂ)
    (by rw [hMinpolyMap]; exact hRootMult)
  have hy : Polynomial.aeval y (minpoly K1 pb.gen) = 0 := by
    rw [Polynomial.aeval_def]
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hyr
    exact hyr
  let η := pb.lift y hy
  let evalHom : analyticGerms →ₐ[K1] ℂ := { ev with commutes' := fun a => hEvalComp7 a }
  have hCompEq : evalHom.comp η = IsScalarTower.toAlgHom K1 L ℂ := by
    apply pb.algHom_ext
    show ev (η pb.gen) = (pb.gen : ℂ)
    rw [pb.lift_gen]
    exact hy0
  refine ⟨η.toRingHom, fun z => ?_, fun a => η.commutes a⟩
  exact DFunLike.congr_fun hCompEq z

theorem exists_specialization_lift (hK6 : Type) [Field hK6] [Algebra hK6 ℂ] {n : ℕ} (x0 : Fin n → ℂ) (I : Finset (Fin n))
    (hind : AlgebraicIndependent hK6 (fun i : I => x0 i))
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin hK6 (x0 '' (I : Set (Fin n)))) (x0 i))
    (Y : I → analyticGerms) (hY : ∀ i, ev (Y i) = x0 i) :
    ∃ Z : Fin n → analyticGerms, (∀ i : I, Z i = Y i) ∧ (∀ i, ev (Z i) = x0 i) ∧
      ∀ F : MvPolynomial (Fin n) hK6, MvPolynomial.aeval x0 F = 0 →
        MvPolynomial.eval₂ (constGerm2.comp (algebraMap hK6 ℂ)) Z F = 0 := by
  classical
  obtain ⟨innerFn, hPhiSpec, hPhiAux, hφc⟩ := exists_field_embedding_lift hK6 x0 I hind Y hY
  let L : IntermediateField (IntermediateField.adjoin hK6 (x0 '' (I : Set (Fin n)))) ℂ :=
    IntermediateField.adjoin (IntermediateField.adjoin hK6 (x0 '' (I : Set (Fin n)))) (Set.range x0)
  haveI : FiniteDimensional (IntermediateField.adjoin hK6 (x0 '' (I : Set (Fin n)))) L :=
    IntermediateField.finiteDimensional_adjoin (fun z hz => by
      obtain ⟨i, rfl⟩ := hz
      exact (halg i).isIntegral)
  obtain ⟨η, hEta7, hEtaSpec⟩ := exists_finite_extension_lift L innerFn hPhiSpec
  have hmem : ∀ i, x0 i ∈ L := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let Z : Fin n → analyticGerms := fun i => η ⟨x0 i, hmem i⟩
  refine ⟨Z, fun i => ?_, fun i => hEta7 _, fun F hF => ?_⟩
  · have h1 : (⟨x0 i, hmem i⟩ : L) = algebraMap (IntermediateField.adjoin hK6 (x0 '' (I : Set (Fin n)))) L
        ⟨x0 i, IntermediateField.subset_adjoin hK6 _ (Set.mem_image_of_mem x0 i.2)⟩ := Subtype.ext rfl
    show η ⟨x0 i, hmem i⟩ = Y i
    rw [h1, hEtaSpec, hPhiAux]
  · let ρ : MvPolynomial (Fin n) hK6 →+* L := MvPolynomial.eval₂Hom
      ((algebraMap (IntermediateField.adjoin hK6 (x0 '' (I : Set (Fin n)))) L).comp
        (algebraMap hK6 (IntermediateField.adjoin hK6 (x0 '' (I : Set (Fin n)))))) (fun i => ⟨x0 i, hmem i⟩)
    have hρ : (algebraMap L ℂ).comp ρ = (MvPolynomial.aeval x0).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_C]
        rfl
      · intro i
        simp only [RingHom.comp_apply, ρ, MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, MvPolynomial.aeval_X]
        rfl
    have hθ : (MvPolynomial.eval₂Hom (constGerm2.comp (algebraMap hK6 ℂ)) Z) = η.comp ρ := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
        show constGerm2 (algebraMap hK6 ℂ c) = η (ρ (MvPolynomial.C c))
        rw [show ρ (MvPolynomial.C c) = algebraMap _ L
          (algebraMap hK6 (IntermediateField.adjoin hK6 (x0 '' (I : Set (Fin n)))) c) from
            MvPolynomial.eval₂_C _ _ _, hEtaSpec, hφc]
      · intro i
        rw [MvPolynomial.eval₂Hom_X', RingHom.comp_apply]
        show Z i = η (ρ (MvPolynomial.X i))
        rw [show ρ (MvPolynomial.X i) = ⟨x0 i, hmem i⟩ from MvPolynomial.eval₂_X _ _ _]
    have h0 : ρ F = 0 := by
      apply Subtype.ext
      have h2 := RingHom.congr_fun hρ F
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
      rw [show ((ρ F : L) : ℂ) = algebraMap L ℂ (ρ F) from rfl, h2, hF]
      rfl
    have h3 := RingHom.congr_fun hθ F
    rw [RingHom.comp_apply, h0, map_zero] at h3
    exact h3

end

end ModularFiniteness.Z.GenericPoints

namespace ModularFiniteness.Z.GenericPoints

open ModularUnlikelyIntersections.P Filter Topology

noncomputable section

theorem jFunction_eq {z : ℂ} (hz : 0 < z.im) : ModularFiniteness.jComplex z = ModularUnlikelyIntersections.jComplex z := by
  unfold ModularFiniteness.jComplex ModularUnlikelyIntersections.jComplex
  rw [dif_pos hz, UpperHalfPlane.ofComplex_apply_of_im_pos hz]

theorem analyticAt_j_shift {z0 : ℂ} (hZNe2 : 0 < z0.im) :
    AnalyticAt ℂ (fun s => ModularFiniteness.jComplex (z0 + s)) 0 := by
  have h := ModularUnlikelyIntersections.P.SectorCovers.analyticAt_j_translate (z0 := z0) hZNe2
  refine h.congr ?_
  have hT : Tendsto (fun s : ℂ => z0 + s) (𝓝 0) (𝓝 z0) := by
    simpa using (continuous_const_add z0).tendsto 0
  filter_upwards [hT.eventually ((ModularUnlikelyIntersections.A.AnalyticFoundations.is_open_upper_half_plane).mem_nhds hZNe2)] with s hs
  exact (jFunction_eq hs).symm

theorem coe_aeval_eq_eval_germ {hK6 σ : Type} [Field hK6] [Algebra hK6 ℂ] (H : σ → ℂ → ℂ)
    (F : MvPolynomial σ hK6) :
    (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : ComplexGerm) =
      MvPolynomial.eval₂ ((analyticGerms.subtype.comp constGerm2).comp (algebraMap hK6 ℂ))
        (fun k => ((H k : ℂ → ℂ) : ComplexGerm)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C, MvPolynomial.eval₂_C]
    rfl
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.eval₂_add]
    rw [← hp, ← hq]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rw [← hp]
    rfl

theorem analyticAt_aeval {hK6 σ : Type} [Field hK6] [Algebra hK6 ℂ] (H : σ → ℂ → ℂ) (u : ℂ)
    (hH : ∀ k, AnalyticAt ℂ (H k) u) (F : MvPolynomial σ hK6) :
    AnalyticAt ℂ (fun v => MvPolynomial.aeval (fun k => H k v) F) u := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    exact analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact hp.mul (hH i)

theorem order_ne_zero {z0 : ℂ} (hZNe2 : 0 < z0.im) (x : ℂ)
    (A : AnalyticAt ℂ (fun s => ModularFiniteness.jComplex (z0 + s) - x) 0) :
    GermReparam.germOf (fun s => ModularFiniteness.jComplex (z0 + s) - x) A ≠ 0 := by
  intro h0
  have h1 : (fun s => ModularFiniteness.jComplex (z0 + s) - x) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := by
    have h2 := GermReparam.rep_germOf _ A
    rw [h0] at h2
    have h3 : germRepresentative (0 : analyticGerms) =ᶠ[𝓝 0] (0 : ℂ → ℂ) := Germ.coe_eq.1 (germ_out_eq (0 : analyticGerms))
    exact h2.symm.trans h3
  have h3 : ∀ᶠ w in 𝓝 z0, ModularUnlikelyIntersections.jComplex w = (fun _ => x) w := by
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      simpa using (continuous_sub_right z0).tendsto z0
    filter_upwards [hT.eventually h1, (ModularUnlikelyIntersections.A.AnalyticFoundations.is_open_upper_half_plane).mem_nhds hZNe2] with w hw hImNe2
    simp only [Pi.zero_apply, add_sub_cancel] at hw
    rw [← jFunction_eq hImNe2]
    exact sub_eq_zero.1 hw
  have hAn : AnalyticOnNhd ℂ ModularUnlikelyIntersections.jComplex ModularUnlikelyIntersections.upperHalf := by
    intro z hz
    have h4 := ModularUnlikelyIntersections.P.SectorCovers.analyticAt_j_translate hz
    have h5 : AnalyticAt ℂ (fun w => ModularUnlikelyIntersections.jComplex (z + (w - z))) z :=
      h4.comp_of_eq (analyticAt_id.sub analyticAt_const) (by simp)
    simpa using h5
  have hEqOn6 := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    ModularUnlikelyIntersections.A.AnalyticFoundations.isPreconnected_upper hZNe2 h3
  obtain ⟨w, hw, hNonzero⟩ := ModularUnlikelyIntersections.P.SectorCovers.exists_jInvariant_ne ModularUnlikelyIntersections.J.jInvariantProperties x
  exact hNonzero (hEqOn6 hw)

end

end ModularFiniteness.Z.GenericPoints

namespace ModularFiniteness.Z.GenericPoints

open ModularUnlikelyIntersections.P Filter Topology

noncomputable section

theorem j_local_param_form {z0 : ℂ} (hZNe2 : 0 < z0.im) (x : ℂ) (hx : ModularFiniteness.jComplex z0 = x) (zSym : analyticGerms)
    (hDataZ : ev zSym = x) (H : ℂ → ℂ) (hH : germRepresentative zSym =ᶠ[𝓝 0] H) :
    ∃ (m : ℕ+) (analyticRep : ℂ → ℂ), AnalyticAt ℂ analyticRep 0 ∧ analyticRep 0 = 0 ∧
      ∀ᶠ u in 𝓝 0, ModularFiniteness.jComplex (z0 + analyticRep u) = H (u ^ (m : ℕ)) := by
  have hA : AnalyticAt ℂ (fun s => ModularFiniteness.jComplex (z0 + s) - x) 0 :=
    (analyticAt_j_shift hZNe2).sub analyticAt_const
  let h := GermReparam.germOf (fun s => ModularFiniteness.jComplex (z0 + s) - x) hA
  let y := zSym - constGerm2 x
  have hhNe : h ≠ 0 := order_ne_zero hZNe2 x hA
  have hEvH : ev h = 0 := by
    show ModularFiniteness.jComplex (z0 + 0) - x = 0
    rw [add_zero, hx, sub_self]
  have hEvY : ev y = 0 := by
    show ev (zSym - constGerm2 x) = 0
    rw [map_sub, hDataZ, ev_constGerm, sub_self]
  obtain ⟨m, ψ, hPsiSpec, hcomp⟩ := ModularUnlikelyIntersections.P.analytic_reparametrization_holds h y hhNe hEvH hEvY
  obtain ⟨analyticRep, hMapPsi2, hRepZero, hAtZero6⟩ := GermReparam.exists_representative ψ
  refine ⟨m, analyticRep, hMapPsi2, hAtZero6.trans hPsiSpec, ?_⟩
  have h1 : germRepresentative h =ᶠ[𝓝 0] (fun s => ModularFiniteness.jComplex (z0 + s) - x) := GermReparam.rep_germOf _ _
  have hT : Tendsto analyticRep (𝓝 0) (𝓝 0) := by
    have h2 := hMapPsi2.continuousAt.tendsto
    rwa [hAtZero6, hPsiSpec] at h2
  have hTendsto : Tendsto (germRepresentative ψ) (𝓝 0) (𝓝 0) := hT.congr' hRepZero.symm
  have h2 : ∀ᶠ s in 𝓝 0, germRepresentative h (germRepresentative ψ s) = ModularFiniteness.jComplex (z0 + germRepresentative ψ s) - x := hTendsto.eventually h1
  have h3 : germRepresentative (powSubst m y) =ᶠ[𝓝 0] fun s => germRepresentative y (s ^ (m : ℕ)) := GermReparam.rep_powSubst m y
  have h4 : germRepresentative y =ᶠ[𝓝 0] fun u => H u - x := by
    apply Germ.coe_eq.1
    rw [germ_out_eq]
    show ((zSym : ComplexGerm) - ((constGerm2 x : analyticGerms) : ComplexGerm)) = _
    rw [← germ_out_eq zSym, Germ.coe_eq.2 hH]
    rfl
  have h5 : ∀ᶠ s in 𝓝 0, germRepresentative y (s ^ (m : ℕ)) = H (s ^ (m : ℕ)) - x :=
    (tendsto_pow_nhds_zero m).eventually h4
  filter_upwards [hcomp, h2, h3, h5, hRepZero] with s a b c d e'
  have h6 := b.symm.trans (a.trans (c.trans d))
  rw [e'] at h6
  exact sub_left_injective h6

end

end ModularFiniteness.Z.GenericPoints

namespace ModularFiniteness.Z.GenericPoints

open ModularUnlikelyIntersections.P Filter Topology

noncomputable section

theorem exists_analytic_realization : ModularFiniteness.Z.hMulLe17 := by
  intro hK6 _ _ n x0 I _ hind halg
  classical
  choose τ hτ using fun i => ModularUnlikelyIntersections.J.jScaled_surjective (x0 i)
  let z0 : Fin n → ℂ := fun i => (τ i : ℂ)
  have hZNe2 : ∀ i, 0 < (z0 i).im := fun i => (τ i).im_pos
  have hZ0Eq : ∀ i, ModularFiniteness.jComplex (z0 i) = x0 i := by
    intro i
    show ModularFiniteness.jComplex (τ i : ℂ) = x0 i
    rw [jFunction_eq (τ i).coe_im_pos, ModularUnlikelyIntersections.jComplex_coe]
    exact hτ i
  let Y : I → analyticGerms := fun i => GermReparam.germOf (fun s => ModularFiniteness.jComplex (z0 i + s)) (analyticAt_j_shift (hZNe2 i))
  have hY : ∀ i : I, ev (Y i) = x0 i := fun i => by
    show ModularFiniteness.jComplex (z0 i + 0) = x0 i
    rw [add_zero, hZ0Eq]
  obtain ⟨Z, hZSpec, hZSpec6, hZAux⟩ := exists_specialization_lift hK6 x0 I hind halg Y hY
  choose H hContinuous4 hGermEq hHMem5 using fun k => GermReparam.exists_representative (Z k)
  have hLocalParam : ∀ k : Fin n, ∃ (m : ℕ+) (analyticRep : ℂ → ℂ), AnalyticAt ℂ analyticRep 0 ∧ analyticRep 0 = 0 ∧
      (k ∈ I → m = 1 ∧ analyticRep = id) ∧ ∀ᶠ u in 𝓝 0, ModularFiniteness.jComplex (z0 k + analyticRep u) = H k (u ^ (m : ℕ)) := by
    intro k
    by_cases hk : k ∈ I
    · refine ⟨1, id, analyticAt_id, rfl, fun _ => ⟨rfl, rfl⟩, ?_⟩
      have h1 : germRepresentative (Z k) =ᶠ[𝓝 0] fun s => ModularFiniteness.jComplex (z0 k + s) := by
        rw [show Z k = Y ⟨k, hk⟩ from hZSpec ⟨k, hk⟩]
        exact GermReparam.rep_germOf _ _
      filter_upwards [h1.symm.trans (hGermEq k)] with u hu
      simpa using hu
    · obtain ⟨m, analyticRep, hg, hg0, hEventually25⟩ :=
        j_local_param_form (hZNe2 k) (x0 k) (hZ0Eq k) (Z k) (hZSpec6 k) (H k) (hGermEq k)
      exact ⟨m, analyticRep, hg, hg0, fun h => absurd h hk, hEventually25⟩
  choose m analyticRep hMapPsi2 hAtZero6 hI hEventually25 using hLocalParam
  let e : ℕ := ∏ k, (m k : ℕ)
  have hMDvd : ∀ k, (m k : ℕ) ∣ e := fun k => Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  have he0 : 0 < e := Finset.prod_pos (fun k _ => (m k).pos)
  let quotExp : Fin n → ℕ := fun k => e / (m k : ℕ)
  have hq : ∀ k, quotExp k * (m k : ℕ) = e := fun k => Nat.div_mul_cancel (hMDvd k)
  have hQuotPos : ∀ k, 0 < quotExp k := fun k => Nat.div_pos (Nat.le_of_dvd he0 (hMDvd k)) (m k).pos
  let curve : Fin n → ℂ → ℂ := fun k s => z0 k + analyticRep k (s ^ quotExp k)
  have hCurveEq : ∀ k ∈ I, ∀ s, curve k s = z0 k + s ^ e := by
    intro k hk s
    obtain ⟨h1, h2⟩ := hI k hk
    have h3 : quotExp k = e := by
      have h4 := hq k
      rw [h1, PNat.one_coe, mul_one] at h4
      exact h4
    show z0 k + analyticRep k (s ^ quotExp k) = _
    rw [h2, h3]
    rfl
  have hT : ∀ k, Tendsto (fun s : ℂ => s ^ quotExp k) (𝓝 0) (𝓝 0) := fun k => by
    have h1 := (continuous_pow (quotExp k)).tendsto (0 : ℂ)
    rwa [zero_pow (hQuotPos k).ne'] at h1
  have hAnalytic14 : ∀ k, AnalyticAt ℂ (curve k) 0 := fun k =>
    analyticAt_const.add ((hMapPsi2 k).comp_of_eq (analyticAt_id.pow _) (by simp [(hQuotPos k).ne']))
  have hCurveZero : ∀ k, curve k 0 = z0 k := fun k => by simp [curve, zero_pow (hQuotPos k).ne', hAtZero6 k]
  have hCurveEvent : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), ModularFiniteness.jComplex (curve k s) = H k (s ^ e) := by
    intro k
    filter_upwards [(hT k).eventually (hEventually25 k)] with s hs
    rw [← pow_mul, hq k] at hs
    exact hs
  have hIm : ∀ k, ∀ᶠ s in 𝓝 (0 : ℂ), 0 < (curve k s).im := by
    intro k
    have h1 : ∀ᶠ w in 𝓝 (curve k 0), 0 < w.im :=
      (ModularUnlikelyIntersections.A.AnalyticFoundations.is_open_upper_half_plane).mem_nhds (by rw [hCurveZero]; exact hZNe2 k)
    exact (hAnalytic14 k).continuousAt.tendsto.eventually h1
  obtain ⟨r, hr, hAnalytic⟩ : ∃ r > 0, ∀ u ∈ Metric.ball (0 : ℂ) r, ∀ k, AnalyticAt ℂ (H k) u :=
    Metric.eventually_nhds_iff_ball.1
      (Filter.eventually_all.2 (fun k => (hContinuous4 k).eventually_analyticAt))
  have hPowBall : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r := by
    have hPowTendsto : Tendsto (fun s : ℂ => s ^ e) (𝓝 0) (𝓝 0) := by
      have h1 := (continuous_pow e).tendsto (0 : ℂ)
      rwa [zero_pow he0.ne'] at h1
    exact hPowTendsto.eventually (Metric.ball_mem_nhds 0 hr)
  have hEventually : ∀ᶠ s in 𝓝 (0 : ℂ), s ^ e ∈ Metric.ball (0 : ℂ) r ∧
      ∀ k, (ModularFiniteness.jComplex (curve k s) = H k (s ^ e) ∧ 0 < (curve k s).im ∧ AnalyticAt ℂ (curve k) s) :=
    hPowBall.and (Filter.eventually_all.2 fun k =>
      (hCurveEvent k).and ((hIm k).and (hAnalytic14 k).eventually_analyticAt))
  obtain ⟨δ, hδ, hBall⟩ := Metric.eventually_nhds_iff_ball.1 hEventually
  let ρ : ℝ := δ / 2
  have hρ : 0 < ρ := half_pos hδ
  have hball : ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 → ((ρ * t : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) δ := by
    intro t ht
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos hρ ht.1)]
    calc ρ * t < ρ * 1 := mul_lt_mul_of_pos_left ht.2 hρ
      _ = ρ := mul_one ρ
      _ < δ := half_lt_self hδ
  let z : Fin n → OpenUnitInterval → ℂ := fun k t => curve k ((ρ * (t : ℝ) : ℝ) : ℂ)
  have hQ : ∀ (F : MvPolynomial (Fin n) hK6) (t : OpenUnitInterval),
      MvPolynomial.aeval (fun i => ModularFiniteness.jComplex (z i t)) F =
        MvPolynomial.aeval (fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e)) F := by
    intro F t
    have h1 := hBall _ (hball t t.2)
    have h2 : (fun i => ModularFiniteness.jComplex (z i t)) = fun k => H k (((ρ * (t : ℝ) : ℝ) : ℂ) ^ e) :=
      funext fun k => (h1.2 k).1
    rw [h2]
  refine ⟨z, fun k => ?_, fun k t => ((hBall _ (hball t t.2)).2 k).2.1,
    fun F => ⟨fun hF => ?_, fun hF => ?_⟩, fun i hi => ?_, fun i hi i' hi' => ?_⟩
  · refine ⟨fun t : ℝ => curve k ((ρ * t : ℝ) : ℂ), fun t ht => ?_, fun t => rfl⟩
    have h1 : AnalyticAt ℂ (curve k) ((ρ * t : ℝ) : ℂ) := ((hBall _ (hball t ht)).2 k).2.2
    have h2 : AnalyticAt ℝ (fun t : ℝ => ((ρ * t : ℝ) : ℂ)) t :=
      (Complex.ofRealCLM.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
    exact AnalyticAt.comp (g := curve k) (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ)) h1.restrictScalars h2
  · have hcont : ContinuousAt (fun u => MvPolynomial.aeval (fun k => H k u) F) 0 :=
      (analyticAt_aeval H 0 (fun k => hContinuous4 k) F).continuousAt
    let G : ℝ → ℂ := fun t => MvPolynomial.aeval (fun k => H k (((ρ * t : ℝ) : ℂ) ^ e)) F
    have hContAt : ContinuousAt (fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) 0 :=
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).pow e).continuousAt
    have hZeroPow : ((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e = 0 := by simp [zero_pow he0.ne']
    have hGCont : ContinuousAt G 0 := ContinuousAt.comp_of_eq (g := fun u => MvPolynomial.aeval (fun k => H k u) F)
      (f := fun t : ℝ => ((ρ * t : ℝ) : ℂ) ^ e) hcont hContAt hZeroPow
    have hGZero : G 0 = 0 := by
      have h1 : Tendsto G (𝓝[>] 0) (𝓝 (G 0)) := hGCont.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
        exact ((hQ F ⟨t, ht⟩).symm.trans (hF ⟨t, ht⟩)).symm
      exact tendsto_nhds_unique h1 h2
    have h3 : G 0 = MvPolynomial.aeval x0 F := by
      show MvPolynomial.aeval (fun k => H k (((ρ * (0 : ℝ) : ℝ) : ℂ) ^ e)) F = _
      rw [hZeroPow]
      have h4 : (fun k => H k 0) = x0 := funext fun k => by rw [hHMem5 k, hZSpec6 k]
      rw [h4]
    rw [← h3]
    exact hGZero
  · have hCoeEq : (((fun u => MvPolynomial.aeval (fun k => H k u) F) : ℂ → ℂ) : ComplexGerm) =
        ((0 : ℂ → ℂ) : ComplexGerm) := by
      rw [coe_aeval_eq_eval_germ]
      have h1 : (fun k => ((H k : ℂ → ℂ) : ComplexGerm)) = fun k => ((Z k : analyticGerms) : ComplexGerm) := by
        funext k
        rw [← germ_out_eq (Z k)]
        exact (Germ.coe_eq.2 (hGermEq k)).symm
      rw [h1]
      have h2 := MvPolynomial.eval₂_comp_left analyticGerms.subtype (constGerm2.comp (algebraMap hK6 ℂ)) Z F
      rw [hZAux F hF, map_zero] at h2
      exact h2.symm
    have hEventuallyZero : (fun u => MvPolynomial.aeval (fun k => H k u) F) =ᶠ[𝓝 0] (0 : ℂ → ℂ) :=
      Germ.coe_eq.1 hCoeEq
    have han : AnalyticOnNhd ℂ (fun u => MvPolynomial.aeval (fun k => H k u) F)
        (Metric.ball 0 r) := fun u hu => analyticAt_aeval H u (fun k => hAnalytic u hu k) F
    have hEqOn6 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) r).isPreconnected (Metric.mem_ball_self hr) hEventuallyZero
    intro t
    rw [hQ F t]
    exact hEqOn6 (hBall _ (hball t t.2)).1
  · refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ⟨1 / 4, by norm_num, by norm_num⟩, ?_⟩
    show curve i ((ρ * (1 / 2 : ℝ) : ℝ) : ℂ) ≠ curve i ((ρ * (1 / 4 : ℝ) : ℝ) : ℂ)
    rw [hCurveEq i hi, hCurveEq i hi]
    intro h
    have h1 := add_left_cancel h
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_inj] at h1
    have h2 : (ρ * (1 / 4 : ℝ)) ^ e < (ρ * (1 / 2 : ℝ)) ^ e :=
      pow_lt_pow_left₀ (by nlinarith) (by positivity) he0.ne'
    linarith
  · refine ⟨z0 i - z0 i', fun t => ?_⟩
    show curve i _ - curve i' _ = _
    rw [hCurveEq i hi, hCurveEq i' hi']
    ring

end

end ModularFiniteness.Z.GenericPoints

namespace ModularFiniteness.Z.GenericPoints

theorem generic_point_exists : ModularFiniteness.Z.GenericPointExists := generic_point_exists_of_hyps ModularFiniteness.Z.ComplexAutomorphisms2.exists_alg_indep_holds ModularFiniteness.Z.ComplexAutomorphisms2.embed_over_basis_holds

end ModularFiniteness.Z.GenericPoints
