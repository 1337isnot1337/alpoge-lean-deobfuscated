/- Reading edition
Proves algebraicity transfers to larger adjoined base fields and algebraic independence
transfers along algebraic dependence, then derives that generic Gauss data forces the
sup-norm compatibility of two embeddings.
-/

module
public import P.AbelianHeights.R.ResidueFieldTransferToolkit

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual IsLocalRing Polynomial Constructions2 ResidueFieldReduction
open scoped NNReal

namespace SupNormExtension
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra AlgebraicNumbers3 F] [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 Ω]
  (s : FinitePlace5) (w : Valuation Ω ℝ≥0) (a : F →ₐ[AlgebraicNumbers3] Ω) (b : E →ₐ[AlgebraicNumbers3] Ω)

theorem isAlgebraic_adjoin_extend_base {k K Y : Type} [Field k] [Field K] [Field Y] [Algebra k K] [Algebra K Y]
    [Algebra k Y] [IsScalarTower k K Y] (S : Set Y) {y : Y} (h : IsAlgebraic (Algebra.adjoin k S) y) :
    IsAlgebraic (Algebra.adjoin K S) y := by
  have hle : Algebra.adjoin k S ≤ (Algebra.adjoin K S).restrictScalars k :=
    Algebra.adjoin_le fun z hz => (Subalgebra.mem_restrictScalars k).2 (Algebra.subset_adjoin hz)
  let φ : Algebra.adjoin k S →+* Algebra.adjoin K S :=
    { toFun := fun z => ⟨z, (Subalgebra.mem_restrictScalars k).1 (hle z.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (Algebra.adjoin k S) (Algebra.adjoin K S) := φ.toAlgebra
  haveI : IsScalarTower (Algebra.adjoin k S) (Algebra.adjoin K S) Y := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact h.extendScalars fun z z' hz => Subtype.ext (show (z : Y) = z' from congrArg Subtype.val hz)

theorem algebraicIndependent_of_algebraic_over {K Y : Type} [Field K] [Field Y] [Algebra K Y] {g : ℕ}
    (u t : Fin g → Y) (hu : AlgebraicIndependent K u)
    (halg : ∀ i, IsAlgebraic (Algebra.adjoin K (Set.range t)) (u i)) : AlgebraicIndependent K t := by
  set M := AlgebraicIndependent.matroid K Y
  have hI : M.Indep (Set.range u) :=
    AlgebraicIndependent.matroid_indep_iff.2 ((algebraicIndependent_subtype_range hu.injective).2 hu)
  have hRangeSub : Set.range u ⊆ M.closure (Set.range t) := by
    rintro _ ⟨i, rfl⟩
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe, Subalgebra.mem_algebraicClosure]
    exact halg i
  have h3 : (Set.range u).encard ≤ M.eRk (Set.range t) := by
    rw [← Matroid.eRk_closure_eq]
    exact hI.encard_le_eRk_of_subset hRangeSub
  have hu' : (Set.range u).encard = (Set.univ : Set (Fin g)).encard := by
    rw [← Set.image_univ]
    exact hu.injective.encard_image _
  have ht' : (Set.univ.image t).encard ≤ (Set.univ : Set (Fin g)).encard := Set.encard_image_le _ _
  rw [Set.image_univ] at ht'
  have h4 := M.eRk_le_encard (Set.range t)
  have hfin : (Set.univ : Set (Fin g)).encard ≠ ⊤ := Set.encard_ne_top_iff.2 Set.finite_univ
  have heq : (Set.range t).encard = (Set.univ : Set (Fin g)).encard := le_antisymm ht' (hu' ▸ h3.trans h4)
  have hrk : M.eRk (Set.range t) = (Set.range t).encard := le_antisymm h4 (heq ▸ hu' ▸ h3)
  have hS : M.Indep (Set.range t) := (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.finite_range t)).2 hrk
  have hinj : Function.Injective t := by
    rw [← Set.injOn_univ]
    refine Set.Finite.injOn_of_encard_image_eq Set.finite_univ ?_
    rw [Set.image_univ]
    exact heq
  exact (algebraicIndependent_subtype_range hinj).1 (AlgebraicIndependent.matroid_indep_iff.1 hS)

theorem sup_norm_extension_of_generic (hDisjoint24 : CompositumFractionSpec) (hW : isValueCompatible s w) (g : ℕ) (T : Fin g → F)
    (hch : hasSharpFrame s g (segmentPoint w a)) (hG : isGaussUnitVia b w (a ∘ T)) : PreservesOrthonormality s w a b := by
  obtain ⟨frameVec, hFrame⟩ := hch
  have hcF := comap_valuation_algebraMap s w a hW
  have hComapB := comap_valuation_algebraMap s w b hW
  letI baseAlgebra3 : Algebra (baseResidueField2 s) (ResidueField (segmentPoint w a).valuationSubring) := baseResidueAlgebra s (segmentPoint w a) hcF
  letI hOmega5 : Algebra (baseResidueField2 s) (ResidueField w.valuationSubring) := baseResidueAlgebra s w hW.1
  letI residueAlgebra3 : Algebra (ResidueField (segmentPoint w b).valuationSubring) (ResidueField w.valuationSubring) :=
    residueComapAlgebra w (b : E →+* Ω)
  letI iK : Algebra (baseResidueField2 s) (ResidueField (segmentPoint w b).valuationSubring) := baseResidueAlgebra s (segmentPoint w b) hComapB
  haveI : IsScalarTower (baseResidueField2 s) (ResidueField (segmentPoint w b).valuationSubring)
      (ResidueField w.valuationSubring) := IsScalarTower.of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := residue_surjective c
    change residue _ (valuationSubringMap2 s w hW.1 c) = residue _ (valuationSubringComap w (b : E →+* Ω) (valuationSubringMap2 s (segmentPoint w b) hComapB c))
    congr 1
    exact Subtype.ext (b.commutes c).symm
  haveI := base_residue_field_isAlgClosed s
  let a' : ResidueField (segmentPoint w a).valuationSubring →ₐ[baseResidueField2 s] ResidueField w.valuationSubring :=
    { ResidueField.map (valuationSubringComap w (a : F →+* Ω)) with
      commutes' := fun c => by
        obtain ⟨c, rfl⟩ := residue_surjective c
        change residue _ (valuationSubringComap w (a : F →+* Ω) (valuationSubringMap2 s (segmentPoint w a) hcF c)) = residue _ (valuationSubringMap2 s w hW.1 c)
        congr 1
        exact Subtype.ext (a.commutes c) }
  have ha' : ∀ (y : F) (hy : segmentPoint w a y ≤ 1), a' (residue _ ⟨y, hy⟩) = residue _ ⟨a y, hy⟩ :=
    fun y hy => ResidueField.map_residue _ _
  have hFrameLe : ∀ i, segmentPoint w a (frameVec i) ≤ 1 := hFrame.frame.mem
  set residueFrame := residueCoordinates (segmentPoint w a) frameVec hFrameLe
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin (baseResidueField2 s) (Set.range residueFrame))
      (ResidueField (segmentPoint w a).valuationSubring) := ⟨fun y => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := residue_surjective y
    obtain ⟨q, hq, h0, h1⟩ := hFrame.unitLift x hx
    exact residue_separable s (segmentPoint w a) hcF frameVec hFrameLe hFrame.auxiliaryValue2 hx q
      (fun i => (Subfield.closure_le (t := (IntermediateField.adjoin AlgebraicNumbers3 (Set.range frameVec)).toSubfield).2
        (IntermediateField.subset_adjoin AlgebraicNumbers3 _) (hq i).1)) (fun i => (hq i).2) h0 h1⟩
  have hTLe : ∀ i, w (a (T i)) ≤ 1 := fun i => by
    letI := (b : E →+* Ω).toAlgebra
    have h := hG (MvPolynomial.X i)
    rw [MvPolynomial.aeval_X, MvPolynomial.support_X, Finset.sup_singleton] at h
    simp at h
    exact h.le
  have hind := residues_algebraicIndependent_of_gauss w (b : E →+* Ω) (a ∘ T) hTLe hG
  have hCompLe : ∀ i, w ((a ∘ frameVec) i) ≤ 1 := hFrameLe
  have hAdapted11 : IsGaussValuation s.v w (a ∘ frameVec) := fun P => by
    have h := hFrame.auxiliaryValue2 P
    change w (a (MvPolynomial.aeval frameVec P)) = _ at h
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h
  have hres : residueCoordinates w (a ∘ frameVec) hCompLe = a' ∘ residueFrame := funext fun j => (ha' (frameVec j) (hFrameLe j)).symm
  have halg : ∀ i, IsAlgebraic (Algebra.adjoin (ResidueField (segmentPoint w b).valuationSubring)
      (Set.range (a' ∘ residueFrame))) (residueCoordinates w (a ∘ T) hTLe i) := fun i => by
    obtain ⟨q, hq, h0, h1⟩ := hFrame.unitLift (T i) (hTLe i)
    have hClosureLe : Subfield.closure (Set.range frameVec) ≤
        (IntermediateField.adjoin AlgebraicNumbers3 (Set.range (a ∘ frameVec))).toSubfield.comap (a : F →+* Ω) :=
      Subfield.closure_le.2 fun _ ⟨j, hj⟩ => hj ▸ IntermediateField.subset_adjoin AlgebraicNumbers3 _ ⟨j, rfl⟩
    have he : ∀ p : F[X], (p.map (a : F →+* Ω)).eval (a (T i)) = a (p.eval (T i)) := fun p => by
      rw [Polynomial.eval_map]
      exact Polynomial.eval₂_hom (a : F →+* Ω) (T i)
    have hs := residue_separable s w hW.1 (a ∘ frameVec) hCompLe hAdapted11 (x := a (T i)) (hTLe i) (q.map (a : F →+* Ω))
      (fun j => by rw [Polynomial.coeff_map]; exact hClosureLe (hq j).1) (fun j => by rw [Polynomial.coeff_map]; exact (hq j).2)
      (by rw [he]; exact h0) (by rw [Polynomial.derivative_map, he]; exact h1)
    rw [hres] at hs
    exact isAlgebraic_adjoin_extend_base (k := baseResidueField2 s) _
      ((IntermediateField.isAlgebraic_adjoin_iff).1 hs.isIntegral.isAlgebraic)
  have hAlgIndep7 : AlgebraicIndependent (ResidueField (segmentPoint w b).valuationSubring) (a' ∘ residueFrame) :=
    algebraicIndependent_of_algebraic_over _ _ hind halg
  have hdis := hDisjoint24 (baseResidueField2 s) (ResidueField (segmentPoint w a).valuationSubring) (ResidueField (segmentPoint w b).valuationSubring)
    (ResidueField w.valuationSubring) a' g residueFrame hsep hAlgIndep7
  refine sup_norm_extension_of_residue_criterion s w a b hW fun n x h1 hli => ?_
  have h2 := hdis n (residueCoordinates (segmentPoint w a) x h1) hli
  convert h2 using 1
  exact funext fun i => (ha' (x i) (h1 i)).symm

end SupNormExtension

public theorem sup_norm_extension_holds : GaussCriterionStep := by
  intro _ hDisjoint24 F E Ω _ _ _ _ _ _ a b s w hW g T hch hG
  exact SupNormExtension.sup_norm_extension_of_generic s w a b hDisjoint24 hW g T hch hG

end ArithmeticCore.AbelianHeights2.Semistable2
