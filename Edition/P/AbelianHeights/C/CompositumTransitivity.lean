/- Reading edition
Proves compositum diagrams of fields compose transitively, and that preserving linear
independence yields linear disjointness of the image field from the base extension.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.AlgebraTower

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2
open NumberField Module

namespace formHeightBaseChangeInvariant

variable {K L E E' : Type} [Field K] [Field L] [Field E] [Field E']

theorem linearIndependent_map_of_compositum {a : K →+* L} {b : K →+* E} {c : L →+* E'} {φ : E →+* E'}
    (h : IsCompositum2 a b c φ) {ι : Type} {x : ι → E} (hx : letI := b.toAlgebra; LinearIndependent K x) :
    letI := c.toAlgebra; LinearIndependent L (φ ∘ x) := by
  classical
  letI := b.toAlgebra; letI := c.toAlgebra
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  have := h.2.1 s.card (x ∘ Subtype.val ∘ s.equivFin.symm)
    (hx.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
  exact (linearIndependent_equiv s.equivFin.symm).1 this

public theorem isCompositum_trans {L'' E'' : Type} [Field L''] [Field E''] {a : K →+* L} {b : K →+* E}
    {c : L →+* E'} {ψ : E →+* E'} {a' : L →+* L''} {c'' : L'' →+* E''} {f : E' →+* E''}
    (h₁ : IsCompositum2 a b c ψ) (h₂ : IsCompositum2 a' c c'' f) :
    IsCompositum2 (a'.comp a) b c'' (f.comp ψ) := by
  obtain ⟨h1Left, h1Mid, h₁s⟩ := h₁
  obtain ⟨h2Left, h2Mid, h₂s⟩ := h₂
  refine ⟨?_, fun n x hx => h2Mid n (ψ ∘ x) (h1Mid n x hx), ?_⟩
  · rw [RingHom.comp_assoc, h1Left, ← RingHom.comp_assoc, h2Left, RingHom.comp_assoc]
  · have hcomap : Subfield.closure (Set.range c ∪ Set.range ψ) ≤
        (Subfield.closure (Set.range c'' ∪ Set.range (f.comp ψ))).comap f := by
      rw [Subfield.closure_le]
      rintro _ (⟨l, rfl⟩ | ⟨e, rfl⟩)
      · rw [SetLike.mem_coe, Subfield.mem_comap, ← RingHom.comp_apply, h2Left, RingHom.comp_apply]
        exact Subfield.subset_closure (Or.inl ⟨_, rfl⟩)
      · exact Subfield.subset_closure (Or.inr ⟨e, rfl⟩)
    rw [h₁s] at hcomap
    rw [eq_top_iff, ← h₂s, Subfield.closure_le]
    rintro _ (⟨l, rfl⟩ | ⟨y, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨l, rfl⟩)
    · exact hcomap (Subfield.mem_top y)

theorem linearDisjoint_of_linIndep_preserved {F A E L : Type} [Field F] [Field A] [Field E] [Field L] [Algebra F A]
    [Algebra F E] [Algebra F L] [Algebra L E] [IsScalarTower F L E] (ψ : A →ₐ[F] E)
    (h : ∀ {ι : Type} (x : ι → A), LinearIndependent F x → LinearIndependent L (ψ ∘ x)) :
    ψ.fieldRange.LinearDisjoint L := by
  refine IntermediateField.LinearDisjoint.of_basis_left
    ((Basis.ofVectorSpace F A).map (AlgEquiv.ofInjectiveField ψ).toLinearEquiv) ?_
  convert h _ (Basis.ofVectorSpace F A).linearIndependent using 1
  funext i
  rfl


public theorem compositum_of_tower [Algebra K L] [FiniteDimensional K L] {L'' E'' : Type} [Field L''] [Field E'']
    {b : K →+* E} {c : L →+* E'} {ψ : E →+* E'} (j : L →+* L'') (c'' : L'' →+* E'') (φ : E →+* E'')
    (h₁ : IsCompositum2 (algebraMap K L) b c ψ) (h₂ : IsCompositum2 (j.comp (algebraMap K L)) b c'' φ)
    (hj : letI := j.toAlgebra; FiniteDimensional L L'') :
    ∃ f : E' →+* E'', f.comp ψ = φ ∧ IsCompositum2 j c c'' f := by
  classical
  letI : Algebra K E := b.toAlgebra
  letI : Algebra L E' := c.toAlgebra
  letI : Algebra K E' := (c.comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L E' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra L E'' := (c''.comp j).toAlgebra
  letI : Algebra K E'' := ((c''.comp j).comp (algebraMap K L)).toAlgebra
  haveI : IsScalarTower K L E'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra L'' E'' := c''.toAlgebra
  letI : Algebra L L'' := j.toAlgebra
  haveI : IsScalarTower L L'' E'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional L L'' := hj
  let psiAlg : E →ₐ[K] E' := { ψ with commutes' := fun x => congrArg (· x) h₁.1 }
  let φK : E →ₐ[K] E'' := { φ with commutes' := fun x => congrArg (· x) h₂.1 }
  let basisE := Basis.ofVectorSpace K E
  have hDisjoint13 : psiAlg.fieldRange.LinearDisjoint L :=
    linearDisjoint_of_linIndep_preserved psiAlg fun x hx => linearIndependent_map_of_compositum h₁ hx
  let B := (IsScalarTower.toAlgHom K L E').fieldRange
  haveI : FiniteDimensional K B := LinearEquiv.finiteDimensional
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L E')).toLinearEquiv
  have hsup : psiAlg.fieldRange ⊔ B = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Subfield.closure (Set.range c ∪ Set.range ψ) := h₁.2.2 ▸ Subfield.mem_top x
    refine (Subfield.closure_le (t := (psiAlg.fieldRange ⊔ B).toSubfield)).2 ?_ hx
    rintro _ (⟨l, rfl⟩ | ⟨e, rfl⟩)
    · exact (le_sup_right : B ≤ psiAlg.fieldRange ⊔ B) ⟨l, rfl⟩
    · exact (le_sup_left : psiAlg.fieldRange ≤ psiAlg.fieldRange ⊔ B) ⟨e, rfl⟩
  have H' : psiAlg.fieldRange.toSubalgebra ⊔ B.toSubalgebra = ⊤ := by
    rw [← IntermediateField.sup_toSubalgebra_of_isAlgebraic_right, hsup,
      IntermediateField.top_toSubalgebra]
  have hDisjointB : psiAlg.fieldRange.LinearDisjoint B := by
    rw [IntermediateField.linearDisjoint_iff', AlgHom.fieldRange_toSubalgebra]
    exact hDisjoint13
  let basisMap := basisE.map (AlgEquiv.ofInjectiveField psiAlg).toLinearEquiv
  let eB : B ≃+* L := (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L E')).symm.toRingEquiv
  let bL : Basis _ L E' := (hDisjointB.basisOfBasisLeft H' basisMap).mapCoeffs eB fun l x => by
    simp only [Algebra.smul_def]
    congr 1
    exact congrArg Subtype.val
      ((AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L E')).apply_symm_apply l)
  have hbL : ∀ i, bL i = ψ (basisE i) := fun i => by
    show (hDisjointB.basisOfBasisLeft H' basisMap).mapCoeffs eB _ i = _
    rw [Basis.mapCoeffs_apply]
    erw [Subalgebra.LinearDisjoint.basisOfBasisLeft_apply]
    rfl
  let fL : E' →ₗ[L] E'' := bL.constr L fun i => φ (basisE i)
  have hfb : ∀ i, fL (bL i) = φ (basisE i) := fun i => bL.constr_basis L _ i
  have hFLComp : ∀ e, fL (ψ e) = φ e := by
    have : (fL.restrictScalars K).comp psiAlg.toLinearMap = φK.toLinearMap :=
      basisE.ext fun i => by
        show fL (ψ (basisE i)) = φ (basisE i)
        rw [← hbL, hfb]
    exact fun e => LinearMap.congr_fun this e
  have hleft : ∀ e y, fL (ψ e * y) = φ e * fL y := by
    intro e y
    have : fL ∘ₗ LinearMap.mulLeft L (ψ e) = LinearMap.mulLeft L (φ e) ∘ₗ fL := bL.ext fun k => by
      show fL (ψ e * bL k) = φ e * fL (bL k)
      rw [hbL, ← map_mul ψ, hFLComp, hFLComp, map_mul]
    exact LinearMap.congr_fun this y
  have hmul : ∀ x y, fL (x * y) = fL x * fL y := by
    intro x y
    have : fL ∘ₗ LinearMap.mulRight L y = LinearMap.mulRight L (fL y) ∘ₗ fL := bL.ext fun k => by
      show fL (bL k * y) = fL (bL k) * fL y
      rw [hbL, hleft, hFLComp]
    exact LinearMap.congr_fun this x
  let f : E' →+* E'' :=
    { toFun := fL
      map_one' := by rw [← map_one ψ, hFLComp, map_one]
      map_mul' := hmul
      map_zero' := map_zero fL
      map_add' := map_add fL }
  have hCompEq4 : f.comp ψ = φ := RingHom.ext hFLComp
  have hfc : f.comp c = c''.comp j := RingHom.ext fun l => by
    show fL (algebraMap L E' l) = c'' (j l)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, ← map_one ψ, hFLComp, map_one, Algebra.smul_def,
      mul_one]
    rfl
  refine ⟨f, hCompEq4, hfc, ?_, ?_⟩
  ·
    intro n x hx
    have hφ : LinearIndependent L'' (φ ∘ basisE) :=
      linearIndependent_map_of_compositum h₂ basisE.linearIndependent
    let p := finrank L L''
    let m := Module.finBasis L L''
    have hLinIndepSmul := linearIndependent_smul (R := L) (S := L'') (A := E'') m.linearIndependent hφ
    let G : (Fin p → E') →ₗ[L] E'' :=
      ∑ r : Fin p, ((LinearMap.lsmul L'' E'' (m r)).restrictScalars L) ∘ₗ fL ∘ₗ LinearMap.proj r
    have hGExpand2 : ∀ y, G y = ∑ r, m r • fL (y r) := fun y => by
      show (∑ r : Fin p, ((LinearMap.lsmul L'' E'' (m r)).restrictScalars L) ∘ₗ fL ∘ₗ
        LinearMap.proj r) y = _
      rw [LinearMap.sum_apply]
      rfl
    let P := Pi.basis fun _ : Fin p => bL
    have hGP : ∀ k, G (P k) = m k.1 • φ (basisE k.2) := by
      rintro ⟨r, i⟩
      rw [Pi.basis_apply, hGExpand2, Finset.sum_eq_single r
        (fun r' _ h => by rw [Pi.single_eq_of_ne h, map_zero, smul_zero])
        (fun h => absurd (Finset.mem_univ r) h), Pi.single_eq_same, hfb]
    have hGInj : Function.Injective G := by
      have hLinIndepGP : LinearIndependent L (G ∘ P) := by
        have := (linearIndependent_equiv (Equiv.sigmaEquivProd (Fin p) _)).2 hLinIndepSmul
        convert this using 1
        funext k
        exact hGP k
      have hG : ∀ y, G y = Finsupp.linearCombination L (G ∘ P) (P.repr y) := fun y => by
        conv_lhs => rw [← P.linearCombination_repr y]
        rw [Finsupp.apply_linearCombination]
      intro y y' h
      rw [hG, hG] at h
      exact P.repr.injective (hLinIndepGP h)
    rw [Fintype.linearIndependent_iff]
    intro μ hμ i
    let ν : Fin n → Fin p → L := fun i r => m.repr (μ i) r
    have hμν : ∀ i, μ i = ∑ r, ν i r • m r := fun i => (m.sum_repr (μ i)).symm
    have hy : G (fun r => ∑ i, ν i r • x i) = 0 := by
      rw [hGExpand2, ← hμ]
      simp only [map_sum, map_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hμν i, Finset.sum_smul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_assoc, smul_comm]
      rfl
    have hy0 := hGInj (hy.trans (map_zero G).symm)
    have hν : ∀ r, ν i r = 0 := fun r =>
      Fintype.linearIndependent_iff.1 hx (fun i => ν i r) (congrFun hy0 r) i
    rw [hμν i]
    simp [hν]
  · rw [eq_top_iff, ← h₂.2.2]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_)
    rintro _ ⟨e, rfl⟩
    exact ⟨ψ e, hFLComp e⟩

end formHeightBaseChangeInvariant

end ArithmeticCore.AbelianHeights2.Neron2
