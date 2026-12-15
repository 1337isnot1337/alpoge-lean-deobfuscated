/- Reading edition
Bounds transcendence degree after base change of a domain along a field extension, builds
the algebra map from sections to the function field, and reduces a complex affine
transcendence statement.
-/

module
public import P.AbelianHeights.C.ComplexAffineChartDimensionCriteria

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open CategoryTheory AlgebraicGeometry TensorProduct

private lemma trdeg_base_change_le {F K B : Type} [Field F] [Field K] [Algebra F K] [CommRing B]
    [IsDomain B] [Algebra F B] [IsDomain (K ⊗[F] B)] :
    Algebra.trdeg K (K ⊗[F] B) ≤ Algebra.trdeg F B := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' F B
  have halg := hx.isAlgebraic
  let f : B →ₐ[F] K ⊗[F] B := Algebra.TensorProduct.includeRight
  have hf : Function.Injective f :=
    Algebra.TensorProduct.includeRight_injective (FaithfulSMul.algebraMap_injective F K)
  let S := Algebra.adjoin K (Set.range fun i => (1 : K) ⊗ₜ[F] x i)
  have hle : (Algebra.adjoin F (Set.range x)).map f ≤ S.restrictScalars F := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
    simp only [f, Algebra.TensorProduct.includeRight_apply]
    exact Algebra.subset_adjoin ⟨i, rfl⟩
  have hmem : ∀ c : Algebra.adjoin F (Set.range x), f (c : B) ∈ S := fun c =>
    hle (Subalgebra.mem_map.mpr ⟨(c : B), c.2, rfl⟩)
  let φ : Algebra.adjoin F (Set.range x) →+* S :=
    { toFun := fun c => ⟨f (c : B), hmem c⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b => Subtype.ext (map_mul f (a : B) (b : B))
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun a b => Subtype.ext (map_add f (a : B) (b : B)) }
  have hφ : Function.Injective φ := fun a b h =>
    Subtype.ext (hf (congrArg Subtype.val h))
  have key : ∀ b : B, IsAlgebraic S ((1 : K) ⊗ₜ[F] b) := by
    intro b
    obtain ⟨p, hp, hpb⟩ := halg.isAlgebraic b
    refine ⟨p.map φ, (Polynomial.map_ne_zero_iff hφ).mpr hp, ?_⟩
    have : Polynomial.aeval ((1 : K) ⊗ₜ[F] b) (p.map φ) = f (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def,
        ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
      rfl
    rw [this, hpb, map_zero]
  have hAlgebraic : Algebra.IsAlgebraic S (K ⊗[F] B) := by
    constructor
    intro p
    induction p using TensorProduct.inductionOn with
    | tmul c b =>
      have : c ⊗ₜ[F] b = algebraMap S (K ⊗[F] B) (algebraMap K S c) * ((1 : K) ⊗ₜ[F] b) := by
        rw [← IsScalarTower.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        simp
      rw [this]
      exact (isAlgebraic_algebraMap _).mul (key b)
    | add p q hp hq => exact hp.add hq
  calc Algebra.trdeg K (K ⊗[F] B) ≤ Cardinal.mk (Set.range fun i => (1 : K) ⊗ₜ[F] x i) :=
        Algebra.IsAlgebraic.trdeg_le_cardinalMk K _
    _ ≤ Cardinal.mk ι := Cardinal.mk_range_le
    _ = Algebra.trdeg F B := hx.cardinalMk_eq_trdeg

private def sectionToFunctionField {F : Type} [Field F] (A : AbelianVariety2 F) (W : A.toOver.left.Opens)
    [Nonempty W] :
    letI := A.sectionAlgebra W
    Γ(A.toOver.left, W) →ₐ[F] A.functionField2 :=
  letI := A.sectionAlgebra W
  { (A.toOver.left.germToFunctionField W).hom with
    commutes' := fun a => by
      change ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
        A.toOver.left.presheaf.map (homOfLE le_top).op ≫
          A.toOver.left.germToFunctionField W).hom a = _
      rw [Scheme.germToFunctionField, TopCat.Presheaf.germ_res]
      rfl }

theorem complex_affine_trdeg_reduction : complexAffineTrdegReduction := by
  intro ambientDim hdim F _ A σ W hW hWAux
  let := σ.toAlgebra
  let := A.sectionAlgebra W
  have := ambientDim F A σ W hW hWAux
  have hinj : Function.Injective (sectionToFunctionField A W) :=
    A.toOver.left.germToFunctionField_injective W
  have : IsDomain Γ(A.toOver.left, W) := hinj.isDomain (sectionToFunctionField A W).toRingHom
  calc Algebra.trdeg ℂ (ℂ ⊗[F] Γ(A.toOver.left, W)) ≤ Algebra.trdeg F Γ(A.toOver.left, W) :=
        trdeg_base_change_le
    _ ≤ Algebra.trdeg F A.functionField2 := trdeg_le_of_injective _ hinj
    _ ≤ A.dim := hdim F A

end ArithmeticCore.AbelianHeights2
