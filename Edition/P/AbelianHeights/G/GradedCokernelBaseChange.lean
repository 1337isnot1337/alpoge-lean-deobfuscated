/- Reading edition
Constructs an isomorphism between the degree d cokernel of a base-changed graded complex
and the base change of the original cokernel piece, using degree truncation and graded
piece base change.
-/

module
public import P.AbelianHeights.C.CechComplexStatementCatalog

public section

noncomputable section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem homogeneousComponent_mul_of_isHomogeneous3 {σ R : Type*} [CommRing R]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p.IsHomogeneous n) (q : MvPolynomial σ R) (m : ℕ) :
    homogeneousComponent m (p * q) = if n ≤ m then p * homogeneousComponent (m - n) q else 0 := by
  classical
  have h := DirectSum.coe_decompose_mul_of_left_mem (𝒜 := homogeneousSubmodule σ R) (b := q) m
    ((mem_homogeneousSubmodule n p).2 hp)
  rwa [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]

namespace GradedFreeComplex

variable {ι R : Type*} [CommRing R] (C : GradedFreeComplex ι R)

private def truncateDegree (j : ℕ) (d : ℤ) (v : Fin (C.rank j) → MvPolynomial ι R) :
    Fin (C.rank j) → MvPolynomial ι R :=
  fun l => if 0 ≤ d - C.twist j l then homogeneousComponent (d - C.twist j l).toNat (v l) else 0

private theorem truncateDegree_mem (j : ℕ) (d : ℤ) (v : Fin (C.rank j) → MvPolynomial ι R) :
    C.truncateDegree j d v ∈ C.gradedPiece j d := by
  refine Submodule.mem_pi.2 fun l _ => ?_
  by_cases h : 0 ≤ d - C.twist j l <;>
    simp only [truncateDegree, h, ↓reduceIte, homogeneousComponent_mem, Submodule.zero_mem]

private theorem truncateDegree_of_mem {j : ℕ} {d : ℤ} {v : Fin (C.rank j) → MvPolynomial ι R}
    (hWitness : v ∈ C.gradedPiece j d) : C.truncateDegree j d v = v := by
  funext l
  have hl := Submodule.mem_pi.1 hWitness l (Set.mem_univ l)
  by_cases h : 0 ≤ d - C.twist j l
  · simp only [h, ↓reduceIte] at hl
    simp only [truncateDegree, h, ↓reduceIte,
      homogeneousComponent_eq_self ((mem_homogeneousSubmodule _ _).1 hl)]
  · simp only [h, ↓reduceIte, Submodule.mem_bot] at hl
    simp only [truncateDegree, h, ↓reduceIte, hl]

private theorem diff_mulVec_truncateDegree (j : ℕ) (d : ℤ) (u : Fin (C.rank (j + 1)) → MvPolynomial ι R) :
    (C.diff j).mulVec (C.truncateDegree (j + 1) d u) = C.truncateDegree j d ((C.diff j).mulVec u) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, truncateDegree]
  by_cases hk : 0 ≤ d - C.twist j k
  · simp only [hk, ↓reduceIte, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l hD
    rw [homogeneousComponent_mul_of_isHomogeneous3 hh]
    by_cases hl : 0 ≤ d - C.twist (j + 1) l
    · simp only [hl, ↓reduceIte, show n ≤ (d - C.twist j k).toNat by omega,
        show (d - C.twist (j + 1) l).toNat = (d - C.twist j k).toNat - n by omega]
    · simp only [hl, ↓reduceIte, show ¬n ≤ (d - C.twist j k).toNat by omega, mul_zero]
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, -⟩ := C.homogeneous j k l hD
    simp only [show ¬0 ≤ d - C.twist (j + 1) l by omega, ↓reduceIte, mul_zero]

private theorem diff_mulVec_mem_gradedPiece {j : ℕ} {d : ℤ} {v : Fin (C.rank (j + 1)) → MvPolynomial ι R}
    (hWitness : v ∈ C.gradedPiece (j + 1) d) : (C.diff j).mulVec v ∈ C.gradedPiece j d := by
  rw [← C.truncateDegree_of_mem hWitness, diff_mulVec_truncateDegree]
  exact C.truncateDegree_mem j d _

private def gradedDiffZero (d : ℤ) : C.gradedPiece 1 d →ₗ[R] C.gradedPiece 0 d :=
  LinearMap.codRestrict _
    ((Matrix.mulVecLin (C.diff 0)).restrictScalars R ∘ₗ (C.gradedPiece 1 d).subtype)
    fun v => C.diff_mulVec_mem_gradedPiece v.2

private abbrev boundaryInPiece (d : ℤ) : Submodule R (C.gradedPiece 0 d) :=
  (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars R)).comap (C.gradedPiece 0 d).subtype

private theorem range_gradedDiffZero (d : ℤ) : LinearMap.range (C.gradedDiffZero d) = C.boundaryInPiece d := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.1, rfl⟩
  · rintro ⟨u, hu⟩
    refine ⟨⟨C.truncateDegree 1 d u, C.truncateDegree_mem 1 d u⟩, Subtype.ext ?_⟩
    change (C.diff 0).mulVec (C.truncateDegree 1 d u) = x.1
    rw [diff_mulVec_truncateDegree, show (C.diff 0).mulVec u = x.1 from hu, C.truncateDegree_of_mem x.2]

end GradedFreeComplex

open GradedFreeComplex

theorem cokernel_baseChange_equiv : CokernelBaseChangeAssembly.{u} := by
  intro hbase _ ι B B' _ _ _ C d
  set C' := C.baseChange2 (algebraMap B B')
  obtain ⟨e, he⟩ := hbase ι B B' C 0 d
  obtain ⟨e₁, he₁⟩ := hbase ι B B' C 1 d
  have hcomm : e.toLinearMap ∘ₗ (C.gradedDiffZero d).baseChange B' =
      C'.gradedDiffZero d ∘ₗ e₁.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun a v => ?_
    have h1 : e (1 ⊗ₜ C.gradedDiffZero d v) = C'.gradedDiffZero d (e₁ (1 ⊗ₜ v)) := by
      refine Subtype.ext (funext fun k => (he _ k).trans ?_)
      change MvPolynomial.map (algebraMap B B') ((C.diff 0).mulVec v.1 k) =
        ((C.diff 0).map (MvPolynomial.map (algebraMap B B'))).mulVec (e₁ (1 ⊗ₜ v)).1 k
      exact (RingHom.map_mulVec (MvPolynomial.map (algebraMap B B')) (C.diff 0) v.1 k).trans
        (congrArg (fun w => Matrix.mulVec _ w k) (funext fun l => (he₁ v l).symm))
    have ha : ∀ {M : Type u} [AddCommGroup M] [Module B M] (m : M),
        a ⊗ₜ[B] m = a • (1 ⊗ₜ[B] m : B' ⊗[B] M) := fun m => by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearEquiv.coe_coe]
    rw [ha, ha, map_smul, map_smul, map_smul, h1]
  have hc : ∀ s, e ((C.gradedDiffZero d).baseChange B' s) = C'.gradedDiffZero d (e₁ s) :=
    fun s => LinearMap.congr_fun hcomm s
  have hex : Function.Exact ((C.gradedDiffZero d).baseChange B')
      ((C.boundaryInPiece d).mkQ.baseChange B') := by
    rw [LinearMap.baseChange_eq_ltensor, LinearMap.baseChange_eq_ltensor]
    exact lTensor_exact B' (LinearMap.exact_iff.2 (by rw [Submodule.ker_mkQ, range_gradedDiffZero]))
      (Submodule.mkQ_surjective _)
  let ψ := (C.boundaryInPiece d).mkQ.baseChange B' ∘ₗ e.symm.toLinearMap
  have hψ : Function.Surjective ψ := by
    have h0 : Function.Surjective ((C.boundaryInPiece d).mkQ.baseChange B') := by
      rw [LinearMap.baseChange_eq_ltensor]
      exact LinearMap.lTensor_surjective B' (Submodule.mkQ_surjective _)
    exact h0.comp e.symm.surjective
  have hKerPsi : LinearMap.ker ψ = C'.boundaryInPiece d := by
    ext x
    rw [LinearMap.mem_ker, ← C'.range_gradedDiffZero d]
    refine (hex (e.symm x)).trans ⟨fun ⟨s, hs⟩ => ⟨e₁ s, ?_⟩, fun ⟨t, ht⟩ => ⟨e₁.symm t, ?_⟩⟩
    · rw [← hc, hs, LinearEquiv.apply_symm_apply]
    · apply e.injective
      rw [LinearEquiv.apply_symm_apply, hc, LinearEquiv.apply_symm_apply, ht]
  exact ⟨(Submodule.quotEquivOfEq _ _ hKerPsi.symm).trans (ψ.quotKerEquivOfSurjective hψ)⟩

end ArithmeticCore.AbelianHeights2.AlgebraicTools
