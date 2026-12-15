/- Reading edition
Combines free graded pieces, their base change, the graded exactness criterion and a flat
cokernel lemma to show exactness of a graded complex persists under arbitrary base change
when cokernels are flat.
-/

module
public import P.AbelianHeights.C.CechComplexStatementCatalog

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial TensorProduct GradedFreeComplex

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

variable {ι B : Type u} [CommRing B]

private theorem decompose_homogeneous_apply (p : MvPolynomial ι B) (n : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule ι B) p n : MvPolynomial ι B) =
      homogeneousComponent n p :=
  decomposition.decompose'_apply p n

private theorem homogeneousComponent_mul_of_isHomogeneous4 {p : MvPolynomial ι B} {n : ℕ}
    (hp : p.IsHomogeneous n) (q : MvPolynomial ι B) (m : ℕ) :
    homogeneousComponent m (p * q) = if n ≤ m then p * homogeneousComponent (m - n) q else 0 := by
  have h := DirectSum.coe_decompose_mul_of_left_mem (homogeneousSubmodule ι B) (b := q) m
    ((mem_homogeneousSubmodule n p).2 hp)
  simpa only [decompose_homogeneous_apply] using h

private def gradedProjection2 {κ : Type*} (t : κ → ℤ) (d : ℤ) (u : κ → MvPolynomial ι B) :
    κ → MvPolynomial ι B :=
  fun l => if 0 ≤ d - t l then homogeneousComponent (d - t l).toNat (u l) else 0

namespace GradedFreeComplex

variable (C : GradedFreeComplex ι B)

private theorem truncateDegree_mem2 (j : ℕ) (d : ℤ)
    (u : Fin (C.rank j) → MvPolynomial ι B) :
    gradedProjection2 (C.twist j) d u ∈ C.gradedPiece j d := by
  refine Submodule.mem_pi.2 fun l _ => ?_
  simp only [gradedProjection2]
  split_ifs
  · exact homogeneousComponent_mem _ _
  · exact Submodule.zero_mem _

private theorem diff_mulVec_gradedProjection2 {j : ℕ} {d : ℤ} {v : Fin (C.rank j) → MvPolynomial ι B}
    (hWitness : v ∈ C.gradedPiece j d) (u : Fin (C.rank (j + 1)) → MvPolynomial ι B)
    (hu : (C.diff j).mulVec u = v) : (C.diff j).mulVec (gradedProjection2 (C.twist (j + 1)) d u) = v := by
  ext k : 1
  have hMemComp := Submodule.mem_pi.1 hWitness k (Set.mem_univ _)
  subst hu
  by_cases hk : 0 ≤ d - C.twist j k
  · simp only [hk, ↓reduceIte, mem_homogeneousSubmodule] at hMemComp
    rw [← homogeneousComponent_eq_self hMemComp]
    simp only [Matrix.mulVec, dotProduct, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l hD
    rw [homogeneousComponent_mul_of_isHomogeneous4 hh, gradedProjection2]
    split_ifs with hl hnm hnm
    · rw [show (d - C.twist (j + 1) l).toNat = (d - C.twist j k).toNat - n by omega]
    · omega
    · omega
    · rw [mul_zero]
  · simp only [hk, ↓reduceIte, Submodule.mem_bot] at hMemComp
    rw [hMemComp]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hD : C.diff j k l = 0
    · simp [hD]
    obtain ⟨n, hn, -⟩ := C.homogeneous j k l hD
    simp only [gradedProjection2, show ¬0 ≤ d - C.twist (j + 1) l by omega, ↓reduceIte, mul_zero]

variable [Fintype ι]

private def gradedDiff (h : GradedExactnessCriterion.{u}) (j : ℕ) (d : ℤ) :
    C.gradedPiece (j + 1) d →ₗ[B] C.gradedPiece j d :=
  LinearMap.codRestrict _
    ((Matrix.mulVecLin (C.diff j)).restrictScalars B ∘ₗ (C.gradedPiece (j + 1) d).subtype)
    fun v => (h ι B C j).1 d v v.2

private theorem gradedDiff_apply (h : GradedExactnessCriterion.{u}) (j : ℕ) (d : ℤ) (v : C.gradedPiece (j + 1) d) :
    (C.gradedDiff h j d v : Fin (C.rank j) → MvPolynomial ι B) = (C.diff j).mulVec v :=
  rfl

private theorem range_eq_ker_of_le (h : GradedExactnessCriterion.{u}) {j : ℕ} {d₀ d : ℤ}
    (hC : C.isExactAbove j d₀) (hd : d₀ ≤ d) : LinearMap.range (C.gradedDiff h (j + 1) d) =
      LinearMap.ker (C.gradedDiff h j d) := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    refine Subtype.ext ?_
    simp [gradedDiff_apply, Matrix.mulVec_mulVec, C.diff_mul_diff]
  · intro hWitness
    have hDiffEq9 : (C.diff j).mulVec v = 0 := congrArg Subtype.val hWitness
    obtain ⟨w, hw, hwv⟩ := ((h ι B C j).2 d₀).1 hC d hd v v.2 hDiffEq9
    exact ⟨⟨w, hw⟩, Subtype.ext hwv⟩

private theorem range_gradedDiffZero2 (h : GradedExactnessCriterion.{u}) (d : ℤ) :
    LinearMap.range (C.gradedDiff h 0 d) =
      (LinearMap.range ((Matrix.mulVecLin (C.diff 0)).restrictScalars B)).comap
        (C.gradedPiece 0 d).subtype := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, hw⟩
    exact ⟨⟨_, C.truncateDegree_mem2 1 d w⟩, Subtype.ext (C.diff_mulVec_gradedProjection2 v.2 w hw)⟩

end GradedFreeComplex

theorem exactness_baseChange_of_flat2 : FlatExactnessChain.{u} := by
  intro hVanish hbc hmul hOcticSplit ι B B' _ _ _ _ C d₀ k hExact hHomogLift j hj d hd v hWitness hDiffEq9
  choose e he using fun i => hbc ι B B' C i d
  have hfl : ∀ i, Module.Flat B (C.gradedPiece i d) := fun i =>
    have := (hVanish ι B C i d).1
    inferInstance
  have hex : ∀ i < k, LinearMap.range (C.gradedDiff hmul (i + 1) d) =
      LinearMap.ker (C.gradedDiff hmul i d) := fun i hi => C.range_eq_ker_of_le hmul (hExact i hi) hd
  have hFlatStep : ∀ i < k, Module.Flat B (C.gradedPiece i d ⧸ LinearMap.range (C.gradedDiff hmul i d)) →
      Module.Flat B (C.gradedPiece (i + 1) d ⧸ LinearMap.range (C.gradedDiff hmul (i + 1) d)) ∧
        LinearMap.range ((C.gradedDiff hmul (i + 1) d).baseChange B') =
          LinearMap.ker ((C.gradedDiff hmul i d).baseChange B') := fun i hi hM =>
    have := hfl (i + 1)
    have := hfl i
    have h := hOcticSplit B _ _ _ _ _ (hex i hi) inferInstance inferInstance hM
    ⟨h.1, h.2 B'⟩
  have hFlatAll : ∀ i ≤ k,
      Module.Flat B (C.gradedPiece i d ⧸ LinearMap.range (C.gradedDiff hmul i d)) := by
    intro i hi
    induction i with
    | zero =>
      have := hHomogLift d hd
      exact Module.Flat.of_linearEquiv (Submodule.quotEquivOfEq _ _ (C.range_gradedDiffZero2 hmul d))
    | succ i ih => exact (hFlatStep i (by omega) (ih (by omega))).1
  have hcomm : ∀ i, (e i).toLinearMap ∘ₗ (C.gradedDiff hmul i d).baseChange B' =
      (C.baseChange2 (algebraMap B B')).gradedDiff hmul i d ∘ₗ (e (i + 1)).toLinearMap := by
    intro i
    refine TensorProduct.AlgebraTensorModule.ext fun a x => ?_
    rw [← mul_one a, ← smul_eq_mul, ← smul_tmul', map_smul, map_smul]
    refine congrArg _ (Subtype.ext (funext fun (l : Fin (C.rank i)) => ?_))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.baseChange_tmul]
    rw [he, GradedFreeComplex.gradedDiff_apply, GradedFreeComplex.gradedDiff_apply, RingHom.map_mulVec]
    congr 1
    exact funext fun l => (he (i + 1) x l).symm
  have ht :
      (e (j + 1)).symm ⟨v, hWitness⟩ ∈ LinearMap.ker ((C.gradedDiff hmul j d).baseChange B') := by
    rw [LinearMap.mem_ker, ← (e j).map_eq_zero_iff]
    have := LinearMap.congr_fun (hcomm j) ((e (j + 1)).symm ⟨v, hWitness⟩)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    rw [this, LinearEquiv.apply_symm_apply]
    exact Subtype.ext hDiffEq9
  rw [← (hFlatStep j hj (hFlatAll j hj.le)).2] at ht
  obtain ⟨s, hs⟩ := ht
  refine ⟨(e (j + 2) s).1, ?_⟩
  have := congrArg Subtype.val (LinearMap.congr_fun (hcomm (j + 1)) s)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hs, LinearEquiv.apply_symm_apply,
    GradedFreeComplex.gradedDiff_apply] at this
  exact this.symm

end ArithmeticCore.AbelianHeights2.AlgebraicTools
