/- Reading edition
Builds the rational Lie subalgebra of symplectic matrices whose commutator action lies in
the ℚ-span of conjugation-minus-identity maps from a group, and transfers this property to
ℝ and ℂ.
-/

import Mathlib
import P.Siegel.A.AtypicalAnalyticFrameworkAssembly
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace Siegel2.AnalyticUniformization

variable {g : ℕ}

private def adjMinusId (R : Type) [CommRing R] (γ : SubFamily g) : MatrixFamily g R → MatrixFamily g R :=
  fun b => conjAction3 R γ b - b

private def adjointSpan (R : Type) [Field R] [CharZero R] (Γ : Subgroup (SubFamily g)) :
    Submodule ℚ (MatrixFamily g R → MatrixFamily g R) :=
  Submodule.span ℚ (adjMinusId R '' (Γ : Set (SubFamily g)))

private def commutatorMap (R : Type) [Field R] [CharZero R] (a : MatrixFamily g ℚ) : MatrixFamily g R → MatrixFamily g R :=
  fun b => a.map (Rat.cast : ℚ → R) * b - b * a.map (Rat.cast : ℚ → R)

private lemma ratCast_map_eq_mapMatrix (R : Type) [Field R] [CharZero R] (a : MatrixFamily g ℚ) :
    a.map (Rat.cast : ℚ → R) = (Rat.castHom R).mapMatrix a := rfl

private lemma castHom_mul (R : Type) [CommRing R] (γ δ : SubFamily g) :
    repMatrix R (γ * δ) = repMatrix R γ * repMatrix R δ := by
  show (γ.1 * δ.1).map (Int.castRingHom R) = γ.1.map (Int.castRingHom R) * δ.1.map (Int.castRingHom R)
  exact Matrix.map_mul

private lemma conj_mul_apply (R : Type) [CommRing R] (γ δ : SubFamily g) (b : MatrixFamily g R) :
    conjAction3 R (γ * δ) b = conjAction3 R γ (conjAction3 R δ b) := by
  simp only [conjAction3, _root_.mul_inv_rev, castHom_mul, Matrix.mul_assoc]

private lemma conj_add2 (R : Type) [CommRing R] (γ : SubFamily g) (x y : MatrixFamily g R) :
    conjAction3 R γ (x + y) = conjAction3 R γ x + conjAction3 R γ y := by
  simp only [conjAction3, Matrix.mul_add, Matrix.add_mul]

private lemma conj_rat_smul (R : Type) [Field R] [CharZero R] (γ : SubFamily g) (q : ℚ) (x : MatrixFamily g R) :
    conjAction3 R γ (q • x) = q • conjAction3 R γ x := by
  simp only [conjAction3, ← Rat.cast_smul_eq_qsmul R, Matrix.mul_smul, Matrix.smul_mul]

private lemma adjMinusId_comp (R : Type) [CommRing R] (γ δ : SubFamily g) :
    adjMinusId R γ ∘ adjMinusId R δ = adjMinusId R (γ * δ) - adjMinusId R γ - adjMinusId R δ := by
  funext b
  simp only [Function.comp_apply, Pi.sub_apply, adjMinusId, conj_mul_apply]
  rw [show conjAction3 R γ (conjAction3 R δ b - b) = conjAction3 R γ (conjAction3 R δ b) - conjAction3 R γ b by
    simp only [conjAction3, Matrix.mul_sub, Matrix.sub_mul]]
  abel

private lemma comp_mem_adjointSpan (R : Type) [Field R] [CharZero R] (Γ : Subgroup (SubFamily g))
    {f h : MatrixFamily g R → MatrixFamily g R} (hf : f ∈ adjointSpan R Γ) (hh : h ∈ adjointSpan R Γ) :
    f ∘ h ∈ adjointSpan R Γ := by
  have generator : ∀ γ ∈ Γ, adjMinusId R γ ∘ h ∈ adjointSpan R Γ := by
    intro γ hγ
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨δ, hδ, rfl⟩ := hx
      rw [adjMinusId_comp]
      exact sub_mem (sub_mem (Submodule.subset_span ⟨_, Γ.mul_mem hγ hδ, rfl⟩)
        (Submodule.subset_span ⟨_, hγ, rfl⟩)) (Submodule.subset_span ⟨_, hδ, rfl⟩)
    | zero =>
      have hMapZero4 : adjMinusId R γ ∘ (0 : MatrixFamily g R → MatrixFamily g R) = 0 := by
        funext b
        simp [adjMinusId, conjAction3]
      rw [hMapZero4]
      exact zero_mem _
    | add x y _ _ hx hy =>
      have hAdditive : adjMinusId R γ ∘ (x + y) = adjMinusId R γ ∘ x + adjMinusId R γ ∘ y := by
        funext b
        simp only [Function.comp_apply, Pi.add_apply, adjMinusId, conj_add2]
        abel
      rw [hAdditive]
      exact add_mem hx hy
    | smul q x _ hx =>
      have hSmulComm3 : adjMinusId R γ ∘ (q • x) = q • (adjMinusId R γ ∘ x) := by
        funext b
        simp only [Function.comp_apply, Pi.smul_apply, adjMinusId, conj_rat_smul, smul_sub]
      rw [hSmulComm3]
      exact Submodule.smul_mem _ q hx
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, hγ, rfl⟩ := hx
    exact generator γ hγ
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul q x _ hx => exact Submodule.smul_mem _ q hx

private lemma isAdjointComb_iff_mem (R : Type) [Field R] [CharZero R] (Γ : Subgroup (SubFamily g)) (a : MatrixFamily g ℚ) :
    isCommutatorInGammaSpan R Γ a ↔ commutatorMap R a ∈ adjointSpan R Γ := by
  constructor
  · rintro ⟨s, c, hs, h⟩
    have hsum : commutatorMap R a = ∑ γ ∈ s, c γ • adjMinusId R γ := by
      funext b
      rw [Finset.sum_apply]
      refine (h b).trans (Finset.sum_congr rfl fun γ _ => ?_)
      rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
      rfl
    rw [hsum]
    exact Submodule.sum_mem _ fun γ hγ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hs γ hγ, rfl⟩)
  · intro h
    obtain ⟨l, hl, hlSum⟩ := (Finsupp.mem_span_image_iff_linearCombination ℚ).1 h
    refine ⟨l.support, l, fun γ hγ => (Finsupp.mem_supported ℚ l).1 hl (Finset.mem_coe.2 hγ),
      fun b => ?_⟩
    have hb := congrFun hlSum b
    rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply] at hb
    refine hb.symm.trans (Finset.sum_congr rfl fun γ _ => ?_)
    rw [Pi.smul_apply, Rat.cast_smul_eq_qsmul R]
    rfl

private lemma commutatorMap_add (R : Type) [Field R] [CharZero R] (a a' : MatrixFamily g ℚ) :
    commutatorMap R (a + a') = commutatorMap R a + commutatorMap R a' := by
  funext b
  simp only [commutatorMap, ratCast_map_eq_mapMatrix, map_add, Pi.add_apply, Matrix.add_mul, Matrix.mul_add]
  abel

private lemma commutatorMap_smul (R : Type) [Field R] [CharZero R] (q : ℚ) (a : MatrixFamily g ℚ) :
    commutatorMap R (q • a) = q • commutatorMap R a := by
  have hcast : (q • a).map (Rat.cast : ℚ → R) = (q : R) • a.map (Rat.cast : ℚ → R) := by
    ext i j
    simp
  funext b
  simp only [commutatorMap, hcast, Pi.smul_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub,
    Rat.cast_smul_eq_qsmul R]

private lemma commutatorMap_lie (R : Type) [Field R] [CharZero R] (a a' : MatrixFamily g ℚ) :
    commutatorMap R (a * a' - a' * a) =
      commutatorMap R a ∘ commutatorMap R a' - commutatorMap R a' ∘ commutatorMap R a := by
  funext b
  simp only [commutatorMap, ratCast_map_eq_mapMatrix, map_sub, map_mul, Function.comp_apply, Pi.sub_apply]
  noncomm_ring

private lemma isSymplecticLie_commutator {a a' : MatrixFamily g ℚ} (ha : IsSymplecticLieSubalgebra a) (ha' : IsSymplecticLieSubalgebra a') :
    IsSymplecticLieSubalgebra (a * a' - a' * a) := by
  unfold IsSymplecticLieSubalgebra at *
  have left : aᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a) := eq_neg_of_add_eq_zero_left ha
  have right : a'ᵀ * J (Fin g) ℚ = -(J (Fin g) ℚ * a') := eq_neg_of_add_eq_zero_left ha'
  rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, left, right, Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, right, left]
  simp only [Matrix.neg_mul, neg_neg, Matrix.mul_sub, Matrix.mul_assoc]
  abel

private def symplecticAdjointLieSubalgebra (Γ : Subgroup (SubFamily g)) : LieSubalgebra ℚ (MatrixFamily g ℚ) where
  carrier := {a | IsSymplecticLieSubalgebra a ∧ isCommutatorInGammaSpan ℚ Γ a}
  add_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    refine ⟨?_, ?_⟩
    · unfold IsSymplecticLieSubalgebra at *
      rw [transpose_add, Matrix.add_mul, Matrix.mul_add,
        show aᵀ * J (Fin g) ℚ + a'ᵀ * J (Fin g) ℚ + (J (Fin g) ℚ * a + J (Fin g) ℚ * a') =
          (aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a) + (a'ᵀ * J (Fin g) ℚ + J (Fin g) ℚ * a') by abel,
        ha, ha', add_zero]
    · rw [isAdjointComb_iff_mem] at *
      rw [commutatorMap_add]
      exact add_mem hs hs'
  zero_mem' := by
    refine ⟨by simp [IsSymplecticLieSubalgebra], ?_⟩
    rw [isAdjointComb_iff_mem]
    have hMapZero4 : commutatorMap ℚ (0 : MatrixFamily g ℚ) = 0 := by
      funext b
      simp [commutatorMap]
    rw [hMapZero4]
    exact zero_mem _
  smul_mem' := by
    rintro q a ⟨ha, hs⟩
    refine ⟨?_, ?_⟩
    · unfold IsSymplecticLieSubalgebra at *
      rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, ha, smul_zero]
    · rw [isAdjointComb_iff_mem] at *
      rw [commutatorMap_smul]
      exact Submodule.smul_mem _ q hs
  lie_mem' := by
    rintro a a' ⟨ha, hs⟩ ⟨ha', hs'⟩
    rw [Ring.lie_def]
    refine ⟨isSymplecticLie_commutator ha ha', ?_⟩
    rw [isAdjointComb_iff_mem] at *
    rw [commutatorMap_lie]
    exact sub_mem (comp_mem_adjointSpan ℚ Γ hs hs') (comp_mem_adjointSpan ℚ Γ hs' hs)

private lemma ratCast_conj_eq (R : Type) [Field R] [CharZero R] (γ : SubFamily g) (b : MatrixFamily g ℚ) :
    (conjAction3 ℚ γ b).map (Rat.cast : ℚ → R) = conjAction3 R γ (b.map (Rat.cast : ℚ → R)) := by
  have hMapCast : ∀ δ : SubFamily g, (repMatrix ℚ δ).map (Rat.cast : ℚ → R) = repMatrix R δ := by
    intro δ
    ext i j
    simp [repMatrix]
  simp only [conjAction3, ratCast_map_eq_mapMatrix, map_mul] at hMapCast ⊢
  rw [hMapCast, hMapCast]

private lemma isAdjointComb_of_rat (R : Type) [Field R] [CharZero R] (Γ : Subgroup (SubFamily g)) (a : MatrixFamily g ℚ)
    (h : isCommutatorInGammaSpan ℚ Γ a) : isCommutatorInGammaSpan R Γ a := by
  obtain ⟨s, c, hs, hq⟩ := h
  refine ⟨s, c, hs, fun b => ?_⟩
  set A := a.map (Rat.cast : ℚ → R)
  let F : MatrixFamily g R →ₗ[R] MatrixFamily g R := LinearMap.mulLeft R A - LinearMap.mulRight R A -
    ∑ γ ∈ s, (c γ : R) • (LinearMap.mulLeft R (repMatrix R γ) ∘ₗ LinearMap.mulRight R (repMatrix R γ⁻¹) -
      LinearMap.id)
  have hF : ∀ x, F x = A * x - x * A - ∑ γ ∈ s, (c γ : R) • (conjAction3 R γ x - x) := by
    intro x
    simp [F, conjAction3, LinearMap.sum_apply, Matrix.mul_assoc]
  have hunit : ∀ i j, F (single i j 1) = 0 := by
    intro i j
    have hq' := congrArg (Rat.castHom R).mapMatrix (hq (single i j 1))
    have hMapEq : (Rat.castHom ℚ).mapMatrix a = a := by
      ext k l
      simp
    have hMapSingle : (Rat.castHom R).mapMatrix (single i j (1 : ℚ)) = single i j 1 := by
      ext k l
      simp only [RingHom.mapMatrix_apply, single_apply, Matrix.map_apply]
      split_ifs <;> simp
    have hSmulComm3 : ∀ (q : ℚ) (M : MatrixFamily g ℚ),
        (Rat.castHom R).mapMatrix (q • M) = (q : R) • (Rat.castHom R).mapMatrix M := by
      intro q M
      ext k l
      simp
    have hconj : ∀ (γ : SubFamily g) (M : MatrixFamily g ℚ),
        (Rat.castHom R).mapMatrix (conjAction3 ℚ γ M) = conjAction3 R γ ((Rat.castHom R).mapMatrix M) :=
      fun γ M => ratCast_conj_eq R γ M
    simp only [ratCast_map_eq_mapMatrix, map_sub, map_mul, map_sum, hMapEq, Rat.cast_id, hSmulComm3, hconj,
      hMapSingle] at hq'
    rw [hF, sub_eq_zero]
    exact hq'
  have hMapZero4 : F b = 0 := by
    rw [Matrix.matrix_eq_sum_single b, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show single i j (b i j) = b i j • single i j (1 : R) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, hunit, smul_zero]
  rw [hF] at hMapZero4
  exact sub_eq_zero.1 hMapZero4

theorem rational_lie_subalgebra_exists : RationalLieSubalgebraExists := by
  intro g Γ
  exact ⟨⟨symplecticAdjointLieSubalgebra Γ, fun a => Iff.rfl⟩,
    fun a ha => ⟨isAdjointComb_of_rat ℝ Γ a ha, isAdjointComb_of_rat ℂ Γ a ha⟩⟩

end Siegel2.AnalyticUniformization
