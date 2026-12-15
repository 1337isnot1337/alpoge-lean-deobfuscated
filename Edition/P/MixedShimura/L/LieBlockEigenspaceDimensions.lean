/- Reading edition
Studies entrywise conjugation of complex matrices and eigenspaces of ad J for a complex
structure J inside a block Lie algebra, computing dimension identities for auxiliary sums
of these subspaces.
-/

import Mathlib

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.scaleFactor5
open Matrix Complex Module

def conjMatrix {m n : Type} (A : Matrix m n ℂ) : Matrix m n ℂ := A.map (starRingEnd ℂ)

section
variable {l m n : Type}
theorem conjMatrix_add (A B : Matrix m n ℂ) : conjMatrix (A + B) = conjMatrix A + conjMatrix B := by ext; simp [conjMatrix]
theorem conj_sub (A B : Matrix m n ℂ) : conjMatrix (A - B) = conjMatrix A - conjMatrix B := by ext; simp [conjMatrix]
theorem conjMatrix_zero : conjMatrix (0 : Matrix m n ℂ) = 0 := by ext; simp [conjMatrix]
theorem conjMatrix_conjMatrix (A : Matrix m n ℂ) : conjMatrix (conjMatrix A) = A := by ext; simp [conjMatrix]
theorem conj_smul2 (t : ℂ) (A : Matrix m n ℂ) : conjMatrix (t • A) = (starRingEnd ℂ t) • conjMatrix A := by ext; simp [conjMatrix]
theorem conj_smul_imag (t : ℝ) (A : Matrix m n ℂ) : conjMatrix ((t * I) • A) = -(t * I) • conjMatrix A := by ext; simp [conjMatrix]
theorem conjMatrix_mul [Fintype m] (A : Matrix l m ℂ) (B : Matrix m n ℂ) : conjMatrix (A * B) = conjMatrix A * conjMatrix B := Matrix.map_mul

def conjugateMatrixSubspace (K : Submodule ℂ (Matrix m n ℂ)) : Submodule ℂ (Matrix m n ℂ) where
  carrier := {A | conjMatrix A ∈ K}
  add_mem' a b := by rw [Set.mem_setOf_eq, conjMatrix_add]; exact add_mem a b
  zero_mem' := by rw [Set.mem_setOf_eq, conjMatrix_zero]; exact zero_mem K
  smul_mem' t A a := by rw [Set.mem_setOf_eq, conj_smul2]; exact K.smul_mem _ a

theorem finrank_conjSubmodule (K : Submodule ℂ (Matrix m n ℂ)) : finrank ℂ (conjugateMatrixSubspace K) = finrank ℂ K := by
  let e : conjugateMatrixSubspace K ≃+ K :=
    { toFun := fun A => ⟨conjMatrix A.1, A.2⟩
      invFun := fun A => ⟨conjMatrix A.1, show conjMatrix (conjMatrix A.1) ∈ K by rw [conjMatrix_conjMatrix]; exact A.2⟩
      left_inv := fun A => Subtype.ext (conjMatrix_conjMatrix _)
      right_inv := fun A => Subtype.ext (conjMatrix_conjMatrix _)
      map_add' := fun A B => Subtype.ext (conjMatrix_add _ _) }
  exact congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (starRingEnd ℂ) e
    (starRingEnd_self_apply (R := ℂ) |> Function.Involutive.bijective) fun t A => Subtype.ext (conj_smul2 _ _))
end

def ad {n : Type} [Fintype n] [DecidableEq n] (J : Matrix n n ℂ) : End ℂ (Matrix n n ℂ) :=
  LinearMap.mulLeft ℂ J - LinearMap.mulRight ℂ J

theorem ad_apply2 {n : Type} [Fintype n] [DecidableEq n] (J A : Matrix n n ℂ) : ad J A = J * A - A * J := rfl

theorem ad_cube_eq_neg_four {n : Type} [Fintype n] [DecidableEq n] {J : Matrix n n ℂ} (h : J * J = -1) (A : Matrix n n ℂ) :
    ad J (ad J (ad J A)) = (-4 : ℂ) • ad J A := by
  have : (-4 : ℂ) • ad J A = -(ad J A + ad J A + ad J A + ad J A) := by module
  rw [this]
  simp only [ad_apply2]
  linear_combination (norm := noncomm_ring) h * (J * A) - 3 * (h * (A * J)) + 3 * ((J * A) * h) - (A * J) * h

theorem eq_zero_of_smul_eq_zero {V : Type} [AddCommGroup V] [Module ℂ V] {t : ℂ} {x : V} (ht : t ≠ 0) (h : t • x = 0) : x = 0 :=
  (smul_eq_zero.1 h).resolve_left ht

theorem finrank_sup_of_disjoint {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (s t : Submodule ℂ V)
    (h : ∀ A ∈ s, A ∈ t → A = 0) : finrank ℂ ↥(s ⊔ t) = finrank ℂ s + finrank ℂ t := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, (Submodule.disjoint_def.2 h).eq_bot, finrank_bot, add_zero]

variable {n m r : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

structure HermitianLieData (n m r : Type) [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] where
  el : (ℂ × Matrix m m ℂ × Matrix m r ℂ × Matrix r r ℂ) →ₗ[ℂ] Matrix n n ℂ
  scaledBoxBudget : Matrix m r ℂ →ₗ[ℂ] Matrix m r ℂ →ₗ[ℂ] Matrix r r ℂ
  sp : Submodule ℂ (Matrix m m ℂ)
  h : Submodule ℂ (Matrix n n ℂ)
  alt : ∀ p, scaledBoxBudget p p = 0
  inj : ∀ c a b S, el (c, a, b, S) = 0 → a = 0 ∧ b = 0 ∧ S = 0
  monoElt : ∀ c a b S c' a' b' S', a ∈ sp → a' ∈ sp → ad (el (c, a, b, S)) (el (c', a', b', S')) =
    el (0, ad a a', a * b' - a' * b + c' • b - c • b', scaledBoxBudget b b' + (2 * c') • S - (2 * c) • S')
  conj : ∀ c a b S, conjMatrix (el (c, a, b, S)) = el (starRingEnd ℂ c, conjMatrix a, conjMatrix b, conjMatrix S)
  ad_mem : ∀ a ∈ sp, ∀ a' ∈ sp, ad a a' ∈ sp
  par : ∀ A ∈ h, ∃ c a b S, a ∈ sp ∧ A = el (c, a, b, S)
  hb : ∀ A ∈ h, ∀ B ∈ h, ad A B ∈ h
  hc : ∀ A ∈ h, conjMatrix A ∈ h

namespace HermitianLieData
variable (X : HermitianLieData n m r)

structure ComplexStructureData (J : Matrix n n ℂ) (j : Matrix m m ℂ) (x : Matrix m r ℂ) (y : Matrix r r ℂ) : Prop where
  eq : J = X.el (I, j, x, y)
  sq : J * J = -1
  hSqNegOne : j * j = -1
  re : conjMatrix j = j
  sp : j ∈ X.sp
  ev : j * x = -I • x

def eigenSubmodule (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.h ⊓ LinearMap.ker (ad J * ad J - (2 * I) • ad J)
def AdjointPairs (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.h ⊓ LinearMap.ker (ad J - (2 * I) • 1)
def hNPos4 : Submodule ℂ (Matrix n n ℂ) :=
  X.h ⊓ LinearMap.range (X.el ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _)
def ApproximateQuadraticFormPrinciple : Submodule ℂ (Matrix n n ℂ) :=
  X.h ⊓ LinearMap.range (X.el ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _)
def FirstAuxIndex (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.eigenSubmodule J ⊔ X.hNPos4 ⊔ conjugateMatrixSubspace (X.AdjointPairs J)
def SecondAuxIndex (J : Matrix n n ℂ) : Submodule ℂ (Matrix n n ℂ) := X.eigenSubmodule J ⊓ X.hNPos4 ⊔ X.ApproximateQuadraticFormPrinciple ⊔ conjugateMatrixSubspace (X.eigenSubmodule J ⊓ X.hNPos4)

variable {X} {J : Matrix n n ℂ} {j : Matrix m m ℂ} {x : Matrix m r ℂ} {y : Matrix r r ℂ}

theorem mem_baseKernel_iff {A : Matrix n n ℂ} : A ∈ X.eigenSubmodule J ↔ A ∈ X.h ∧ ad J (ad J A) - (2 * I) • ad J A = 0 := Iff.rfl
theorem mem_adjointPairs_iff {A : Matrix n n ℂ} : A ∈ X.AdjointPairs J ↔ A ∈ X.h ∧ ad J A - (2 * I) • A = 0 := Iff.rfl
theorem mem_blockPart_iff {A : Matrix n n ℂ} : A ∈ X.hNPos4 ↔ A ∈ X.h ∧ ∃ b S, X.el (0, 0, b, S) = A :=
  and_congr_right fun _ => ⟨fun ⟨p, e⟩ => ⟨p.1, p.2, e⟩, fun ⟨b, S, e⟩ => ⟨(b, S), e⟩⟩
theorem mem_cornerPart_iff {A : Matrix n n ℂ} : A ∈ X.ApproximateQuadraticFormPrinciple ↔ A ∈ X.h ∧ ∃ S, X.el (0, 0, 0, S) = A := Iff.rfl

theorem inj' {c c' : ℂ} {a a' : Matrix m m ℂ} {b b' : Matrix m r ℂ} {S S' : Matrix r r ℂ}
    (e : X.el (c, a, b, S) = X.el (c', a', b', S')) : a = a' ∧ b = b' ∧ S = S' := by
  rw [← sub_eq_zero, ← map_sub] at e
  simpa only [sub_eq_zero] using X.inj _ _ _ _ e

theorem ComplexStructureData.D (P : X.ComplexStructureData J j x y) (c : ℂ) {a : Matrix m m ℂ} (ha : a ∈ X.sp) (b : Matrix m r ℂ) (S : Matrix r r ℂ) :
    ∃ b' S', ad J (X.el (c, a, b, S)) = X.el (0, ad j a, b', S') := ⟨_, _, by rw [P.eq, X.monoElt _ _ _ _ _ _ _ _ P.sp ha]⟩

theorem ComplexStructureData.ad_el_apply (P : X.ComplexStructureData J j x y) (b : Matrix m r ℂ) (S : Matrix r r ℂ) :
    ad J (X.el (0, 0, b, S)) = X.el (0, 0, j * b - I • b, X.scaledBoxBudget x b - (2 * I) • S) := by
  rw [P.eq, X.monoElt _ _ _ _ _ _ _ _ P.sp (zero_mem _)]
  simp

theorem ComplexStructureData.mul_mul_eq_neg (P : X.ComplexStructureData J j x y) (b : Matrix m r ℂ) : j * (j * b) = -b := by
  rw [← Matrix.mul_assoc, P.hSqNegOne, Matrix.neg_mul, Matrix.one_mul]

theorem ComplexStructureData.conj_ad_comm (P : X.ComplexStructureData J j x y) (a : Matrix m m ℂ) : conjMatrix (ad j a) = ad j (conjMatrix a) := by
  rw [ad_apply2, conj_sub, conjMatrix_mul, conjMatrix_mul, P.re, ad_apply2]

theorem ComplexStructureData.ad_eigen_of_mem (P : X.ComplexStructureData J j x y) {c : ℂ} {a : Matrix m m ℂ} (ha : a ∈ X.sp) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (c, a, b, S) ∈ X.eigenSubmodule J) : ad j (ad j a) - (2 * I) • ad j a = 0 := by
  have := (mem_baseKernel_iff.1 h).2
  obtain ⟨b1, S1, e1⟩ := P.D c ha b S
  obtain ⟨b2, WeightedMaximum, e2⟩ := P.D 0 (X.ad_mem _ P.sp _ ha) b1 S1
  rw [e1, e2, ← map_smul, ← map_sub] at this
  exact (X.inj _ _ _ _ this).1

theorem ComplexStructureData.weight_polynomial_matrix_bound (P : X.ComplexStructureData J j x y) {A : Matrix n n ℂ} (h : A ∈ conjugateMatrixSubspace (X.AdjointPairs J)) :
    A ∈ X.h ∧ ∃ a b S, A = X.el (0, a, b, S) ∧ ad j a = -(2 * I) • a ∧ (a = 0 → A = 0) := by
  obtain ⟨h1, h2⟩ := mem_adjointPairs_iff.1 h
  refine ⟨conjMatrix_conjMatrix A ▸ X.hc _ h1, ?_⟩
  obtain ⟨c, a, b, S, ha, e⟩ := X.par _ h1
  obtain ⟨b1, S1, e1⟩ := P.D c ha b S
  have h3 := h2
  rw [e, e1, sub_eq_zero, ← map_smul] at h3
  obtain ⟨k1_2, k2, hLower8⟩ := inj' h3
  have i0 : (2 * I : ℂ) ≠ 0 := by simp
  have e2 : conjMatrix A = X.el (0, a, b, S) := by
    refine sub_eq_zero.1 (eq_zero_of_smul_eq_zero i0 ?_)
    rw [smul_sub, e, ← map_smul, ← h3, k1_2, k2, hLower8, ← map_smul]
    simp
  refine ⟨conjMatrix a, conjMatrix b, conjMatrix S, by rw [← conjMatrix_conjMatrix A, e2, X.conj, map_zero], ?_, fun a0 => ?_⟩
  · rw [← P.conj_ad_comm, k1_2]
    simpa using conj_smul_imag 2 a
  · have a1 : a = 0 := by rw [← conjMatrix_conjMatrix a, a0, conjMatrix_zero]
    rw [e2, a1, P.ad_el_apply, ← map_smul, ← map_sub] at h2
    obtain ⟨-, l1, routing_lower_bound⟩ := X.inj _ _ _ _ h2
    have hEigen11 : j * b = (3 * I) • b := by
      have : j * b - I • b - (2 * I) • b = 0 := l1
      linear_combination (norm := module) this
    have hbZero : b = 0 := by
      have := P.mul_mul_eq_neg b
      rw [hEigen11, Matrix.mul_smul, hEigen11] at this
      exact eq_zero_of_smul_eq_zero (t := 8) (by norm_num) (by linear_combination (norm := module) (9 * I_mul_I) • b - this)
    have hEqZero4 : X.scaledBoxBudget x b - (2 * I) • S - (2 * I) • S = 0 := routing_lower_bound
    rw [hbZero, map_zero] at hEqZero4
    have S0 : S = 0 := eq_zero_of_smul_eq_zero (t := 4 * I) (by simp) (by linear_combination (norm := module) -hEqZero4)
    rw [← conjMatrix_conjMatrix A, e2, a1, hbZero, S0, show X.el (0, 0, 0, 0) = 0 from map_zero _, conjMatrix_zero]

theorem ComplexStructureData.mul_eq_and_form_eq_of_mem_eigen (P : X.ComplexStructureData J j x y) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : ad J (ad J (X.el (0, 0, b, S))) - (2 * I) • ad J (X.el (0, 0, b, S)) = 0) :
    j * b = I • b ∧ X.scaledBoxBudget x b = (2 * I) • S := by
  rw [P.ad_el_apply, P.ad_el_apply, ← map_smul, ← map_sub] at h
  obtain ⟨-, l1, routing_lower_bound⟩ := X.inj _ _ _ _ h
  have hEigen11 : j * (j * b - I • b) - I • (j * b - I • b) - (2 * I) • (j * b - I • b) = 0 := l1
  have hEqZero4 : X.scaledBoxBudget x (j * b - I • b) - (2 * I) • (X.scaledBoxBudget x b - (2 * I) • S) -
    (2 * I) • (X.scaledBoxBudget x b - (2 * I) • S) = 0 := routing_lower_bound
  rw [Matrix.mul_sub, Matrix.mul_smul, P.mul_mul_eq_neg] at hEigen11
  have k : j * b - I • b = 0 :=
    eq_zero_of_smul_eq_zero (t := 4 * I) (by simp) (by linear_combination (norm := module) -hEigen11 - I_mul_I • b)
  rw [k, map_zero] at hEqZero4
  exact ⟨sub_eq_zero.1 k, sub_eq_zero.1 (eq_zero_of_smul_eq_zero (t := 4 * I) (by simp)
    (by linear_combination (norm := module) -hEqZero4))⟩

theorem eq_zero_of_ad_eigen {a : Matrix m m ℂ} (h1 : ad j (ad j a) - (2 * I) • ad j a = 0) (h2 : ad j a = -(2 * I) • a) : a = 0 := by
  rw [h2, map_smul, h2] at h1
  exact eq_zero_of_smul_eq_zero (t := 8) (by norm_num) (by linear_combination (norm := module) (8 * I_mul_I) • a - h1)

theorem ComplexStructureData.exists_scaled_trace_projection (P : X.ComplexStructureData J j x y) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (c, a, b, S) ∈ X.eigenSubmodule J ⊔ X.hNPos4) :
    ad j (ad j a) - (2 * I) • ad j a = 0 ∧ ∃ b' S', X.el (c, a, b', S') ∈ X.eigenSubmodule J := by
  obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 h
  obtain ⟨-, b1, S1, rfl⟩ := mem_blockPart_iff.1 hq
  have e1 : p = X.el (c, a, b - b1, S - S1) := by
    rw [eq_sub_of_add_eq e, ← map_sub]
    simp
  obtain ⟨c2, a2, b2, WeightedMaximum, ha, e2⟩ := X.par p hp.1
  have := (inj' (e1.symm.trans e2)).1
  subst this
  exact ⟨P.ad_eigen_of_mem ha (e2 ▸ hp), _, _, e1 ▸ hp⟩

theorem ComplexStructureData.finrank_firstAuxIndex (P : X.ComplexStructureData J j x y) : X.FirstAuxIndex J ≤ X.h ∧ finrank ℂ (X.FirstAuxIndex J) + finrank ℂ ↥(X.eigenSubmodule J ⊓ X.hNPos4) =
    finrank ℂ (X.eigenSubmodule J) + finrank ℂ X.hNPos4 + finrank ℂ (X.AdjointPairs J) := by
  refine ⟨sup_le (sup_le inf_le_left inf_le_left) fun A h => (P.weight_polynomial_matrix_bound h).1, ?_⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (X.eigenSubmodule J) X.hNPos4
  have h2 := finrank_sup_of_disjoint (X.eigenSubmodule J ⊔ X.hNPos4) (conjugateMatrixSubspace (X.AdjointPairs J)) (by
    intro A a b
    obtain ⟨-, a', b', S', rfl, k1_2, k2⟩ := P.weight_polynomial_matrix_bound b
    exact k2 (eq_zero_of_ad_eigen (P.exists_scaled_trace_projection a).1 k1_2))
  rw [finrank_conjSubmodule] at h2
  unfold FirstAuxIndex
  omega

theorem ComplexStructureData.finrank_aux_eq (P : X.ComplexStructureData J j x y) : X.SecondAuxIndex J ≤ X.hNPos4 ∧ finrank ℂ (X.SecondAuxIndex J) =
    2 * finrank ℂ ↥(X.eigenSubmodule J ⊓ X.hNPos4) + finrank ℂ X.ApproximateQuadraticFormPrinciple := by
  have z : ∀ S, X.el (0, 0, 0, S) ∈ X.eigenSubmodule J → X.el (0, 0, 0, S) = 0 := fun S h => by
    have := (P.mul_eq_and_form_eq_of_mem_eigen h.2).2
    rw [map_zero] at this
    rw [eq_zero_of_smul_eq_zero (by simp) this.symm]
    exact map_zero _
  refine ⟨sup_le (sup_le inf_le_right fun A ⟨a, S, e⟩ => mem_blockPart_iff.2 ⟨a, 0, S, e⟩) fun A h => ?_, ?_⟩
  · obtain ⟨a, b, S, e⟩ := mem_blockPart_iff.1 h.2
    exact mem_blockPart_iff.2 ⟨conjMatrix_conjMatrix A ▸ X.hc _ a, conjMatrix b, conjMatrix S, by rw [← conjMatrix_conjMatrix A, ← e, X.conj, map_zero, conjMatrix_zero]⟩
  have h1 := finrank_sup_of_disjoint (X.eigenSubmodule J ⊓ X.hNPos4) X.ApproximateQuadraticFormPrinciple (by
    rintro _ a ⟨-, S, rfl⟩
    exact z S a.1)
  have h2 := finrank_sup_of_disjoint (X.eigenSubmodule J ⊓ X.hNPos4 ⊔ X.ApproximateQuadraticFormPrinciple) (conjugateMatrixSubspace (X.eigenSubmodule J ⊓ X.hNPos4)) (by
    intro A a b
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 a
    obtain ⟨-, b1, S1, rfl⟩ := mem_blockPart_iff.1 hp.2
    obtain ⟨-, WeightedMaximum, rfl⟩ := mem_cornerPart_iff.1 hq
    have b' : conjMatrix (X.el (0, 0, b1, S1) + X.el (0, 0, 0, WeightedMaximum)) ∈ X.eigenSubmodule J := b.1
    have e : conjMatrix (X.el (0, 0, b1, S1) + X.el (0, 0, 0, WeightedMaximum)) = X.el (0, 0, conjMatrix b1, conjMatrix (S1 + WeightedMaximum)) := by
      rw [← map_add]
      simp only [Prod.mk_add_mk, add_zero, X.conj, map_zero, conjMatrix_zero]
    rw [e] at b'
    have k1_2 := congrArg conjMatrix (P.mul_eq_and_form_eq_of_mem_eigen hp.1.2).1
    rw [conjMatrix_mul, P.re, conj_smul2, conj_I, (P.mul_eq_and_form_eq_of_mem_eigen b'.2).1] at k1_2
    have k2 : conjMatrix b1 = 0 := eq_zero_of_smul_eq_zero (t := 2 * I) (by simp) (by linear_combination (norm := module) k1_2)
    rw [k2] at b' e
    rw [← conjMatrix_conjMatrix (_ + _), e, z _ b', conjMatrix_zero])
  rw [finrank_conjSubmodule] at h2
  unfold SecondAuxIndex
  omega

theorem ComplexStructureData.le_aux_indices (P : X.ComplexStructureData J j x y) (hIndexJ : J ∈ X.h) : X.h ≤ X.FirstAuxIndex J ∧ X.hNPos4 ≤ X.SecondAuxIndex J := by
  have hm : ∀ (t : ℂ), ∀ A ∈ X.h, (8 : ℂ)⁻¹ • (ad J (ad J A) - t • ad J A) ∈ X.h := fun t A h =>
    X.h.smul_mem _ (sub_mem (X.hb _ hIndexJ _ (X.hb _ hIndexJ _ h)) (X.h.smul_mem _ (X.hb _ hIndexJ _ h)))
  have hMemKernel : ∀ A ∈ X.h, A + (8 : ℂ)⁻¹ • (ad J (ad J A) - (2 * I) • ad J A) ∈ X.eigenSubmodule J := fun A h =>
    mem_baseKernel_iff.2 ⟨add_mem h (hm _ A h), by
      simp only [map_add, map_smul, map_sub, ad_cube_eq_neg_four P.sq]
      linear_combination (norm := module) ((2 : ℂ)⁻¹ * I_mul_I) • ad J (ad J A)⟩
  have k1_2 : ∀ A ∈ X.h, (8 : ℂ)⁻¹ • (ad J (ad J A) - -(2 * I) • ad J A) ∈ X.AdjointPairs J := fun A h =>
    mem_adjointPairs_iff.2 ⟨hm _ A h, by
      simp only [map_smul, map_sub, ad_cube_eq_neg_four P.sq]
      linear_combination (norm := module) -(((2 : ℂ)⁻¹ * I_mul_I) • ad J A)⟩
  have sh : ∀ (t : ℂ) c a b S, a ∈ X.sp → ∃ b' S', (8 : ℂ)⁻¹ • (ad J (ad J (X.el (c, a, b, S))) -
      t • ad J (X.el (c, a, b, S))) = X.el (0, (8 : ℂ)⁻¹ • (ad j (ad j a) - t • ad j a), b', S') := by
    intro t c a b S ha
    obtain ⟨b1, S1, e1⟩ := P.D c ha b S
    obtain ⟨b2, WeightedMaximum, e2⟩ := P.D 0 (X.ad_mem _ P.sp _ ha) b1 S1
    refine ⟨(8 : ℂ)⁻¹ • (b2 - t • b1), (8 : ℂ)⁻¹ • (WeightedMaximum - t • S1), ?_⟩
    rw [e1, e2, ← map_smul, ← map_sub, ← map_smul]
    simp
  have hAdCombination : ∀ b S, ∃ S', (8 : ℂ)⁻¹ • (ad J (ad J (X.el (0, 0, b, S))) - (2 * I) • ad J (X.el (0, 0, b, S))) =
      X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') := by
    intro b S
    rw [P.ad_el_apply, P.ad_el_apply, ← map_smul, ← map_sub, ← map_smul]
    refine ⟨_, congrArg X.el (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext ?_ rfl)))⟩
    show (8 : ℂ)⁻¹ • (j * (j * b - I • b) - I • (j * b - I • b) - (2 * I) • (j * b - I • b)) = _
    rw [Matrix.mul_sub, Matrix.mul_smul, P.mul_mul_eq_neg]
    linear_combination (norm := module) -(((8 : ℂ)⁻¹ * I_mul_I) • b)
  refine ⟨fun A h => ?_, fun A h => ?_⟩
  · obtain ⟨c, a, b, S, ha, e⟩ := X.par A h
    obtain ⟨c', a', b', S', ha', e'⟩ := X.par _ (X.hc A h)
    have hConjEqA : conjMatrix a' = a := by
      have := congrArg conjMatrix e'
      rw [conjMatrix_conjMatrix, e, X.conj] at this
      exact (inj' this).1.symm
    obtain ⟨b1, S1, e1⟩ := sh (2 * I) c a b S ha
    obtain ⟨b2, WeightedMaximum, e2⟩ := sh (-(2 * I)) c' a' b' S' ha'
    rw [← e] at e1
    rw [← e'] at e2
    have m1 := hMemKernel A h
    have rho_inv_mul_rho := k1_2 _ (X.hc A h)
    have base_ad_cube_mul_vec := hm (2 * I) A h
    rw [e1] at m1 base_ad_cube_mul_vec
    rw [e2] at rho_inv_mul_rho
    have hLiftMem9 : conjMatrix _ ∈ conjugateMatrixSubspace (X.AdjointPairs J) := show conjMatrix (conjMatrix _) ∈ X.AdjointPairs J by rw [conjMatrix_conjMatrix]; exact rho_inv_mul_rho
    have hSubMem9 := sub_mem (X.hc _ rho_inv_mul_rho.1) base_ad_cube_mul_vec
    have hMemInter := mem_blockPart_iff.2 ⟨hSubMem9, conjMatrix b2 - b1, conjMatrix WeightedMaximum - S1, by
      rw [X.conj, ← map_sub, conj_smul2, conj_sub, conj_smul2, P.conj_ad_comm, P.conj_ad_comm, hConjEqA]
      simp [map_ofNat]⟩
    have := sub_mem (Submodule.mem_sup_left (T := conjugateMatrixSubspace (X.AdjointPairs J)) (Submodule.add_mem_sup m1 hMemInter))
      (Submodule.mem_sup_right hLiftMem9)
    unfold FirstAuxIndex
    convert this using 1
    abel
  · obtain ⟨a, b, S, rfl⟩ := mem_blockPart_iff.1 h
    have hProjectedMem : ∀ b S, X.el (0, 0, b, S) ∈ X.h → ∃ S', X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') ∈ X.h ∧
        X.el (0, 0, b, S) + X.el (0, 0, -(2⁻¹ * I) • (j * b - I • b), S') ∈ X.eigenSubmodule J ⊓ X.hNPos4 := by
      intro b S a
      obtain ⟨S', e⟩ := hAdCombination b S
      have m1 := hm (2 * I) _ a
      have rho_inv_mul_rho := hMemKernel _ a
      rw [e] at m1 rho_inv_mul_rho
      exact ⟨S', m1, rho_inv_mul_rho, add_mem (mem_blockPart_iff.2 ⟨a, _, _, rfl⟩) (mem_blockPart_iff.2 ⟨m1, _, _, rfl⟩)⟩
    obtain ⟨S1, m1, rho_inv_mul_rho⟩ := hProjectedMem b S a
    have base_ad_cube_mul_vec := X.hc _ m1
    have e0 := X.conj 0 0 (-(2⁻¹ * I) • (j * b - I • b)) S1
    rw [map_zero, conjMatrix_zero] at e0
    obtain ⟨WeightedMaximum, hLiftMem9, hSubMem9⟩ := hProjectedMem _ _ (e0 ▸ base_ad_cube_mul_vec)
    have e1 : j * conjMatrix (-(2⁻¹ * I) • (j * b - I • b)) - I • conjMatrix (-(2⁻¹ * I) • (j * b - I • b)) = 0 := by
      rw [conj_smul2, conj_sub, conjMatrix_mul, P.re, conj_smul2, conj_I, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, P.mul_mul_eq_neg]
      generalize starRingEnd ℂ _ = t
      linear_combination (norm := module) -((t * I_mul_I) • conjMatrix b)
    rw [e1, smul_zero] at hLiftMem9 hSubMem9
    rw [← e0] at hSubMem9
    have hMemInter : conjMatrix _ ∈ conjugateMatrixSubspace (X.eigenSubmodule J ⊓ X.hNPos4) := show conjMatrix (conjMatrix _) ∈ X.eigenSubmodule J ⊓ X.hNPos4 by rw [conjMatrix_conjMatrix]; exact hSubMem9
    have hConjElementMem : conjMatrix (X.el (0, 0, 0, WeightedMaximum)) ∈ X.ApproximateQuadraticFormPrinciple :=
      mem_cornerPart_iff.2 ⟨X.hc _ hLiftMem9, conjMatrix WeightedMaximum, by rw [X.conj, map_zero, conjMatrix_zero, conjMatrix_zero]⟩
    have := sub_mem (Submodule.mem_sup_left (T := conjugateMatrixSubspace (X.eigenSubmodule J ⊓ X.hNPos4)) (Submodule.add_mem_sup rho_inv_mul_rho hConjElementMem))
      (Submodule.mem_sup_right hMemInter)
    rw [conjMatrix_add, conjMatrix_conjMatrix] at this
    unfold SecondAuxIndex
    convert this using 1
    abel

theorem ComplexStructureData.split (P : X.ComplexStructureData J j x y) (hf : X.h ≤ X.FirstAuxIndex J) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ}
    {S : Matrix r r ℂ} (h : X.el (c, a, b, S) ∈ X.h) : ∃ z b1 S1 b2 WeightedMaximum, X.el (0, z, b1, S1) ∈ X.h ∧
      ad j z = -(2 * I) • z ∧ ad j (ad j (a - z)) - (2 * I) • ad j (a - z) = 0 ∧
      X.el (c, a - z, b2, WeightedMaximum) ∈ X.eigenSubmodule J := by
  obtain ⟨p, hp, q, hq, e⟩ := Submodule.mem_sup.1 (hf h)
  obtain ⟨hMemKernel, z, b1, S1, rfl, k1_2, -⟩ := P.weight_polynomial_matrix_bound hq
  have e1 : p = X.el (c, a - z, b - b1, S - S1) := by
    rw [eq_sub_of_add_eq e, ← map_sub]
    simp
  obtain ⟨k2, b2, WeightedMaximum, hLower8⟩ := P.exists_scaled_trace_projection (e1 ▸ hp)
  exact ⟨z, b1, S1, b2, WeightedMaximum, hMemKernel, k1_2, k2, hLower8⟩

theorem ComplexStructureData.norm (P : X.ComplexStructureData J j x y) (hf : X.h ≤ X.FirstAuxIndex J) {c : ℂ} {a : Matrix m m ℂ} {b : Matrix m r ℂ}
    {S : Matrix r r ℂ} (h : X.el (c, a, b, S) ∈ X.h) : ∃ b' S', X.el (0, ad j a, b', S') ∈ X.h := by
  obtain ⟨z, b1, S1, b2, WeightedMaximum, hMemKernel, k1_2, k2, hLower8⟩ := P.split hf h
  obtain ⟨z', hSplitCondition, ReducedBoundProperties, -, -, hSplitMem, l1, routing_lower_bound, -⟩ := P.split hf (X.conj _ _ _ _ ▸ X.hc _ hLower8.1)
  have hConjMem := X.hc _ hSplitMem
  have hEigen11 := congrArg conjMatrix l1
  have hEqZero4 := congrArg conjMatrix routing_lower_bound
  rw [X.conj, map_zero] at hConjMem
  simp only [conj_sub, conj_smul2, P.conj_ad_comm, conjMatrix_conjMatrix, conjMatrix_zero, map_neg, map_mul, conj_I, map_ofNat] at hEigen11 hEqZero4
  simp only [map_sub, hEigen11, k1_2, map_smul] at k2 hEqZero4
  have e : ad j a = (2 * I) • (conjMatrix z' - z) := sub_eq_zero.1 (eq_zero_of_smul_eq_zero (t := 4 * I) (by simp)
    (by linear_combination (norm := module) hEqZero4 - k2))
  refine ⟨(2 * I) • (conjMatrix hSplitCondition - b1), (2 * I) • (conjMatrix ReducedBoundProperties - S1), ?_⟩
  convert X.h.smul_mem (2 * I) (sub_mem hConjMem hMemKernel) using 1
  rw [e, ← map_sub, ← map_smul]
  simp

theorem ComplexStructureData.mem_hom_iff_intertwines (P : X.ComplexStructureData J j x y) (hf : X.h ≤ X.FirstAuxIndex J) {b : Matrix m r ℂ} {S : Matrix r r ℂ}
    (h : X.el (I, j, b, S) ∈ X.h) : J ∈ X.h := by
  obtain ⟨z, -, -, b2, WeightedMaximum, -, k1_2, k2, hLower8⟩ := P.split hf h
  have mul_mul_eq_neg : ad j j = 0 := sub_self _
  have z0 : z = 0 := eq_zero_of_ad_eigen (by
    simp only [map_sub, mul_mul_eq_neg, map_zero] at k2
    linear_combination (norm := module) -k2) k1_2
  rw [z0, sub_zero] at hLower8
  obtain ⟨f, rfl⟩ : ∃ f, b2 = x - f := ⟨x - b2, by abel⟩
  have e : X.el (0, 0, f, y - WeightedMaximum) = J - X.el (I, j, x - f, WeightedMaximum) := by
    rw [P.eq, ← map_sub]
    simp
  obtain ⟨f1, f2⟩ := P.mul_eq_and_form_eq_of_mem_eigen (b := f) (S := y - WeightedMaximum) (by
    have hAdSelfZero : ad J J = 0 := sub_self _
    rw [e]
    simp only [map_sub, hAdSelfZero, map_zero]
    linear_combination (norm := module) -(mem_baseKernel_iff.1 hLower8).2)
  have x1 := congrArg conjMatrix P.ev
  have hConjEq := congrArg conjMatrix f1
  simp only [conjMatrix_mul, P.re, conj_smul2, map_neg, conj_I] at x1 hConjEq
  have u1 := X.hb _ hLower8.1 _ (X.hb _ hLower8.1 _ (X.hc _ hLower8.1))
  rw [X.conj, P.re, X.monoElt _ _ _ _ _ _ _ _ P.sp P.sp, mul_mul_eq_neg, X.monoElt _ _ _ _ _ _ _ _ P.sp (zero_mem _)] at u1
  obtain ⟨ReducedBoundProperties, hScaledConjMem⟩ : ∃ ReducedBoundProperties, X.el (0, 0, (4 : ℂ) • conjMatrix f, ReducedBoundProperties) ∈ X.h := ⟨_, by
    convert u1 using 5
    · simp
    · simp only [conj_sub, conj_I, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, x1, hConjEq, f1, P.ev, Matrix.zero_mul]
      linear_combination (norm := module) (4 * I_mul_I) • conjMatrix f⟩
  obtain ⟨lastComponent, hElementMem⟩ : ∃ lastComponent, X.el (0, 0, f, lastComponent) ∈ X.h := ⟨(4 : ℂ)⁻¹ • conjMatrix ReducedBoundProperties, by
    convert X.h.smul_mem (4 : ℂ)⁻¹ (X.hc _ hScaledConjMem) using 1
    rw [X.conj, ← map_smul]
    simp [conj_smul2, conjMatrix_conjMatrix, conjMatrix_zero, smul_smul, map_ofNat]⟩
  have u4 := X.h.smul_mem (-(2⁻¹ * I)) (X.hb _ hLower8.1 _ hElementMem)
  rw [X.monoElt _ _ _ _ _ _ _ _ P.sp (zero_mem _), ← map_smul] at u4
  convert add_mem (add_mem hLower8.1 hElementMem) u4 using 1
  rw [P.eq, ← map_add, ← map_add]
  refine congrArg X.el (Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp [f1]) ?_)))
  show y = WeightedMaximum + lastComponent + -(2⁻¹ * I) • (X.scaledBoxBudget (x - f) f + (2 * (0 : ℂ)) • WeightedMaximum - (2 * I) • lastComponent)
  rw [map_sub, LinearMap.sub_apply, X.alt, f2]
  linear_combination (norm := module) I_mul_I • (y - WeightedMaximum - lastComponent)

theorem ComplexStructureData.composeLeft (P : X.ComplexStructureData J j x y) {J' : Matrix n n ℂ} {j' : Matrix m m ℂ} {x' : Matrix m r ℂ} {y' : Matrix r r ℂ}
    (P' : X.ComplexStructureData J' j' x' y') (hIndexJ : J' ∈ X.h) :
    finrank ℂ (X.eigenSubmodule J) + finrank ℂ (X.AdjointPairs J) ≤ finrank ℂ (X.eigenSubmodule J') + finrank ℂ (X.AdjointPairs J') ∧
    (finrank ℂ (X.eigenSubmodule J') + finrank ℂ (X.AdjointPairs J') ≤ finrank ℂ (X.eigenSubmodule J) + finrank ℂ (X.AdjointPairs J) → X.h ≤ X.FirstAuxIndex J) := by
  have a1 := Submodule.finrank_mono P.finrank_firstAuxIndex.1
  have a2 := Submodule.finrank_mono P.finrank_aux_eq.1
  have b1 := Submodule.finrank_mono (P'.le_aux_indices hIndexJ).1
  have b2 := Submodule.finrank_mono (P'.le_aux_indices hIndexJ).2
  have c1 := P.finrank_firstAuxIndex.2
  have c2 := P.finrank_aux_eq.2
  have d1 := P'.finrank_firstAuxIndex.2
  have d2 := P'.finrank_aux_eq.2
  exact ⟨by omega, fun h => (Submodule.eq_of_le_of_finrank_le P.finrank_firstAuxIndex.1 (by omega)).ge⟩

end HermitianLieData
end MixedShimura2.scaleFactor5
