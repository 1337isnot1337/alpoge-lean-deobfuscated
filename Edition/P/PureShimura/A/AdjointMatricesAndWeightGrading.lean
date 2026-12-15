/- Reading edition
Expresses adjoint matrices through integer structure constants, defines matrices graded by
weight differences and their cocharacter filtration, and shows near identity automorphisms
agree with an adjoint matrix modulo higher filtration.
-/

import P.PureShimura.C.ChevalleyGroupStructureStatements
import P.PureShimura.S.StructureConstantAdjointAlgebra
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]

theorem coeff_operator_eigen_eq (i : Fin n) : ad H.L R (Pi.single i 1) = (H.L.c i).map (Int.cast : ℤ → R) := by simp [ad, Pi.single_apply]
theorem ad_mulVec_eq_conj (y : Vec2 n R) : ad H.L R y = ∑ i, y i • ad H.L R (Pi.single i 1) := by simp only [coeff_operator_eigen_eq]; rfl
theorem homogeneous_trans {g : SquareMatrix n R} (h : ∀ i, g * ad H.L R (Pi.single i 1) = ad H.L R (g *ᵥ Pi.single i 1) * g) : harm H.L g := fun y => by
  conv_rhs => rw [pi_eq_sum_univ' y, mulVec_sum, ad_sum, Finset.sum_mul]
  rw [ad_mulVec_eq_conj, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, ad_smul, mul_smul_comm, smul_mul_assoc, h]
variable (H R) in
structure TaggedIndex : Prop where
  two : IsUnit (2 : R)
  three : IsUnit (3 : R)
  killingMatrix2 : IsUnit (killingMatrix2 H.L R).det
  ResidueVector : ∀ i, H.wt i ≠ 0 → ad H.L R (Pi.single i 1) ^ 3 = 0
theorem TaggedIndex.inj (γ : TaggedIndex H R) {y : Vec2 n R} (h : ad H.L R y = 0) : y = 0 :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.killingMatrix2) (funext fun i => by
    rw [mulVec_zero, ← single_one_dotProduct i (_ *ᵥ _), killing_eq_trace_ad_mul, h, mul_zero, trace_zero]; rfl)
theorem TaggedIndex.tripleUltrafilter (γ : TaggedIndex H R) {δ : SquareMatrix n R} (d : ∀ i, ad H.L R (δ *ᵥ Pi.single i 1) = δ * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * δ) :
    ∃ y, δ = ad H.L R y := by
  obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 γ.killingMatrix2) fun j => (ad H.L R (Pi.single j 1) * δ).trace
  have h1 : ∀ w, (ad H.L R w * (δ - ad H.L R y)).trace = 0 := fun w => by
    rw [mul_sub, trace_sub, ← killing_eq_trace_ad_mul, hy, ad_mulVec_eq_conj, Finset.sum_mul, trace_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  refine ⟨y, sub_eq_zero.1 (Matrix.ext fun a i => ?_)⟩
  have : (δ - ad H.L R y) *ᵥ Pi.single i 1 = 0 :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.killingMatrix2) (funext fun j => by
      have := h1 (ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1)
      rw [ad_bracket_eq_commutator, sub_mul, trace_sub, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, ← trace_sub, ← mul_sub] at this
      rw [mulVec_zero, ← single_one_dotProduct j (_ *ᵥ _), killing_eq_trace_ad_mul, sub_mulVec, ad_sub, d, ad_bracket_eq_commutator, Pi.zero_apply, ← this]
      congr 2; noncomm_ring)
  simpa using congrFun this a

theorem TaggedIndex.root_mul_root (γ : TaggedIndex H R) {i} (hi : H.wt i ≠ 0) (a b : R) : x H i a * x H i b = x H i (a + b) := by
  have h := Ring.mul_inverse_cancel _ γ.two
  have c := γ.ResidueVector i hi
  have hAdPowZero : ad H.L R (Pi.single i 1) ^ 4 = 0 := by rw [pow_succ, c, zero_mul]
  simp only [x, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← pow_two, ← pow_succ, ← pow_succ', ← pow_mul]
  norm_num only
  rw [c, hAdPowZero]
  match_scalars <;> first | ring1 | linear_combination (-a * b) * h
theorem rootElt_zero (i) : x H i (0 : R) = 1 := by simp [x]
theorem TaggedIndex.rootElt_preserves_bracket (γ : TaggedIndex H R) {i} (hi : H.wt i ≠ 0) (a : R) : harm H.L (x H i a) := fun y => by
  have h := Ring.mul_inverse_cancel _ γ.two
  have c := γ.ResidueVector i hi
  have c1 := congrArg (fun M => ad H.L R (M *ᵥ y)) c
  simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, ad_bracket_eq_commutator, zero_mulVec, ad_zero] at c c1
  simp only [x, add_mulVec, smul_mulVec, one_mulVec, pow_two (ad H.L R (Pi.single i 1)), ← mulVec_mulVec, ad_add, ad_smul, ad_bracket_eq_commutator]
  generalize ad H.L R (Pi.single i 1) = D at *
  generalize ad H.L R y = Y at *
  have c0 : ∀ M, D * (D * (D * M)) = 0 := fun M => by rw [← mul_assoc, ← mul_assoc, c, zero_mul]
  rw [mul_assoc] at c
  have c2 : D * (D * (Y * D)) = D * (Y * (D * D)) := γ.three.smul_left_cancel.1 (by
    simp only [mul_sub, sub_mul, mul_assoc, c, c0, mul_zero] at c1
    linear_combination (norm := module) -c1)
  have hDZero : D * (D * (Y * (D * D))) = 0 := by rw [← c2, c0]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, c, c0, c2, hDZero,
    mul_zero]
  match_scalars <;> first | ring1 | linear_combination (a ^ 2) * h | linear_combination (-a ^ 2) * h

variable (H R) in
def TaggedSlotIndex (S : Set (Fin l → ℤ)) : Submodule R (SquareMatrix n R) where
  carrier := {M | ∀ i j, H.wt i - H.wt j ∉ S → M i j = 0}
  add_mem' := fun a b i j h => by rw [Matrix.add_apply, a i j h, b i j h, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ a i j h => by rw [Matrix.smul_apply, a i j h, smul_zero]
variable {S S' S'' : Set (Fin l → ℤ)} {M M' g : SquareMatrix n R}
theorem mem_of_subset2 (h : M ∈ TaggedSlotIndex H R S) (k : ∀ v ∈ S, v ∈ S') : M ∈ TaggedSlotIndex H R S' := fun i j a => h i j fun b => a (k _ b)
theorem mul_mem_graded_of_add_mem (h : M ∈ TaggedSlotIndex H R S) (h' : M' ∈ TaggedSlotIndex H R S') (k : ∀ v ∈ S, ∀ w ∈ S', v + w ∈ S'') : M * M' ∈ TaggedSlotIndex H R S'' :=
  fun i j a => Matrix.mul_apply.trans <| Finset.sum_eq_zero fun m _ => by
    by_cases b : H.wt i - H.wt m ∈ S
    · rw [h' m j fun c => a (sub_add_sub_cancel (H.wt i) _ _ ▸ k _ b _ c), mul_zero]
    · rw [h i m b, zero_mul]
theorem ad_single_mem_graded {i} (h : H.wt i ∈ S) : ad H.L R (Pi.single i 1) ∈ TaggedSlotIndex H R S := fun a b c => by
  rw [coeff_operator_eigen_eq, map_apply, show H.L.c i a b = 0 from by_contra fun e => c (by rwa [H.inducedMap _ _ _ e, add_sub_cancel_right]),
    Int.cast_zero]
theorem ad_mem_graded_of_support {y : Vec2 n R} (h : ∀ i, H.wt i ∉ S → y i = 0) : ad H.L R y ∈ TaggedSlotIndex H R S := ad_mulVec_eq_conj y ▸ sum_mem fun i _ => by
  by_cases b : H.wt i ∈ S
  · exact Submodule.smul_mem _ _ (ad_single_mem_graded b)
  · rw [h i b, zero_smul]; exact zero_mem _
theorem eq_zero_of_mem_disjoint (h : M ∈ TaggedSlotIndex H R S) (h' : M ∈ TaggedSlotIndex H R S') (k : ∀ v ∈ S, v ∉ S') : M = 0 := Matrix.ext fun i j =>
  (em _).elim (fun a => h' i j (k _ a)) (h i j)
theorem TaggedIndex.apply_eq_zero_of_ad_mem (γ : TaggedIndex H R) {y : Vec2 n R} (h : ad H.L R y ∈ TaggedSlotIndex H R S) {i} (hi : H.wt i ∉ S) : y i = 0 := by
  classical
  have := γ.inj (y := y - fun i => if H.wt i ∈ S then y i else 0) (eq_zero_of_mem_disjoint (S := S) (S' := Sᶜ)
    (ad_sub y _ ▸ sub_mem h (ad_mem_graded_of_support fun i a => if_neg a)) (ad_mem_graded_of_support fun i a => by simp [not_not.1 a]) fun _ => not_not.2)
  simpa [hi] using congrFun this i

def affineLineGrading (S : Set (Fin l → ℤ)) (ν : Fin l → ℤ) (k : ℕ) : Set (Fin l → ℤ) := {v | v ∈ S ∧ (k : ℤ) < v ⬝ᵥ ν}
variable {ν : Fin l → ℤ} {k : ℕ}
theorem exists_ad_approx_of_automorphism (γ : TaggedIndex H R) (h : harm H.L (1 + M)) (hM : M ∈ TaggedSlotIndex H R (affineLineGrading S ν k)) :
    ∃ y, ad H.L R y ∈ TaggedSlotIndex H R (affineLineGrading S ν k) ∧ M - ad H.L R y ∈ TaggedSlotIndex H R (affineLineGrading S ν (k + 1)) := by
  obtain ⟨D, Q, rfl, d0, d1, q⟩ : ∃ D Q, M = D + Q ∧ D ∈ TaggedSlotIndex H R (affineLineGrading S ν k) ∧ D ∈ TaggedSlotIndex H R {v | v ⬝ᵥ ν = k + 1} ∧
      Q ∈ TaggedSlotIndex H R (affineLineGrading S ν (k + 1)) :=
    ⟨of fun i j => if (H.wt i - H.wt j) ⬝ᵥ ν = k + 1 then M i j else 0,
      of fun i j => if (H.wt i - H.wt j) ⬝ᵥ ν = k + 1 then 0 else M i j, by ext i j; simp only [Matrix.add_apply, of_apply]; split_ifs <;> simp,
      fun i j a => by simp [hM i j a], fun i j a => if_neg a, fun i j a => by
        rw [of_apply]; split_ifs with b
        exacts [rfl, hM i j fun c => a ⟨c.1, by have := c.2; push_cast; omega⟩]⟩
  obtain ⟨y, rfl⟩ := γ.tripleUltrafilter (δ := D) fun i => sub_eq_zero.1 (by
    have e := ad_single_mem_graded (H := H) (R := R) (S := {H.wt i}) rfl
    have col : ∀ {P : SquareMatrix n R} {T : Set (Fin l → ℤ)}, P ∈ TaggedSlotIndex H R T → ad H.L R (P *ᵥ Pi.single i 1) ∈ TaggedSlotIndex H R {v | v - H.wt i ∈ T} :=
      fun p => ad_mem_graded_of_support fun j a => by simpa using p j i a
    refine eq_zero_of_mem_disjoint (S := {v | (v - H.wt i) ⬝ᵥ ν = k + 1}) (S' := {v | (k + 1 : ℤ) < (v - H.wt i) ⬝ᵥ ν})
      (sub_mem (col d1) (sub_mem (mul_mem_graded_of_add_mem d1 e ?_) (mul_mem_graded_of_add_mem e d1 ?_))) ?_ fun v a b => (a.symm.trans_gt b).false
    · rintro v a _ rfl; simpa using a
    · rintro _ rfl v a; simpa using a
    have := h (Pi.single i 1)
    rw [show ad H.L R (D *ᵥ Pi.single i 1) - (D * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * D) = Q * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * Q -
        ad H.L R (Q *ᵥ Pi.single i 1) - ad H.L R ((D + Q) *ᵥ Pi.single i 1) * (D + Q) by
      simp only [add_mulVec, one_mulVec, ad_add, mul_add, add_mul, mul_one, one_mul] at this ⊢
      linear_combination (norm := abel1) -this]
    refine sub_mem (sub_mem (sub_mem (mul_mem_graded_of_add_mem q e ?_) (mul_mem_graded_of_add_mem e q ?_)) (mem_of_subset2 (col q) fun v a => a.2)) (mul_mem_graded_of_add_mem (col hM) hM ?_)
    · rintro v a _ rfl; simpa using a.2
    · rintro _ rfl v a; simpa using a.2
    · intro v a w b
      have := a.2; have := b.2
      simp only [Set.mem_setOf_eq, sub_dotProduct, add_dotProduct] at *
      omega)
  exact ⟨y, d0, by rwa [add_sub_cancel_left]⟩

end PureShimura2.FiniteGrowthAlgebra
