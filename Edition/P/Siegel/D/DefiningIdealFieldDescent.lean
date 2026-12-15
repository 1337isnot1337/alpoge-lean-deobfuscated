/- Reading edition
Expands complex polynomial coefficients in a basis over a subfield to show the ideal of
relations at a point descends to that subfield, giving primality, homogeneous generation
and an algebraic independence criterion.
-/

import Mathlib
import P.Siegel.A.AbstractAtypicalIntersectionFramework
set_option autoImplicit false

namespace Siegel2.F

open MvPolynomial

section AuxiliaryLemmas6

variable {κ ι : Type} {K : Subfield ℂ} (b : Module.Basis ι K ℂ)

private noncomputable def coordPoly4 (i : ι) (Q : MvPolynomial κ ℂ) : MvPolynomial κ K :=
  ∑ m ∈ Q.support, monomial m (b.coord i (Q.coeff m))

private theorem coeff_coordinateSubstitution (i : ι) (Q : MvPolynomial κ ℂ) (m : κ →₀ ℕ) :
    (coordPoly4 b i Q).coeff m = b.coord i (Q.coeff m) := by
  classical
  rw [coordPoly4, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> simp [h]

private theorem coordPoly_add (i : ι) (Q Q' : MvPolynomial κ ℂ) :
    coordPoly4 b i (Q + Q') = coordPoly4 b i Q + coordPoly4 b i Q' := by
  refine MvPolynomial.ext _ _ fun m => ?_
  simp [coeff_coordinateSubstitution]

private theorem coordinateSubstitution_monomial (i : ι) (u : κ →₀ ℕ) (z : ℂ) :
    coordPoly4 b i (monomial u z : MvPolynomial κ ℂ) = monomial u (b.coord i z) := by
  classical
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_coordinateSubstitution, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

private theorem coordinateSubstitution_mul_map (i : ι) (a : MvPolynomial κ ℂ) (P : MvPolynomial κ K) :
    coordPoly4 b i (a * map (algebraMap K ℂ) P) = coordPoly4 b i a * P := by
  induction P using MvPolynomial.induction_on' with
  | monomial v k =>
    classical
    refine MvPolynomial.ext _ _ fun m => ?_
    simp only [map_monomial, coeff_coordinateSubstitution, coeff_mul_monomial']
    split_ifs
    · rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    · simp
  | add p q hp hq => rw [map_add, mul_add, coordPoly_add, hp, hq, mul_add]

private theorem eval_coordinateSubstitution (i : ι) (p : κ → K) (Q : MvPolynomial κ ℂ) :
    eval p (coordPoly4 b i Q) = b.coord i (eval (fun c => (p c : ℂ)) Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial u z =>
    have hu : (u.prod fun c e => (p c : ℂ) ^ e) = algebraMap K ℂ (u.prod fun c e => p c ^ e) := by
      simp only [Finsupp.prod, map_prod, map_pow]
      rfl
    rw [coordinateSubstitution_monomial, eval_monomial, eval_monomial, hu, mul_comm z, ← Algebra.smul_def, map_smul,
      smul_eq_mul, mul_comm]
  | add Q Q' h h' => rw [coordPoly_add, map_add, map_add, h, h', map_add]

private theorem eq_sum_basis_coordinateSubstitution (Q : MvPolynomial κ ℂ) :
    ∃ s : Finset ι, Q = ∑ i ∈ s, b i • map (algebraMap K ℂ) (coordPoly4 b i Q) := by
  classical
  refine ⟨Q.support.biUnion fun m => (b.repr (Q.coeff m)).support, MvPolynomial.ext _ _ fun m => ?_⟩
  rw [coeff_sum]
  simp only [coeff_smul, coeff_map, coeff_coordinateSubstitution, Module.Basis.coord_apply, smul_eq_mul]
  by_cases hm : m ∈ Q.support
  · conv_lhs => rw [← b.linearCombination_repr (Q.coeff m), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun m => (b.repr (Q.coeff m)).support) hm)
      (fun i a => a • b i) fun i _ => zero_smul _ _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_comm]
  · rw [notMem_support_iff.mp hm]
    simp

private theorem coordinateSubstitution_rename {σ : Type} (i : ι) (j : σ → κ) (R : MvPolynomial σ ℂ) :
    coordPoly4 b i (rename j R) = rename j (coordPoly4 b i R) := by
  induction R using MvPolynomial.induction_on' with
  | monomial u z => rw [rename_monomial, coordinateSubstitution_monomial, coordinateSubstitution_monomial, rename_monomial]
  | add R R' h h' => rw [map_add, coordPoly_add, coordPoly_add, h, h', map_add]

end AuxiliaryLemmas6

section Relations

variable {κ : Type} {K : Subfield ℂ} {x : κ → ℂ}

private theorem map_mem_definingIdeal {P : MvPolynomial κ K} (h : aeval x P = 0) :
    map (algebraMap K ℂ) P ∈ definingIdealOver K x := by
  refine Ideal.subset_span ⟨fun m => ?_, ?_⟩
  · rw [coeff_map]
    exact SetLike.coe_mem _
  · rw [eval_map, ← aeval_def]
    exact h

private theorem exists_descent_of_coeff_mem {P : MvPolynomial κ ℂ} (hP : (∀ m, P.coeff m ∈ K) ∧ eval x P = 0) :
    ∃ P' : MvPolynomial κ K, aeval x P' = 0 ∧ map (algebraMap K ℂ) P' = P := by
  obtain ⟨P', hP'⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap K ℂ)).mpr fun c hc => by
    obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.mp hc
    exact ⟨⟨_, hP.1 n⟩, rfl⟩
  refine ⟨P', ?_, hP'⟩
  rw [aeval_def, ← eval_map, hP']
  exact hP.2

private theorem aeval_coordinateSubstitution_eq_zero {ι : Type} (b : Module.Basis ι K ℂ) {Q : MvPolynomial κ ℂ}
    (hQ : Q ∈ definingIdealOver K x) (i : ι) : aeval x (coordPoly4 b i Q) = 0 := by
  have key : ∀ a : MvPolynomial κ ℂ, aeval x (coordPoly4 b i (a * Q)) = 0 := by
    induction hQ using Submodule.span_induction with
    | mem P hP =>
      intro a
      obtain ⟨P', hP', rfl⟩ := exists_descent_of_coeff_mem hP
      rw [coordinateSubstitution_mul_map, map_mul, hP', mul_zero]
    | zero => intro a; simp [coordPoly4]
    | add q q' _ _ hq hq' => intro a; rw [mul_add, coordPoly_add, map_add, hq, hq', add_zero]
    | smul c q _ hq => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hq _
  simpa using key 1

private theorem eval_zero_of_specialization {Q : MvPolynomial κ ℂ} (hQ : Q ∈ definingIdealOver K x) (p : κ → K)
    (hp : ∀ P : MvPolynomial κ K, aeval x P = 0 → eval p P = 0) : eval (fun c => (p c : ℂ)) Q = 0 := by
  have hle : definingIdealOver K x ≤ RingHom.ker (eval fun c => (p c : ℂ)) := by
    refine Ideal.span_le.mpr fun P hP => ?_
    obtain ⟨P', hP', rfl⟩ := exists_descent_of_coeff_mem hP
    have he : eval (fun c => (p c : ℂ)) (map (algebraMap K ℂ) P') = algebraMap K ℂ (eval p P') := by
      rw [eval_map, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
      rfl
    rw [SetLike.mem_coe, RingHom.mem_ker, he, hp P' hP', map_zero]
  exact hle hQ

end Relations

end Siegel2.F

open Siegel2.F MvPolynomial in
theorem Siegel2.F.defining_ideal_field_descent : Siegel2.F.hMulBound6 := by
  intro κ _ K x
  let b := Module.Basis.ofVectorSpace K ℂ
  refine ⟨fun hK => ?_, fun Q hQ k hk => ?_, fun r j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · haveI := hK
    let I : Ideal (MvPolynomial κ K) := RingHom.ker (aeval x : MvPolynomial κ K →ₐ[K] ℂ)
    haveI hI : I.IsPrime := RingHom.ker_isPrime _
    have hVanishImpMem : ∀ P : MvPolynomial κ K, (∀ p ∈ zeroLocus K I, eval p P = 0) → P ∈ I := by
      intro P hP
      rw [← IsPrime.vanishingIdeal_zeroLocus (K := K) I, mem_vanishingIdeal_iff]
      intro p hp
      simpa using hP p hp
    have hVanishOnLocus : ∀ p ∈ zeroLocus K I, ∀ P : MvPolynomial κ K, aeval x P = 0 → eval p P = 0 :=
      fun p hp P hP => by simpa using mem_zeroLocus_iff.mp hp P (RingHom.mem_ker.mpr hP)
    refine Ideal.isPrime_iff.mpr ⟨fun htop => ?_, fun {F G} hFG => ?_⟩
    · have h1 : (1 : MvPolynomial κ ℂ) ∈ definingIdealOver K x := htop ▸ Submodule.mem_top
      have hle : definingIdealOver K x ≤ RingHom.ker (eval x) := Ideal.span_le.mpr fun P hP => hP.2
      simpa using hle h1
    · have key : ∀ i l, coordPoly4 b i F * coordPoly4 b l G ∈ I := fun i l => hVanishImpMem _ fun p hp => by
        have h0 := eval_zero_of_specialization hFG p (hVanishOnLocus p hp)
        rw [map_mul] at h0 ⊢
        rw [eval_coordinateSubstitution, eval_coordinateSubstitution]
        rcases mul_eq_zero.mp h0 with h | h <;> simp [h]
      by_cases hF : ∀ i, coordPoly4 b i F ∈ I
      · left
        obtain ⟨s, hs⟩ := eq_sum_basis_coordinateSubstitution b F
        rw [hs]
        exact Ideal.sum_mem _ fun i _ =>
          Submodule.smul_of_tower_mem _ _ (map_mem_definingIdeal (RingHom.mem_ker.mp (hF i)))
      · right
        push_neg at hF
        obtain ⟨i, hi⟩ := hF
        obtain ⟨s, hs⟩ := eq_sum_basis_coordinateSubstitution b G
        rw [hs]
        exact Ideal.sum_mem _ fun l _ => Submodule.smul_of_tower_mem _ _
          (map_mem_definingIdeal (RingHom.mem_ker.mp ((hI.mem_or_mem (key i l)).resolve_left hi)))
  · obtain ⟨s, hs⟩ := eq_sum_basis_coordinateSubstitution b Q
    rw [hs]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨?_, ?_, ?_⟩)
    · refine IsHomogeneous.map (fun {d} hd => hk fun h0 => hd ?_) _
      rw [coeff_coordinateSubstitution, h0, map_zero]
    · intro m
      rw [coeff_map]
      exact SetLike.coe_mem _
    · rw [eval_map, ← aeval_def]
      exact aeval_coordinateSubstitution_eq_zero b hQ i
  · rw [AlgebraicIndependent, injective_iff_map_eq_zero]
    intro R hR
    have hmem := h (map (algebraMap K ℂ) R) (by
      rw [← map_rename]
      exact map_mem_definingIdeal (by rwa [aeval_rename]))
    exact map_injective _ (algebraMap K ℂ).injective (by rw [hmem, map_zero])
  · intro R hR
    obtain ⟨s, hs⟩ := eq_sum_basis_coordinateSubstitution b R
    have h0 : ∀ i, coordPoly4 b i R = 0 := fun i => by
      have := aeval_coordinateSubstitution_eq_zero b hR i
      rw [coordinateSubstitution_rename, aeval_rename] at this
      exact (injective_iff_map_eq_zero _).mp h _ this
    rw [hs]
    simp [h0]
