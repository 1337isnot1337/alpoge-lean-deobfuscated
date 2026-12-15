/- Reading edition
Proves that a homogeneous integral form whose residue reduction lies in a reduced ideal
actually belongs to the integral ideal, under finite generation and compatibility
hypotheses.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness

set_option autoImplicit false
noncomputable section
open MvPolynomial Set IsLocalRing

namespace ProjectiveVarieties2.D.JacobianTransfer
variable {N : ℕ}

theorem map_homogeneousComponent3 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (m : ℕ) (f : Poly2 N A) : map φ (homogeneousComponent m f) = homogeneousComponent m (map φ f) :=
  MvPolynomial.ext _ _ fun α => by rw [coeff_map, coeff_homogeneousComponent, coeff_homogeneousComponent, coeff_map, apply_ite φ, map_zero]

theorem exists_coeff_C_dvd {A : Type} [CommRing A] [IsDomain A] [ValuationRing A] {f : Poly2 N A} (n : f ≠ 0) : ∃ α, f.coeff α ≠ 0 ∧ C (f.coeff α) ∣ f := by
  have : ∀ s : Finset (Fin N →₀ ℕ), ∃ α, ∀ β ∈ s, f.coeff α ∣ f.coeff β := fun s => by
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, by simp⟩
    | cons a s _ ih =>
      obtain ⟨α, h⟩ := ih
      rcases ValuationRing.dvd_total (f.coeff α) (f.coeff a) with q | q
      exacts [⟨α, (Finset.forall_mem_cons _ _).2 ⟨q, h⟩⟩, ⟨a, (Finset.forall_mem_cons _ _).2 ⟨dvd_rfl, fun β m => q.trans (h β m)⟩⟩]
  obtain ⟨α, h⟩ := this f.support
  have d : C (f.coeff α) ∣ f := (C_dvd_iff_dvd_coeff _ _).2 fun β => by
    by_cases m : β ∈ f.support
    exacts [h β m, notMem_support_iff.1 m ▸ dvd_zero _]
  exact ⟨α, fun z => n (by rwa [z, map_zero, zero_dvd_iff] at d), d⟩

theorem mem_of_residue_mem_reduction {K : Type} [Field K] {O : ValuationSubring K} {I : Ideal (Poly2 N K)} {H : Ideal (Poly2 N O)} {m : ℕ} {V : Submodule O (Poly2 N O)} (fg : V.FG)
    (hV : ∀ f, f ∈ V ↔ map O.subtype f ∈ I ∧ f.IsHomogeneous m) (le : ∀ f ∈ H, map O.subtype f ∈ I ∧ homogeneousComponent m f ∈ H)
    (hI : ∀ f ∈ I, homogeneousComponent m f ∈ I) (h : ∀ f ∈ V, map (residue O) f ∈ H.map (map (residue O))) : ∀ f ∈ V, f ∈ H := by
  have sf : ∀ f ∈ V, homogeneousComponent m f = f := fun f q => (homogeneousComponent_of_mem ((hV f).1 q).2).trans (ite_eq_left rfl)
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (N := H.restrictScalars O) fg (maximalIdeal_le_jacobson ⊥) fun f q => ?_
  obtain ⟨g, a, b⟩ := (Ideal.mem_map_iff_of_surjective _ (map_surjective _ residue_surjective)).1 (h f q)
  have v : f - homogeneousComponent m g ∈ V := sub_mem q ((hV _).2 ⟨(le _ (le g a).2).1, homogeneousComponent_isHomogeneous m g⟩)
  have z : map (residue O) (f - homogeneousComponent m g) = 0 := by rw [map_sub, map_homogeneousComponent3, b, ← map_homogeneousComponent3, sf f q, sub_self]
  refine Submodule.mem_sup.2 ⟨_, (le g a).2, f - homogeneousComponent m g, ?_, add_sub_cancel _ _⟩
  generalize f - homogeneousComponent m g = r at v z
  by_cases hrZero : r = 0
  · rw [hrZero]
    exact zero_mem _
  obtain ⟨α, c0, s, e⟩ := exists_coeff_C_dvd hrZero
  have c1 : r.coeff α ∈ maximalIdeal O := (residue_eq_zero_iff _).1 (by rw [← coeff_map, z]; rfl)
  generalize r.coeff α = c at c0 c1 e
  rw [← sf r v, e, ← smul_eq_C_mul, map_smul]
  refine Submodule.smul_mem_smul c1 ((hV _).2 ⟨?_, homogeneousComponent_isHomogeneous m s⟩)
  have := I.mul_mem_left (C (c : K)⁻¹) ((hV r).1 v).1
  rw [e, map_mul, map_C, ← mul_assoc, ← map_mul, show (c : K)⁻¹ * O.subtype c = 1 from inv_mul_cancel₀ fun q => c0 (Subtype.ext q), map_one, one_mul] at this
  rw [map_homogeneousComponent3]
  exact hI _ this
end ProjectiveVarieties2.D.JacobianTransfer
