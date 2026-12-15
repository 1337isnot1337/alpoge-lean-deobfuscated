/- Reading edition
Shows that polynomial evaluation commutes with specialization and uses tangent uniqueness
to identify the specialized tangent entries with the target tangent entries.
-/

module
public import P.Arithmetic.F.FieldForwardStepCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

namespace TangentSpecialization

theorem val_eq_phi_of_mem15 {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [RationalPoint2.val, h]

theorem map_aeval_int {ι A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (y : ι → A)
    (p : MvPolynomial ι ℤ) : f (aeval y p) = aeval (f ∘ y) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem aeval_mem_and_val_eq2 {K F ι : Type} [Field K] [Field F] (z : RationalPoint2 K F) (x' : ι → K) (x : ι → F)
    (hx : ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) (p : MvPolynomial ι ℤ) :
    aeval x' p ∈ z.A ∧ z.val (aeval x' p) = aeval x p := by
  set y : ι → z.A := fun l => ⟨x' l, (hx l).1⟩
  have hy : aeval x' p = ((aeval y p : z.A) : K) := by
    rw [← z.A.coe_subtype, map_aeval_int]
    rfl
  have hφ : z.φ ∘ y = x := by
    funext l
    rw [← (hx l).2, val_eq_phi_of_mem15 z (hx l).1]
    rfl
  refine ⟨hy ▸ (aeval y p).2, ?_⟩
  rw [val_eq_phi_of_mem15 z (hy ▸ (aeval y p).2)]
  simp only [hy, Subtype.coe_eta, map_aeval_int, hφ]

theorem val_ite_one_zero {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F) (c : Prop) [Decidable c] :
    z.val (if c then 1 else 0) = if c then 1 else 0 := by
  split_ifs
  · rw [val_eq_phi_of_mem15 z z.A.one_mem]
    exact z.φ.map_one
  · rw [val_eq_phi_of_mem15 z z.A.zero_mem]
    exact z.φ.map_zero

end TangentSpecialization

open TangentSpecialization in
theorem tangent_specialization_of_uniqueness : TangentSpecializationOfUniqueness := by
  intro hU σ ν K F _ _ _ _ _ _ ρ z x' v' x v hv' hWitness hx hA s l
  have hT : IsTangentData ρ x (fun s l => z.val (v' s l)) := by
    refine ⟨hWitness.1, hWitness.2.1, fun s t => ?_, fun s i => ?_⟩
    · simp only [hv'.2.2.1 s t, val_ite_one_zero]
    · have hm : ∀ l, v' s l * aeval x' (pderiv l (ρ i)) ∈ z.A := fun l =>
        z.A.mul_mem (hA s l) (aeval_mem_and_val_eq2 z x' x hx _).1
      have hsum := hv'.2.2.2 s i
      have h0 : z.val (∑ l, v' s l * aeval x' (pderiv l (ρ i))) = 0 := by
        rw [hsum, val_eq_phi_of_mem15 z z.A.zero_mem]
        exact z.φ.map_zero
      rw [← h0, val_eq_phi_of_mem15 z (z.A.sum_mem fun l _ => hm l)]
      have hs : (⟨∑ l, v' s l * aeval x' (pderiv l (ρ i)), z.A.sum_mem fun l _ => hm l⟩ : z.A) =
          ∑ l, (⟨v' s l, hA s l⟩ : z.A) * ⟨_, (aeval_mem_and_val_eq2 z x' x hx (pderiv l (ρ i))).1⟩ := by
        ext
        simp
      rw [hs, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, ← val_eq_phi_of_mem15 z (hA s l), ← val_eq_phi_of_mem15 z, (aeval_mem_and_val_eq2 z x' x hx _).2]
  exact (congrFun (congrFun (hU σ ν F ρ x v _ hWitness hT) s) l).symm

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Field.ForwardStep
