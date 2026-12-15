/- Reading edition
Defines a residue map extended by zero and compatibility of residue embeddings, then shows
that reducing an integral lift of a general point yields a point in general position for
the reduced system.
-/

import Mathlib
import P.AdditionalResults.P.PrimeNonDivisibilityOfProduct

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial ArithmeticBackground
noncomputable section

open Classical in
def residueOrZero4 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) (a : Ω) : IsLocalRing.ResidueField W :=
  if h : a ∈ W then IsLocalRing.residue W ⟨a, h⟩ else 0

def IsCompatibleResidueMap {Ω : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar) (W : ValuationSubring Ω) {Ω' : Type}
    [Field Ω'] [Algebra (ResidueField6 V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω') : Prop :=
  ∀ a : Qbar, a ∈ V → algebraMap Qbar Ω a ∈ W ∧ φ (residueOrZero4 W (algebraMap Qbar Ω a)) = algebraMap (ResidueField6 V) Ω' (residueOf V a)

def IsIntegralSpecialization (S : Scheme2 Qbar) {Ω : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar) (W : ValuationSubring Ω)
    (u : S.ι → Ω) : Prop :=
  (∀ i, u i ∈ W) ∧ ∀ P : MvPolynomial S.ι Qbar, (∀ m, P.coeff m ∈ V) → (W.valuation (aeval u P) < 1 ↔ reducePoly V P ∈ reducedDefiningIdeal S V)

theorem residue_or_zero_of_mem2 {Ω : Type} [Field Ω] (W : ValuationSubring Ω) {a : Ω} (h : a ∈ W) :
    residueOrZero4 W a = IsLocalRing.residue W ⟨a, h⟩ := by
  simp [residueOrZero4, h]

theorem residue_aeval_eq_aeval_reduced {σ Ω : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar) (W : ValuationSubring Ω) {Ω' : Type}
    [Field Ω'] [Algebra (ResidueField6 V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω') (hφ : IsCompatibleResidueMap V W φ) (u : σ → Ω)
    (hu : ∀ i, u i ∈ W) (P : MvPolynomial σ Qbar) (hP : ∀ m, P.coeff m ∈ V) :
    φ (residueOrZero4 W (aeval u P)) = aeval (fun i => φ (residueOrZero4 W (u i))) (reducePoly V P) := by
  classical
  have hc : ∀ m, algebraMap Qbar Ω (P.coeff m) ∈ W := fun m => (hφ _ (hP m)).1
  let x : W := ∑ m ∈ P.support,
    (⟨algebraMap Qbar Ω (P.coeff m), hc m⟩ : W) * ∏ i ∈ m.support, (⟨u i, hu i⟩ : W) ^ m i
  have hx : (x : Ω) = aeval u P := by
    rw [aeval_def, eval₂_eq]
    rw [← W.subtype_apply x, map_sum]
    simp only [W.subtype_apply, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
  have hres : residueOrZero4 W (aeval u P) = IsLocalRing.residue W x := by
    rw [← hx]
    exact residue_or_zero_of_mem2 W x.2
  rw [hres, reducePoly, map_sum]
  simp only [map_sum, map_mul, map_prod, map_pow, aeval_monomial, Finsupp.prod]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← residue_or_zero_of_mem2 W (hc m), (hφ _ (hP m)).2]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [residue_or_zero_of_mem2 W (hu i)]

theorem coeff_reduce_poly_eq_residue {σ : Type} (V : ValuationSubring Qbar) (P : MvPolynomial σ Qbar)
    (m : σ →₀ ℕ) : (reducePoly V P).coeff m = residueOf V (P.coeff m) := by
  classical
  simp only [reducePoly, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [notMem_support_iff.mp hm]
    simp only [residueOf, V.zero_mem, ↓reduceDIte]
    exact (map_zero (IsLocalRing.residue V)).symm

theorem exists_integral_lift_of_reduced {σ : Type} (V : ValuationSubring Qbar) (Q : MvPolynomial σ (ResidueField6 V)) :
    ∃ P : MvPolynomial σ Qbar, (∀ m, P.coeff m ∈ V) ∧ reducePoly V P = Q := by
  obtain ⟨P₀, hP₀⟩ := map_surjective (IsLocalRing.residue V) IsLocalRing.residue_surjective Q
  refine ⟨map V.subtype P₀, fun m => ?_, ?_⟩
  · rw [coeff_map]
    exact (P₀.coeff m).2
  · ext m
    rw [coeff_reduce_poly_eq_residue, coeff_map, ← hP₀, coeff_map]
    simp only [residueOf, ValuationSubring.subtype_apply, SetLike.coe_mem, ↓reduceDIte]

theorem specialization_general_position (S : Scheme2 Qbar) {Ω : Type} [Field Ω] [Algebra Qbar Ω] (V : ValuationSubring Qbar) (h : GoodReduction5 S V)
    (W : ValuationSubring Ω) {Ω' : Type} [Field Ω'] [Algebra (ResidueField6 V) Ω'] (φ : IsLocalRing.ResidueField W →+* Ω')
    (hφ : IsCompatibleResidueMap V W φ) (u : S.ι → Ω) (hu : IsIntegralSpecialization S V W u) : (reducedSystem S V h).GeneralPosition2 (fun i => φ (residueOrZero4 W (u i))) := by
  obtain ⟨hBase, hiff⟩ := hu
  have key : ∀ Q, aeval (fun i : S.ι => φ (residueOrZero4 W (u i))) Q = 0 ↔ Q ∈ reducedDefiningIdeal S V := by
    intro Q
    obtain ⟨P, hPMem, rfl⟩ := exists_integral_lift_of_reduced V Q
    have hmem : aeval u P ∈ W := by
      rw [aeval_def]
      exact eval₂_mem (fun m _ => (hφ _ (hPMem m)).1) hBase
    rw [← hiff P hPMem, ← residue_aeval_eq_aeval_reduced V W φ hφ u hBase P hPMem, map_eq_zero_iff φ φ.injective]
    simp only [residueOrZero4, hmem, ↓reduceDIte]
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  ext Q
  exact key Q
