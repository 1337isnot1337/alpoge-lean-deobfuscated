import EffectiveSubspace.SpineC
import EffectiveSubspace.BranchC1

/-!
# Effective Subspace Branch C2 Helpers

Reading edition of project 11 UnitForm Spine-C helper modules:
- `P.M05012` (lines 11–50): unit-form inverse-matrix residual Witt families
  (`unitRelCoordVar`, `unitScaleInv`, `unitInvRowCombination`, `unitInvScaledFamily`,
  `unitRelCorrectionBase`, `unitRelCorrectionFamily`)
- `P.M38117` (lines 163–353): unit-form homogenized Witt families, low-order Taylor expansion
  (`unitLowOrderExpansion`), and chain evaluation identity (`evalWitt_unitHomog_eq`)
- `P.M59004` (lines 13–353): slot-degree and weight-at-most calculus, coefficient bounds for
  linear/homogenized/correction families, low-order expansion bound, twisted auxiliary term
  (`unitTwistedLowWeightTerm`), and Frobenius-lifted relation membership
- `P.M61139` (lines 15–460): Witt filtration coefficient bounds, inverse-matrix determinant
  nonvanishing, and truncation identity (`truncate_unitFormRowCombination_eq_add_correction`)
- `P.M22292` (lines 249–357): unit-form row-combination weight bounds and product null-space
  membership (`prod_mem_unitFormNullSpace_sup_relationSpace`), reusing the shared weight calculus
  and binary-form selection theorems from `EffectiveSubspace.BranchC1`
- `P.M18780` (lines 8–495): unit-form weight budget inequalities (`unitForm_weight_budget_ineqs`),
  lifted minor relation membership (`unitForm_lifted_minor_relations_mem`), binary shear
  approximation (`unitForm_shearBinaryForm_sub_lifted_minor_mem`), and shear product membership
  (`unitForm_shear_product_mem`)
-/

open scoped BigOperators
open MvPolynomial
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.Membership
open RationalAbcReading.Preliminary
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Unit-Form Residual Witt Families (`P.M05012`) -/

section UnitResidualFamilies

variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

-- Project 11 · P.M05012 · lines 11–50
def unitRelCoordVar (g : Fin q) (k : Fin N) (b : Fin (N - 1)) : ElimEqIdx N q d :=
  .inr (.inr (.inr (.inl (g, k, b))))

def unitScaleInv (M : ℤ) : WittVector p (PrimeFieldClosure p) :=
  Ring.inverse ((M : WittVector p (PrimeFieldClosure p)) ^ auxPowerParam N q t)

def unitInvRowCombination (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin N)
      (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) :=
  fun k =>
    ∑ b, WittVector.map (C : PrimeFieldClosure p →+*
        WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (unitScaleInv p N q t M * a b) *
      wittVariables p _ (PrimeFieldClosure p) (ElimVar.unitCoord g k b, i)

def unitInvScaledFamily (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin N)
      (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) :=
  mapFamily (evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1) fun k =>
      wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p)
        (ElimVar.unitDenom g k, i) ^ auxPowerParam N q t *
      unitInvRowCombination p N q d t M i g a k).toRingHom
    (wittMatrixFamily p (PrimeFieldClosure p) (auxWittDepth N q t) N
      (inverseMappedMatrix p N q d σ B i g))

def unitRelCorrectionBase (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin N)
      (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimEqIdx N q d × Fin d => auxWittDepth N q t + 1) :=
  fun j => ∑ k, WittVector.map (C : PrimeFieldClosure p →+*
      WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimEqIdx N q d × Fin d => auxWittDepth N q t + 1)
      (inverseMappedMatrix p N q d σ B i g j k * unitScaleInv p N q t M) *
    ∑ b, WittVector.map (C : PrimeFieldClosure p →+*
        WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimEqIdx N q d × Fin d => auxWittDepth N q t + 1)
      (a b) * wittVariables p _ (PrimeFieldClosure p) (unitRelCoordVar N q d g k b, i)

def unitRelCorrectionFamily (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin N)
      (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) :=
  mapFamily (evalWitt (PrimeFieldClosure p) (fun _ : ElimEqIdx N q d × Fin d => auxWittDepth N q t + 1)
      (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1))).toRingHom
    (unitRelCorrectionBase p N q d t σ B M i g a)

end UnitResidualFamilies

/-! ## Homogenized Evaluation and Chain Identities (`P.M38117`) -/

section UnitHomogObjects

-- Project 11 · P.M38117 · lines 163–209
abbrev UnitVarCoordPoly (p : ℕ) [Fact p.Prime] (N q d t : ℕ) : Type :=
  WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1

abbrev UnitEqCoordPoly (p : ℕ) [Fact p.Prime] (N q d t : ℕ) : Type :=
  WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ElimEqIdx N q d × Fin d => auxWittDepth N q t + 1

def unitHomogRowFamily (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin (N + 1)) (UnitVarCoordPoly p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (UnitVarCoordPoly p N q d t))
    (wittVariables p _ (PrimeFieldClosure p) (ElimVar.scale ρ, i)) fun k =>
      ∑ b, WittVector.map (C : PrimeFieldClosure p →+* UnitVarCoordPoly p N q d t) (a b) *
        wittVariables p _ (PrimeFieldClosure p) (ElimVar.scaledCoord ρ k b, i)

def unitHomogCorrBase (p : ℕ) [Fact p.Prime] (N q d t : ℕ) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin (N + 1)) (UnitEqCoordPoly p N q d t) :=
  Fin.cases (motive := fun _ => WittVector p (UnitEqCoordPoly p N q d t)) 0 fun k =>
    ∑ b, WittVector.map (C : PrimeFieldClosure p →+* UnitEqCoordPoly p N q d t) (-a b) *
      wittVariables p _ (PrimeFieldClosure p) ((.inl (ρ, k, b) : ElimEqIdx N q d), i)

def unitHomogMatrixTransform (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (i : Fin d) (f : Fin q)
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => auxWittDepth N q t + 1) :
    WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin (N + 1) => auxWittDepth N q t + 1 :=
  evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
    (homogenizedWittFamily p (PrimeFieldClosure p) (auxWittDepth N q t) N)
    (evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
      (wittMatrixFamily p (PrimeFieldClosure p) (auxWittDepth N q t) N
        (inverseMappedMatrix p N q d σ B i f)) P)

def unitHomogCorrFamily (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) :
    WittFamily p (Fin (N + 1)) (UnitVarCoordPoly p N q d t) :=
  mapFamily (evalWitt (PrimeFieldClosure p) (fun _ : ElimEqIdx N q d × Fin d => auxWittDepth N q t + 1)
      (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1))).toRingHom
    (unitHomogCorrBase p N q d t i ρ a)

def unitLowOrderExpansion (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => auxWittDepth N q t + 1) :
    UnitVarCoordPoly p N q d t :=
  ∑ I ∈ (expandAtSum p _ (PrimeFieldClosure p)
      (unitHomogMatrixTransform p N q d t σ B i (frameSel ρ) P)).support with indexWeight p 1 I < 1,
    evalWitt (PrimeFieldClosure p) _ (unitHomogRowFamily p N q d t i ρ a)
        (wittDerivative p (PrimeFieldClosure p) I
          (unitHomogMatrixTransform p N q d t σ B i (frameSel ρ) P)) *
      evalWitt (PrimeFieldClosure p) _
        (unitHomogCorrFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ a) (monomial I 1)

end UnitHomogObjects

section UnitChain

variable {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M38117 · lines 214–266
theorem wittMap_wittPseudoInv {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ)
    (y : WittVector p S) :
    WittVector.map f (wittPseudoInv p n y) = wittPseudoInv p n (WittVector.map f y) := by
  simp only [wittPseudoInv, map_sum, map_mul, map_pow, map_neg, map_sub, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem truncate_wittPseudoInv_congr {S : Type} [CommRing S] {n k : ℕ} (hn : 0 < n)
    {y y' : WittVector p S} (h : WittVector.truncate n y = WittVector.truncate n y') :
    WittVector.truncate n (wittPseudoInv p k y) = WittVector.truncate n (wittPseudoInv p k y') := by
  have hc : y.coeff 0 = y'.coeff 0 := (truncate_eq_iff_lt.1 h) 0 hn
  simp only [wittPseudoInv, map_sum, map_mul, map_pow, map_neg, map_sub, h, hc]

theorem truncate_wittPseudoInv_mul {S : Type} [CommRing S] [CharP S p] (n : ℕ) (y : WittVector p S) :
    WittVector.truncate n (wittPseudoInv p n y * y) =
      WittVector.truncate n (WittVector.teichmuller p (y.coeff 0 ^ n)) := by
  refine truncate_eq_iff_lt.2 fun j hj => ?_
  rw [mul_comm (wittPseudoInv p n y) y, map_pow]
  exact witt_pseudo_inv_spec p S n y j hj

theorem truncate_wittMap_evalWitt_variables {K ι S : Type} [Field K] [CommRing S] [Algebra K S] (n : ℕ)
    (z : WittFamily p ι S) (l : ι) :
    WittVector.truncate n (WittVector.map
        (evalWitt K (fun _ : ι => n) z : WittCoordinatePolynomial K (fun _ : ι => n) →+* S)
        (wittVariables p (fun _ : ι => n) K l)) =
      WittVector.truncate n (z l) :=
  truncate_eval_variables (dep := fun _ : ι => n) (K := K) z l

theorem wittMap_evalWitt_wittMap_C_eq {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    {dep : ι → ℕ} (z : WittFamily p ι S) (c : WittVector p K) :
    WittVector.map (evalWitt K dep z : WittCoordinatePolynomial K dep →+* S)
        (WittVector.map (C : K →+* WittCoordinatePolynomial K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext j
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact (evalWitt K dep z).commutes (c.coeff j)

omit [Fact p.Prime] in
theorem wittVariables_coeff_zero {K ι : Type} [Field K] (m : ℕ) (l : ι) :
    (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 =
      X (⟨(l, 0), Nat.succ_pos m⟩ : WittCoordIdx fun _ : ι => m + 1) := by
  simp only [wittVariables, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]
  rfl

theorem unitFormRelationFamily_scaledCoord {R : Type} [CommRing R] (N q d t : ℕ)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i ρ : Fin d) (k : Fin N) (b : Fin (N - 1)) :
    unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)
        ((.inl (ρ, k, b) : ElimEqIdx N q d), i) =
      wittVariables p _ (PrimeFieldClosure p) (ElimVar.scaledCoord ρ k b, i) -
        wittVariables p _ (PrimeFieldClosure p) (ElimVar.scale ρ, i) *
          ∑ j, WittVector.map (C : PrimeFieldClosure p →+* UnitVarCoordPoly p N q d t)
            (σ i (B (frameSel ρ) k j)) *
            wittVariables p _ (PrimeFieldClosure p) (ElimVar.y b j, i) := by
  simp only [unitFormRelationFamily, unitFormSystem, unitFormElimEquations, linearFormPoly,
    eval₂_sub, eval₂_mul, eval₂_X, eval₂_sum, eval₂_C, RingHom.comp_apply]

end UnitChain

section UnitHomogEval

variable {p : ℕ} [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

-- Project 11 · P.M38117 · lines 273–352
theorem evalWitt_unitHomog_eq (hF : InverseSubstitutionSpec)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i ρ : Fin d) (hDet : (σ i (B (frameSel ρ)).det).coeff 0 ≠ 0)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => auxWittDepth N q t + 1)
    (W : ℕ)
    (hW : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (z : WittFamily p (Fin N) S) (x : S),
      evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
          (fun j => WittVector.teichmuller p x * z j) P =
        x ^ W * evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1) z P) :
    X (zerothCoordIdx (auxWittDepth N q t) (ElimVar.scale ρ, i)) ^ ((auxWittDepth N q t + 1) * W) *
        evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
          (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) P =
      evalWitt (PrimeFieldClosure p) (fun _ : Fin (N + 1) => auxWittDepth N q t + 1)
        (unitHomogRowFamily p N q d t i ρ a +
          unitHomogCorrFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ a)
        (unitHomogMatrixTransform p N q d t σ B i (frameSel ρ) P) := by
  classical
  set z := unitHomogRowFamily p N q d t i ρ a +
    unitHomogCorrFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ a with hz
  set ε : WittVector p (UnitVarCoordPoly p N q d t) :=
    wittVariables p _ (PrimeFieldClosure p) (ElimVar.scale ρ, i) with hε
  set x := unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a with hx
  set A : Matrix (Fin N) (Fin N) (WittVector p (PrimeFieldClosure p)) :=
    (B (frameSel ρ)).map (σ i) with hA
  have hdet' : A.det.coeff 0 ≠ 0 := by
    rw [hA, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hDet
  set w : WittFamily p (Fin N) (UnitVarCoordPoly p N q d t) :=
    fun j => wittPseudoInv p (auxWittDepth N q t + 1) ε * ε * x j with hw
  have hε0 : ε.coeff 0 = X (zerothCoordIdx (auxWittDepth N q t) (ElimVar.scale ρ, i)) :=
    wittVariables_coeff_zero (auxWittDepth N q t) _
  have h1 : evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1) w P =
      X (zerothCoordIdx (auxWittDepth N q t) (ElimVar.scale ρ, i)) ^ ((auxWittDepth N q t + 1) * W) *
        evalWitt (PrimeFieldClosure p) _ x P := by
    have e1 : evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1) w =
        evalWitt (PrimeFieldClosure p) _
          (fun j => WittVector.teichmuller p
            (X (zerothCoordIdx (auxWittDepth N q t) (ElimVar.scale ρ, i)) ^ (auxWittDepth N q t + 1)) * x j) := by
      refine evalWitt_congr fun j => ?_
      show WittVector.truncate (auxWittDepth N q t + 1)
          (wittPseudoInv p (auxWittDepth N q t + 1) ε * ε * x j) =
        WittVector.truncate (auxWittDepth N q t + 1) (WittVector.teichmuller p _ * x j)
      rw [map_mul, truncate_wittPseudoInv_mul, hε0, ← map_mul]
    rw [e1, pow_mul]
    exact hW _ _ _
  have h2 := hF p (PrimeFieldClosure p) (auxWittDepth N q t) N A hdet' (UnitVarCoordPoly p N q d t) w P
  have hz0 : z 0 = ε := by
    simp [hz, unitHomogRowFamily, unitHomogCorrFamily, unitHomogCorrBase, mapFamily, hε]
  have hzSucc : ∀ k : Fin N, WittVector.truncate (auxWittDepth N q t + 1) (z k.succ) =
      WittVector.truncate (auxWittDepth N q t + 1)
        (∑ b, WittVector.map (C : PrimeFieldClosure p →+* UnitVarCoordPoly p N q d t) (a b) * (ε *
          ∑ j, WittVector.map (C : PrimeFieldClosure p →+* UnitVarCoordPoly p N q d t)
              (σ i (B (frameSel ρ) k j)) *
            wittVariables p _ (PrimeFieldClosure p) (ElimVar.y b j, i))) := by
    intro k
    have e2 : ∑ b, WittVector.map (C : PrimeFieldClosure p →+* UnitVarCoordPoly p N q d t) (a b) * (ε *
          ∑ j, WittVector.map (C : PrimeFieldClosure p →+* UnitVarCoordPoly p N q d t)
              (σ i (B (frameSel ρ) k j)) *
            wittVariables p _ (PrimeFieldClosure p) (ElimVar.y b j, i)) =
        ∑ b, WittVector.map (C : PrimeFieldClosure p →+* UnitVarCoordPoly p N q d t) (a b) *
          wittVariables p _ (PrimeFieldClosure p) (ElimVar.scaledCoord ρ k b, i) +
        ∑ b, WittVector.map (algebraMap (PrimeFieldClosure p) (UnitVarCoordPoly p N q d t)) (-a b) *
          unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)
            ((.inl (ρ, k, b) : ElimEqIdx N q d), i) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [unitFormRelationFamily_scaledCoord, map_neg, MvPolynomial.algebraMap_eq]
      ring
    rw [e2]
    simp only [hz, Pi.add_apply, unitHomogRowFamily, unitHomogCorrFamily, unitHomogCorrBase, mapFamily,
      Fin.cases_succ, map_add, map_sum, map_mul, AlgHom.toRingHom_eq_coe,
      wittMap_evalWitt_wittMap_C_eq, truncate_wittMap_evalWitt_variables]
  have h3 : evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
      (mapFamily (evalWitt (PrimeFieldClosure p) (fun _ : Fin (N + 1) => auxWittDepth N q t + 1) z :
          (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin (N + 1) => auxWittDepth N q t + 1) →+*
            UnitVarCoordPoly p N q d t)
        (homogenizedWittFamily p (PrimeFieldClosure p) (auxWittDepth N q t) N)) =
      evalWitt (PrimeFieldClosure p) _
        (fun k => ∑ j, WittVector.map
          (algebraMap (PrimeFieldClosure p) (UnitVarCoordPoly p N q d t)) (A k j) * w j) := by
    refine evalWitt_congr fun k => ?_
    show WittVector.truncate (auxWittDepth N q t + 1) (WittVector.map
        (evalWitt (PrimeFieldClosure p) (fun _ : Fin (N + 1) => auxWittDepth N q t + 1) z :
          (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin (N + 1) => auxWittDepth N q t + 1) →+*
            UnitVarCoordPoly p N q d t)
        (wittPseudoInv p (auxWittDepth N q t + 1) (wittVariables p _ (PrimeFieldClosure p) 0) *
          wittVariables p _ (PrimeFieldClosure p) k.succ)) = _
    rw [map_mul, wittMap_wittPseudoInv, map_mul,
      truncate_wittPseudoInv_congr (Nat.succ_pos _) (truncate_wittMap_evalWitt_variables (auxWittDepth N q t + 1) z 0),
      truncate_wittMap_evalWitt_variables (auxWittDepth N q t + 1) z k.succ, hz0, hzSucc k, ← map_mul]
    refine congrArg (WittVector.truncate (auxWittDepth N q t + 1)) ?_
    simp only [hw, hx, unitFormRowCombination, hA, Matrix.map_apply, MvPolynomial.algebraMap_eq,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [unitHomogMatrixTransform, map_evalWitt, h3,
    show inverseMappedMatrix p N q d σ B i (frameSel ρ) = A⁻¹ from rfl, h2, h1]

end UnitHomogEval

/-! ## Witt Substitution and Derivative Weights (`P.M59004`) -/

section WeightCalculus59004

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

-- Project 11 · P.M59004 · lines 13–110
omit [Fact p.Prime] in
theorem slotDegree_eq_zero_of_not_mem_support {ι : Type} [DecidableEq ι] {dep : ι → ℕ}
    {a : WittMultiIndex dep} {l : ι} (h : ∀ v ∈ a.support, v.1.1 ≠ l) :
    slotDegree p a l = 0 := by
  rw [slotDegree, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_eq_zero fun v hv => by rw [ite_eq_right (h v hv), smul_zero]

theorem indexWeight_le_of_support_and_slot_bounds {ι : Type} [Fintype ι] [DecidableEq ι] {n N : ℕ}
    {a : WittMultiIndex fun _ : ι => n} (u e : ι) (y : Fin N → ι) (hue : u ≠ e)
    (hy : ∀ k, y k ≠ u ∧ y k ≠ e) (hinj : Function.Injective y) {j : ℕ}
    (hs : ∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y)
    (h1 : slotDegree p a u + slotDegree p a e = p ^ j)
    (h2 : slotDegree p a u + ∑ k, slotDegree p a (y k) = p ^ j)
    (ω : ι → ℝ) (W w0 : ℝ) (hω : ∀ k, ω (y k) = w0) (hu : ω u ≤ W) (he : ω e + w0 ≤ W) :
    indexWeight p ω a ≤ W * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  classical
  rw [indexWeight_eq_sum]
  set S : Finset ι := insert u (insert e (Finset.univ.image y)) with hS
  have hsub : ∀ l ∉ S, slotDegree p a l = 0 := fun l hl =>
    slotDegree_eq_zero_of_not_mem_support fun v hv hvl => hl (by
      rcases hs v hv with h | h | ⟨k, hk⟩
      · rw [← hvl, h]; exact Finset.mem_insert_self _ _
      · rw [← hvl, h]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rw [← hvl, ← hk]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem y (Finset.mem_univ k))))
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun l _ hl => by rw [hsub l hl]; simp)]
  have hu' : u ∉ insert e (Finset.univ.image y) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    exact ⟨hue, fun ⟨k, hk⟩ => (hy k).1 hk⟩
  have he' : e ∉ Finset.univ.image y := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact fun ⟨k, hk⟩ => (hy k).2 hk
  rw [Finset.sum_insert hu', Finset.sum_insert he', Finset.sum_image (fun k _ k' _ h => hinj h)]
  simp only [hω]
  have hsum : (∑ k, (slotDegree p a (y k) : ℝ)) = slotDegree p a e := by
    have : ∑ k, slotDegree p a (y k) = slotDegree p a e := by omega
    exact_mod_cast this
  have hsum' : ∑ k, w0 * ((slotDegree p a (y k) : ℝ) * p / (p : ℝ) ^ n) =
      w0 * ((slotDegree p a e : ℝ) * p / (p : ℝ) ^ n) := by
    rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.sum_mul, hsum]
  rw [hsum']
  have hpj : (slotDegree p a u : ℝ) + slotDegree p a e = (p : ℝ) ^ j := by exact_mod_cast h1
  have hp : (0 : ℝ) < p / (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  have hpPow : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n =
      ((slotDegree p a u : ℝ) + slotDegree p a e) * (p / (p : ℝ) ^ n) := by
    rw [hpj, pow_succ]; ring
  rw [hpPow]
  have hU : (0 : ℝ) ≤ slotDegree p a u := Nat.cast_nonneg _
  have hE : (0 : ℝ) ≤ slotDegree p a e := Nat.cast_nonneg _
  have hNonnegU := mul_nonneg (mul_nonneg (sub_nonneg.2 hu) hU) hp.le
  have hNonnegE := mul_nonneg (mul_nonneg (sub_nonneg.2 he) hE) hp.le
  have e1 : ω u * ((slotDegree p a u : ℝ) * p / (p : ℝ) ^ n) =
      ω u * (slotDegree p a u : ℝ) * (p / (p : ℝ) ^ n) := by ring
  have e2 : ω e * ((slotDegree p a e : ℝ) * p / (p : ℝ) ^ n) =
      ω e * (slotDegree p a e : ℝ) * (p / (p : ℝ) ^ n) := by ring
  have e3 : w0 * ((slotDegree p a e : ℝ) * p / (p : ℝ) ^ n) =
      w0 * (slotDegree p a e : ℝ) * (p / (p : ℝ) ^ n) := by ring
  rw [e1, e2, e3]
  nlinarith

theorem indexWeight_of_two_slot_degrees {m N : ℕ} (ω : Fin (N + 1) → ℝ) (k : Fin N) {j : ℕ}
    {a : WittMultiIndex fun _ : Fin (N + 1) => m + 1}
    (h0 : slotDegree p a 0 = m * p ^ j) (hk : slotDegree p a k.succ = p ^ j)
    (ho : ∀ k', k' ≠ k → slotDegree p a k'.succ = 0) :
    indexWeight p ω a = (m * ω 0 + ω k.succ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (m + 1)) := by
  rw [indexWeight_eq_sum, Fin.sum_univ_succ,
    Finset.sum_eq_single k (fun k' _ hk' => by rw [ho k' hk']; simp) (by simp), h0, hk]
  push_cast
  rw [pow_succ]
  ring

theorem indexWeight_eq_sum_indicator {n N : ℕ} (ω : Fin N → ℝ) (b : WittMultiIndex fun _ : Fin N => n) :
    indexWeight p ω b = ∑ k, ω k * indexWeight p (indicatorWeight {k}) b := by
  rw [indexWeight_eq_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [indexWeight_eq_sum, Finset.sum_eq_single k (fun l _ hl => by simp [indicatorWeight, hl]) (by simp)]
  simp [indicatorWeight]

omit [Fact p.Prime] in
theorem X_mem_weightAtMost {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : WittCoordIdx dep) :
    (X v : WittCoordinatePolynomial K dep) ∈ weightAtMost p dep K ω (ω v.1.1 * coordWeight p v) := by
  rw [X, mem_weightAtMost_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, Finsupp.weight_single, one_smul]

theorem X_zero_pow_mem_weightAtMost {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) (k : ℕ) :
    (X (zerothCoordIdx m l) : WittCoordinatePolynomial K fun _ : ι => m + 1) ^ k ∈
      weightAtMost p (fun _ : ι => m + 1) K ω (k * (ω l / (p : ℝ) ^ m)) := by
  refine mem_weightAtMost_of_le (pow_mem_weightAtMost (X_mem_weightAtMost ω _) k) (le_of_eq ?_)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [coordWeight, zerothCoordIdx]
  field_simp
  ring

theorem liftForm_X_mem_weightAtMost_of_const {ι : Type} (m : ℕ) (ω : ι → ℝ) (l : ι) :
    liftForm p (fun _ : ι => m + 1) K (X l) ∈ weightAtMost p (fun _ : ι => m + 1) K ω (ω l) := by
  rw [liftForm, aeval_X, wittVariables_coeff_zero]
  refine mem_weightAtMost_of_le (X_zero_pow_mem_weightAtMost m ω l (p ^ m)) (le_of_eq ?_)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp

end WeightCalculus59004

section ParameterIdentities59004

-- Project 11 · P.M59004 · lines 83–123
theorem auxScaleExponent_mul_auxInitialExponent (N q d t : ℕ) :
    auxScaleExponent N q d t * auxInitialExponent N q d t =
      d * ((auxWittDepth N q t + 1) * auxPolyDegreeBound N q d t + auxInitialExponent N q d t) := by
  unfold auxScaleExponent auxPolyDegreeBound; ring

theorem one_le_auxScaleExponent (N q _d t : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    1 ≤ auxScaleExponent N q d t := by
  unfold auxScaleExponent
  simpa using Nat.mul_le_mul hd (Nat.le_add_left 1
    ((auxWittDepth N q t + 1) * N * (frameSeriesShift N q t + frameOverheadParam N q)))

theorem four_add_four_mul_le_auxInitialExponent (N q d t : ℕ) :
    4 + 4 * d * N ≤ auxInitialExponent N q d t := by
  have hs : 1 ≤ frameSeriesShift N q t + frameOverheadParam N q := by unfold frameOverheadParam; omega
  have hN : N ≤ N ^ 2 * (frameSeriesShift N q t + frameOverheadParam N q) :=
    calc N ≤ N * N := Nat.le_mul_self N
      _ = N ^ 2 * 1 := by ring
      _ ≤ N ^ 2 * (frameSeriesShift N q t + frameOverheadParam N q) := Nat.mul_le_mul_left _ hs
  have h2 := Nat.mul_le_mul_left d hN
  unfold auxInitialExponent frameHeightScale
  nlinarith [Nat.zero_le ((4 * auxWittDepth N q t + 4) * (auxWittDepth N q t + 1) * (auxPowerParam N q t + 1))]

theorem evalWeightBound_lower (N q d t : ℕ) :
    auxInitialExponent N q d t * (auxScaleExponent N q d t + 1) + auxPolyDegreeBound N q d t + 1 ≤
      unitFormEvalWeightBound N q d t := by
  unfold unitFormEvalWeightBound
  set S := auxInitialExponent N q d t * (auxScaleExponent N q d t + 1) + auxPolyDegreeBound N q d t +
    auxTotalShiftBound N q t + auxUnitIndexCard N q t + 4
  calc auxInitialExponent N q d t * (auxScaleExponent N q d t + 1) + auxPolyDegreeBound N q d t + 1 ≤ S := by omega
    _ ≤ S ^ 4 := Nat.le_self_pow (by norm_num) S

theorem auxWittDepth_succ_mul_polyDegreeBound_le_cutoff (N q d t u : ℕ) :
    (auxWittDepth N q t + 1) * auxPolyDegreeBound N q d t ≤ auxPrimeCutoff N q d t u := by
  have key : ∀ S : ℕ, auxWittDepth N q t + 1 ≤ S → auxPolyDegreeBound N q d t ≤ S →
      (auxWittDepth N q t + 1) * auxPolyDegreeBound N q d t ≤ S ^ 8 :=
    fun S h1 h2 => calc (auxWittDepth N q t + 1) * auxPolyDegreeBound N q d t ≤ S * S := Nat.mul_le_mul h1 h2
      _ = S ^ 2 := (sq S).symm
      _ ≤ S ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold auxPrimeCutoff
  exact key _ (by omega) (by omega)

theorem auxStageTargetWeight_zero_div (N q _d t u : ℕ) {d : ℕ} (hd : 1 ≤ d) (h' : ℝ) :
    auxStageTargetWeight N q d t u h' 0 / d =
      (2 * frameHeightScale N q d t * auxScaleExponent N q d t + frameHeightScale N q d t + 1) *
        auxInitialExponent N q d t := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  simp only [auxStageTargetWeight]
  field_simp

end ParameterIdentities59004

section SubstitutionWeights59004

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M59004 · lines 41–77, 132–157
private theorem prod_pow_mem_weightAtMost' {σ : Type} (s : Finset σ) (f : σ → WittCoordinatePolynomial K dep)
    (e : σ → ℕ) (γ : σ → ℝ) (h : ∀ v ∈ s, f v ∈ weightAtMost p dep K ω (γ v)) :
    ∏ v ∈ s, f v ^ e v ∈ weightAtMost p dep K ω (∑ v ∈ s, (e v : ℝ) * γ v) := by
  refine mem_weightAtMost_of_le (prod_mem_weightAtMost_sum' s (fun v => f v ^ e v)
    (fun v => (e v : ℝ) * γ v) (fun v hv => pow_mem_weightAtMost (h v hv) (e v))) le_rfl

theorem evalWitt_mem_weightAtMost_of_scaled_general {ι' : Type} {dep' : ι' → ℕ}
    (ω : ι' → ℝ) (W : ι → ℝ) (z : WittFamily p ι (WittCoordinatePolynomial K dep'))
    (hz : ∀ l, ∀ j < dep l, (z l).coeff j ∈ weightAtMost p dep' K ω
      (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l)))
    {Q : WittCoordinatePolynomial K dep} {γ : ℝ} (hQ : Q ∈ weightAtMost p dep K W γ) :
    evalWitt K dep z Q ∈ weightAtMost p dep' K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [evalWitt, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weightAtMost_of_le (prod_pow_mem_weightAtMost' a.support _ a
    (fun v => W v.1.1 * coordWeight p v) fun v _ => hz v.1.1 v.1.2 v.2) ?_)
  refine (le_of_eq ?_).trans (mem_weightAtMost_iff.1 hQ a ha)
  rw [indexWeight, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [nsmul_eq_mul]

theorem evalWitt_mem_weightAtMost_of_support_subset {ι' : Type} {dep' : ι' → ℕ}
    (ω : ι' → ℝ) (W : ι → ℝ) (S : Set ι) (z : WittFamily p ι (WittCoordinatePolynomial K dep'))
    (hz : ∀ l ∈ S, ∀ j < dep l, (z l).coeff j ∈ weightAtMost p dep' K ω
      (W l * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l)))
    {Q : WittCoordinatePolynomial K dep} {γ : ℝ} (hQ : Q ∈ weightAtMost p dep K W γ)
    (hS : ∀ a ∈ Q.support, ∀ v ∈ a.support, v.1.1 ∈ S) :
    evalWitt K dep z Q ∈ weightAtMost p dep' K ω γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [evalWitt, aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weightAtMost_of_le (prod_pow_mem_weightAtMost' a.support _ a
    (fun v => W v.1.1 * coordWeight p v) fun v hv => hz v.1.1 (hS a ha v hv) v.1.2 v.2) ?_)
  refine (le_of_eq ?_).trans (mem_weightAtMost_iff.1 hQ a ha)
  rw [indexWeight, Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_congr rfl fun v _ => by rw [nsmul_eq_mul]

omit [Fact p.Prime] in
theorem indexWeight_const_mul {ω : ι → ℝ} (W : ℝ) (a : WittMultiIndex dep)
    (h : ∀ v ∈ a.support, ω v.1.1 = W) :
    indexWeight p ω a = W * indexWeight p 1 a := by
  rw [indexWeight, Finsupp.weight_apply, Finsupp.sum, indexWeight, Finsupp.weight_apply, Finsupp.sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun v hv => by rw [nsmul_eq_mul, nsmul_eq_mul, h v hv, Pi.one_apply]; ring

theorem mul_mem_mul_weightAtMost_left_one (M : Submodule K (WittCoordinatePolynomial K dep)) {x y : ℝ}
    {F G : WittCoordinatePolynomial K dep}
    (hF : F ∈ M * weightAtMost p dep K 1 x) (hG : G ∈ weightAtMost p dep K 1 y) :
    G * F ∈ M * weightAtMost p dep K 1 (x + y) :=
  mul_mem_mul_weightAtMost_left M hG hF

theorem pow_sub_pow_mul_mem_mul_weightAtMost (M : Submodule K (WittCoordinatePolynomial K dep))
    {x y F : WittCoordinatePolynomial K dep} {c c' : ℝ} (hc : 0 ≤ c)
    (hx : x ∈ weightAtMost p dep K 1 c) (hy : y ∈ weightAtMost p dep K 1 c)
    (hF : F ∈ weightAtMost p dep K 1 c') (h : x - y ∈ M) (T : ℕ) :
    (x ^ T - y ^ T) * F ∈ M * weightAtMost p dep K 1 ((T - 1 : ℝ) * c + c') := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [← geom_sum₂_mul, mul_comm _ (x - y), mul_assoc]
  refine Submodule.mul_mem_mul h (mul_mem_weightAtMost (Submodule.sum_mem _ fun a ha => ?_) hF)
  have ha := Finset.mem_range.1 ha
  refine mem_weightAtMost_of_le (mul_mem_weightAtMost (pow_mem_weightAtMost hx a)
    (pow_mem_weightAtMost hy (T - 1 - a))) ?_
  have : ((a : ℕ) : ℝ) + ((T - 1 - a : ℕ) : ℝ) = (T - 1 : ℝ) := by
    rw [← Nat.cast_add, show a + (T - 1 - a) = T - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
  nlinarith

end SubstitutionWeights59004

section UnitFamilyWeights59004

variable {p : ℕ} [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

-- Project 11 · P.M59004 · lines 116–256
theorem unitHomogRowFamily_coeff_mem (hL : LinearCombinationWeightSpec) (i ρ : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (ω : ElimVar N q d × Fin d → ℝ) (w0 : ℝ) (wn : Fin N → ℝ)
    (h0 : ω (ElimVar.scale ρ, i) = w0) (hn : ∀ k b, ω (ElimVar.scaledCoord ρ k b, i) = wn k) :
    ∀ l : Fin (N + 1), ∀ j < auxWittDepth N q t + 1,
      (unitHomogRowFamily p N q d t i ρ a l).coeff j ∈
        weightAtMost p _ (PrimeFieldClosure p) ω ((Fin.cases w0 wn : Fin (N + 1) → ℝ) l *
          ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (auxWittDepth N q t + 1))) := by
  classical
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · have hc : (wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (PrimeFieldClosure p) (ElimVar.scale ρ, i)).coeff j =
        X ⟨((ElimVar.scale ρ, i), j), hj⟩ := by
      simp only [wittVariables, WittVector.coeff_mk, dite_eq_left hj]
    change (wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (PrimeFieldClosure p) (ElimVar.scale ρ, i)).coeff j ∈ _
    rw [hc]
    refine mem_weightAtMost_of_le (X_mem_weightAtMost ω _) (le_of_eq ?_)
    simp only [coordWeight, h0, Fin.cases_zero]
  · change (∑ b, WittVector.map (C : PrimeFieldClosure p →+* UnitVarCoordPoly p N q d t) (a b) *
        wittVariables p _ (PrimeFieldClosure p) (ElimVar.scaledCoord ρ k b, i)).coeff j ∈ _
    refine mem_weightAtMost_iff.2 fun a' ha' => ?_
    obtain ⟨hs, hd⟩ := hL p (PrimeFieldClosure p) _ (auxWittDepth N q t + 1) (Fin (N - 1)) a
      (fun b => (ElimVar.scaledCoord ρ k b, i)) j hj a' ha'
    rw [indexWeight_const_mul (wn k) a' (fun v hv => by obtain ⟨b, hb⟩ := hs v hv; rw [← hb, hn]), hd]
    simp

theorem unitHomogCorrFamily_coeff_mem (hL : LinearCombinationWeightSpec) (hR : RelationSlotDegreeSpec)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (ω : ElimVar N q d × Fin d → ℝ) (W w0 : ℝ)
    (hy : ∀ b j, ω (ElimVar.y b j, i) = w0)
    (hu : ∀ k b, ω (ElimVar.scaledCoord ρ k b, i) ≤ W)
    (he : ω (ElimVar.scale ρ, i) + w0 ≤ W) :
    ∀ l : Fin (N + 1), ∀ j < auxWittDepth N q t + 1,
      (unitHomogCorrFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ a l).coeff j ∈
        weightAtMost p _ (PrimeFieldClosure p) ω ((Fin.cases 0 (fun _ => W) : Fin (N + 1) → ℝ) l *
          ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ (auxWittDepth N q t + 1))) := by
  classical
  intro l j hj
  rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
  · simp only [unitHomogCorrFamily, unitHomogCorrBase, mapFamily, Fin.cases_zero, map_zero,
      WittVector.zero_coeff]
    exact Submodule.zero_mem _
  simp only [unitHomogCorrFamily, mapFamily, unitHomogCorrBase, Fin.cases_succ, WittVector.map_coeff]
  refine evalWitt_mem_weightAtMost_of_support_subset ω (fun _ => W)
    {x | ∃ b, x = ((.inl (ρ, k, b) : ElimEqIdx N q d), i)} _ ?_ ?_ ?_
  · rintro _ ⟨b, rfl⟩ j' hj'
    rw [unitFormRelationFamily_scaledCoord]
    refine mem_weightAtMost_iff.2 fun a' ha' => ?_
    have hue : ((ElimVar.scaledCoord ρ k b : ElimVar N q d), i) ≠ (ElimVar.scale ρ, i) := by simp
    have hy' : ∀ j : Fin N, ((ElimVar.y b j : ElimVar N q d), i) ≠ (ElimVar.scaledCoord ρ k b, i) ∧
        ((ElimVar.y b j : ElimVar N q d), i) ≠ (ElimVar.scale ρ, i) := fun j => by simp
    have hinj : Function.Injective fun j : Fin N => ((ElimVar.y b j : ElimVar N q d), i) :=
      fun j j' h => by simpa using h
    obtain ⟨hs, h1, h2⟩ := hR p (PrimeFieldClosure p) _ (auxWittDepth N q t + 1) N
      (fun j => σ i (B (frameSel ρ) k j)) (ElimVar.scaledCoord ρ k b, i) (ElimVar.scale ρ, i)
      (fun j => (ElimVar.y b j, i)) hue hy' hinj j' hj' a' ha'
    exact indexWeight_le_of_support_and_slot_bounds _ _ _ hue hy' hinj hs h1 h2 ω W w0
      (fun j => hy b j) (hu k b) he
  · refine mem_weightAtMost_iff.2 fun a' ha' => ?_
    obtain ⟨_, hd⟩ := hL p (PrimeFieldClosure p) _ (auxWittDepth N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : ElimEqIdx N q d), i)) j hj a' ha'
    rw [indexWeight_const_mul W a' (fun _ _ => rfl), hd]
  · intro a' ha' v hv
    obtain ⟨hs, _⟩ := hL p (PrimeFieldClosure p) _ (auxWittDepth N q t + 1) (Fin (N - 1)) (fun b => -a b)
      (fun b => ((.inl (ρ, k, b) : ElimEqIdx N q d), i)) j hj a' ha'
    obtain ⟨b, hb⟩ := hs v hv
    exact ⟨b, hb.symm⟩

theorem evalWitt_wittMatrixFamily_mem_exactWeight (hL : LinearCombinationWeightSpec) {m N : ℕ}
    (B : Matrix (Fin N) (Fin N) (WittVector p (PrimeFieldClosure p)))
    {P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => m + 1} {D : ℝ}
    (hP : P ∈ exactWeight p _ (PrimeFieldClosure p) 1 D) :
    evalWitt (PrimeFieldClosure p) (fun _ : Fin N => m + 1)
        (wittMatrixFamily p (PrimeFieldClosure p) m N B) P ∈
      exactWeight p _ (PrimeFieldClosure p) 1 D := by
  have h := evalWitt_mem_exactWeight_of_scaled (fun _ : Fin N => m + 1) (fun _ : Fin N => m + 1)
    (wittMatrixFamily p (PrimeFieldClosure p) m N B) (c := 1)
    (fun l j hj => mem_exactWeight_iff.2 fun a ha => by
      obtain ⟨_, hd⟩ := hL p (PrimeFieldClosure p) (Fin N) (m + 1) (Fin N) (fun j => B l j) id j hj a ha
      rw [hd, one_mul]) hP
  rwa [one_mul] at h

theorem evalWitt_homogenized_mem_exactWeight (hS : HomogenizedSlotDegreeSpec) {m N : ℕ}
    {P' : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => m + 1} {D : ℝ}
    (hP : P' ∈ exactWeight p _ (PrimeFieldClosure p) 1 D) :
    evalWitt (PrimeFieldClosure p) (fun _ : Fin N => m + 1)
        (homogenizedWittFamily p (PrimeFieldClosure p) m N) P' ∈
      exactWeight p _ (PrimeFieldClosure p) 1 ((m + 1) * D) :=
  evalWitt_mem_exactWeight_of_scaled (fun _ : Fin N => m + 1) (fun _ : Fin (N + 1) => m + 1)
    (homogenizedWittFamily p (PrimeFieldClosure p) m N) (c := (m + 1 : ℝ))
    (fun k j hj => mem_exactWeight_iff.2 fun a ha => by
      obtain ⟨h0, hk, ho⟩ := hS p (PrimeFieldClosure p) m N k j hj a ha
      rw [indexWeight_of_two_slot_degrees 1 k h0 hk ho]
      simp) hP

theorem evalWitt_homogenized_mem_weightAtMost (hS : HomogenizedSlotDegreeSpec) {m N : ℕ}
    (ω' : Fin (N + 1) → ℝ)
    {P' : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => m + 1} {D : ℝ}
    (hP : P' ∈ weightAtMost p _ (PrimeFieldClosure p) (fun k => (m : ℝ) * ω' 0 + ω' k.succ) D) :
    evalWitt (PrimeFieldClosure p) (fun _ : Fin N => m + 1)
        (homogenizedWittFamily p (PrimeFieldClosure p) m N) P' ∈
      weightAtMost p _ (PrimeFieldClosure p) ω' D :=
  evalWitt_mem_weightAtMost_of_scaled_general ω' _
    (homogenizedWittFamily p (PrimeFieldClosure p) m N)
    (fun k j hj => mem_weightAtMost_iff.2 fun a ha => by
      obtain ⟨h0, hk, ho⟩ := hS p (PrimeFieldClosure p) m N k j hj a ha
      exact le_of_eq (indexWeight_of_two_slot_degrees ω' k h0 hk ho)) hP

theorem unitLowOrderExpansion_mem_weightAtMost (hL : LinearCombinationWeightSpec)
    (hR : RelationSlotDegreeSpec)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i ρ : Fin d) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => auxWittDepth N q t + 1)
    (ω : ElimVar N q d × Fin d → ℝ) (w0 : ℝ) (wn : Fin N → ℝ) (W wY wMin wMax : ℝ)
    (h0 : ω (ElimVar.scale ρ, i) = w0) (hn : ∀ k b, ω (ElimVar.scaledCoord ρ k b, i) = wn k)
    (hy : ∀ b j, ω (ElimVar.y b j, i) = wY)
    (hu : ∀ k, wn k ≤ W) (he : w0 + wY ≤ W) (hW0 : 0 ≤ W)
    (hMin : ∀ l, wMin ≤ (Fin.cases w0 wn : Fin (N + 1) → ℝ) l) (hMinLe : wMin ≤ W)
    (hQ : unitHomogMatrixTransform p N q d t σ B i (frameSel ρ) P ∈
      weightAtMost p _ (PrimeFieldClosure p) (Fin.cases w0 wn : Fin (N + 1) → ℝ) wMax) :
    unitLowOrderExpansion p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ a P ∈
      weightAtMost p _ (PrimeFieldClosure p) ω (wMax + (W - wMin)) := by
  classical
  refine Submodule.sum_mem _ fun I hI => ?_
  have hlt := (Finset.mem_filter.1 hI).2
  have h1 := evalWitt_mem_weightAtMost_of_scaled_general ω _ (unitHomogRowFamily p N q d t i ρ a)
    (unitHomogRowFamily_coeff_mem N q d t hL i ρ a ω w0 wn h0 hn) (derivative_weightAtMost I hQ)
  have hm : (monomial I 1 :
      WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin (N + 1) => auxWittDepth N q t + 1) ∈
      weightAtMost p _ (PrimeFieldClosure p) (Fin.cases 0 (fun _ => W) : Fin (N + 1) → ℝ)
        (indexWeight p (Fin.cases 0 (fun _ => W) : Fin (N + 1) → ℝ) I) :=
    mem_weightAtMost_iff.2 fun b hb => by rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  have h2 := evalWitt_mem_weightAtMost_of_scaled_general ω _
    (unitHomogCorrFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ a)
    (unitHomogCorrFamily_coeff_mem N q d t hL hR σ B frameSel M M₀ s j₁ j₂ i ρ a ω W wY hy
      (fun k b => (hn k b).trans_le (hu k)) (h0 ▸ he)) hm
  refine mem_weightAtMost_of_le (mul_mem_weightAtMost h1 h2) ?_
  have hI0 : 0 ≤ indexWeight p 1 I := indexWeight_nonneg (fun _ => zero_le_one) I
  have hlo : wMin * indexWeight p 1 I ≤ indexWeight p (Fin.cases w0 wn : Fin (N + 1) → ℝ) I := by
    rw [← indexWeight_const_mul (ω := fun _ => wMin) wMin I (fun _ _ => rfl)]
    exact indexWeight_mono hMin I
  have hhi : indexWeight p (Fin.cases 0 (fun _ => W) : Fin (N + 1) → ℝ) I ≤ W * indexWeight p 1 I := by
    rw [← indexWeight_const_mul (ω := fun _ => W) W I (fun _ _ => rfl)]
    refine indexWeight_mono (fun l => ?_) I
    rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨k, rfl⟩
    · simpa using hW0
    · simp
  nlinarith

end UnitFamilyWeights59004

section TwistedTermAndRelations59004

variable {p : ℕ} [Fact p.Prime] (N q d t u : ℕ) {R : Type} [CommRing R]

-- Project 11 · P.M59004 · lines 262–353
def unitTwistedLowWeightTerm (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => auxWittDepth N q t + 1) :
    UnitVarCoordPoly p N q d t :=
  (∏ ρ ∈ Finset.univ.erase ρ₀,
      liftForm p _ (PrimeFieldClosure p) (X (ElimVar.scale ρ, i)) ^ cn ρ) *
    X (zerothCoordIdx (auxWittDepth N q t) (ElimVar.scale ρ₀, i)) ^
      (p ^ auxWittDepth N q t * (cn ρ₀ - auxInitialExponent N q d t) - (auxWittDepth N q t + 1) * W) *
    liftForm p _ (PrimeFieldClosure p) (X (ElimVar.scaledScalar ρ₀, i)) ^ auxInitialExponent N q d t *
    unitLowOrderExpansion p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ a P

omit [Fact p.Prime] in
theorem natCast_sub_div_pow_eq {m T W cn : ℕ} {γ : ℝ} (hW : (W : ℝ) = γ * (p : ℝ) ^ m)
    (hT : T ≤ cn) (hle : (m + 1) * W ≤ p ^ m * (cn - T))
    (hp : (p : ℝ) ≠ 0) :
    ((p ^ m * (cn - T) - (m + 1) * W : ℕ) : ℝ) / (p : ℝ) ^ m = cn - T - (m + 1) * γ := by
  have hpPow : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ hp
  rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hT, Nat.cast_mul, hW]
  push_cast
  field_simp

theorem unitTwistedLowWeightTerm_mem_weightAtMost
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i ρ₀ : Fin d) (cn : Fin d → ℕ) (W : ℕ)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => auxWittDepth N q t + 1)
    (ω : ElimVar N q d × Fin d → ℝ) (w0 wn wExtra : ℝ)
    (h0 : ∀ ρ, ω (ElimVar.scale ρ, i) = w0) (hn : ω (ElimVar.scaledScalar ρ₀, i) = wn)
    (hLow : unitLowOrderExpansion p N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ a P ∈
      weightAtMost p _ (PrimeFieldClosure p) ω wExtra)
    (hsum : ∑ ρ, cn ρ = auxScaleExponent N q d t * auxInitialExponent N q d t) :
    unitTwistedLowWeightTerm N q d t σ B frameSel M M₀ s j₁ j₂ i ρ₀ cn W a P ∈
      weightAtMost p _ (PrimeFieldClosure p) ω
        (((auxScaleExponent N q d t * auxInitialExponent N q d t : ℕ) - cn ρ₀ : ℝ) * w0 +
          ((p ^ auxWittDepth N q t * (cn ρ₀ - auxInitialExponent N q d t) -
            (auxWittDepth N q t + 1) * W : ℕ) : ℝ) * (w0 / (p : ℝ) ^ auxWittDepth N q t) +
          auxInitialExponent N q d t * wn + wExtra) := by
  have h1 := prod_pow_mem_weightAtMost' (p := p) (K := PrimeFieldClosure p) (ω := ω)
    (Finset.univ.erase ρ₀)
    (fun ρ => liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (PrimeFieldClosure p) (X (ElimVar.scale ρ, i)))
    cn (fun ρ => ω (ElimVar.scale ρ, i))
    (fun ρ _ => liftForm_X_mem_weightAtMost_of_const (auxWittDepth N q t) ω _)
  have h2 := X_zero_pow_mem_weightAtMost (p := p) (K := PrimeFieldClosure p) (auxWittDepth N q t) ω
    (ElimVar.scale ρ₀, i)
    (p ^ auxWittDepth N q t * (cn ρ₀ - auxInitialExponent N q d t) - (auxWittDepth N q t + 1) * W)
  have h3 := pow_mem_weightAtMost (liftForm_X_mem_weightAtMost_of_const (p := p) (K := PrimeFieldClosure p)
    (auxWittDepth N q t) ω (ElimVar.scaledScalar ρ₀, i)) (auxInitialExponent N q d t)
  refine mem_weightAtMost_of_le (mul_mem_weightAtMost (mul_mem_weightAtMost (mul_mem_weightAtMost h1 h2) h3) hLow)
    (le_of_eq ?_)
  have hs : (∑ ρ ∈ Finset.univ.erase ρ₀, (cn ρ : ℝ)) =
      ((auxScaleExponent N q d t * auxInitialExponent N q d t : ℕ) : ℝ) - cn ρ₀ := by
    have := Finset.sum_erase_add Finset.univ cn (Finset.mem_univ ρ₀)
    rw [hsum] at this
    have h' : ((∑ ρ ∈ Finset.univ.erase ρ₀, cn ρ : ℕ) : ℝ) + cn ρ₀ =
        ((auxScaleExponent N q d t * auxInitialExponent N q d t : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  simp only [h0, hn, ← Finset.sum_mul, hs]

omit [Fact p.Prime] in
theorem liftForm_X_eq_zerothCoordIdx_pow {K : Type} [Field K] {ι : Type} (m : ℕ) (l : ι) :
    liftForm p (fun _ : ι => m + 1) K (X l) = X (zerothCoordIdx m l) ^ p ^ m := by
  rw [liftForm, aeval_X, wittVariables_coeff_zero, Nat.add_sub_cancel]
  rfl

theorem liftForm_unitPowScale_sub_mem (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i : Fin d) :
    liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p)
        (X (ElimVar.powScale, i)) -
      (∑ ρ, liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p)
        (X (ElimVar.scale ρ, i))) ^ auxScaleExponent N q d t *
        liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p)
          (X (ElimVar.baseScale, i)) ∈
      relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
        (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) := by
  have h := unitForm_liftedRelationMembership N q d t u p R σ B frameSel M M₀ s j₁ j₂
    (.inr (.inr (.inl 0))) i (one_le_auxPrimeCutoff N q d t u)
  simpa [unitFormSystem, unitFormElimEquations, map_sub, map_mul, map_pow, map_sum,
    rename_X, map_X] using h

theorem liftForm_unitScaledScalar_sub_mem (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i ρ : Fin d) :
    liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p)
        (X (ElimVar.scaledScalar ρ, i)) -
      liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p)
        (X (ElimVar.scale ρ, i)) *
        liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p)
          (X (ElimVar.baseScale, i)) ∈
      relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
        (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) := by
  have h := unitForm_liftedRelationMembership N q d t u p R σ B frameSel M M₀ s j₁ j₂
    (.inr (.inl ρ)) i (one_le_auxPrimeCutoff N q d t u)
  simpa [unitFormSystem, unitFormElimEquations, map_sub, map_mul, rename_X, map_X] using h

end TwistedTermAndRelations59004

/-! ## Witt Substitution and Correction Bounds (`P.M61139`) -/

section SubstitutionCorrection61139

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

-- Project 11 · P.M61139 · lines 34–115
private theorem degreeBound_wittMap_C_poly {ι : Type} {dep : ι → ℕ}
    (Φ : Filtration (WittCoordinatePolynomial K dep)) (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) :
    DegreeBound Φ 0 m (WittVector.map (C : K →+* WittCoordinatePolynomial K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

private theorem degreeBound_sum_wittMap_C_mul {ι κ : Type} [Fintype κ] {dep : ι → ℕ}
    (Φ : Filtration (WittCoordinatePolynomial K dep)) (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ}
    {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (WittCoordinatePolynomial K dep))
    (hw : ∀ b, DegreeBound Φ γ m (w b)) :
    DegreeBound Φ γ m (∑ b, WittVector.map (C : K →+* WittCoordinatePolynomial K dep) (c b) * w b) :=
  DegreeBound.sum fun b _ => ((degreeBound_wittMap_C_poly Φ hΦ m (c b)).mul (hw b)).congr (zero_add γ)

private theorem degreeBound_wittMap_evalWitt {ι ι' : Type} {dep' : ι' → ℕ}
    (Φ : Filtration (WittCoordinatePolynomial K dep')) {γ : ℤ} {m : ℕ}
    (z : WittFamily p ι (WittCoordinatePolynomial K dep')) (l : ι) (h : DegreeBound Φ γ m (z l)) :
    DegreeBound Φ γ m (WittVector.map (evalWitt K (fun _ : ι => m + 1) z :
      WittCoordinatePolynomial K (fun _ : ι => m + 1) →+* WittCoordinatePolynomial K dep')
      (wittVariables p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [truncate_eq_iff_lt.1 (truncate_wittMap_evalWitt_variables (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem degreeBound_wittVariables_digitFiltration (m : ℕ) (l : ι) :
    DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
      (wittVariables p (fun _ : ι => m + 1) K l) :=
  (variableWeight (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).congr (by simp)

omit [Fact p.Prime] in
private theorem degreeBound_wittVariables_negDigitFiltration (m : ℕ) (l : ι) :
    DegreeBound (weightFiltration K fun v : WittCoordIdx (fun _ : ι => m + 1) =>
        -(digitWeight p (m + 1) Finset.univ v : ℤ)) (-1) m
      (wittVariables p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (wittVariables p (fun _ : ι => m + 1) K l).coeff j =
      X (⟨(l, j), hj'⟩ : WittCoordIdx fun _ : ι => m + 1) from dite_eq_left hj']
  have h := variable_mem (R := K) (fun v : WittCoordIdx (fun _ : ι => m + 1) =>
      -(digitWeight p (m + 1) Finset.univ v : ℤ)) ⟨(l, j), hj'⟩
  have hw : (-(digitWeight (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) =
      -1 * (p : ℤ) ^ j := by
    simp [digitWeight]
  rwa [hw] at h

private theorem coeff_mem_weightAtMost_of_digitFiltration {m : ℕ}
    {P : WittCoordinatePolynomial K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ weightAtMost p (fun _ : ι => m + 1) K 1 γ := by
  have h := weightAtMost_of_filtration (p := p) (fun _ => le_rfl) hP
  simp only [indicator_univ] at h
  exact mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hx

private theorem coeff_mem_weightAtMost_of_degreeBound {m : ℕ}
    {z : WittVector p (WittCoordinatePolynomial K fun _ : ι => m + 1)} {c : ℕ}
    (hz : DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z)
    {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ weightAtMost p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  coeff_mem_weightAtMost_of_digitFiltration (hz l (Nat.le_of_lt_succ hl))
    (le_of_eq (by push_cast; ring))

private theorem coeff_mem_exactWeight_of_two_sided_filtration {m : ℕ}
    {z : WittVector p (WittCoordinatePolynomial K fun _ : ι => m + 1)}
    (hu : DegreeBound (digitFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : DegreeBound (weightFiltration K fun v : WittCoordIdx (fun _ : ι => m + 1) =>
        -(digitWeight p (m + 1) Finset.univ v : ℤ)) (-1) m z)
    {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ exactWeight p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := hu l (Nat.le_of_lt_succ hl)
  have h2 := hd l (Nat.le_of_lt_succ hl)
  rw [show (1 : ℤ) * (p : ℤ) ^ l = ((p ^ l : ℕ) : ℤ) by push_cast; ring] at h1
  rw [show (-1 : ℤ) * (p : ℤ) ^ l = -((p ^ l : ℕ) : ℤ) by push_cast; ring] at h2
  have h1' := mem_weightFiltration.1 h1
  have h2' := mem_weightFiltration.1 h2
  refine mem_exactWeight_iff.2 fun a ha => ?_
  have hUpper : Finsupp.weight (digitWeight (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ) a ≤ p ^ l := by
    have := h1' a ha
    rwa [weight_cast, Int.ofNat_le] at this
  have hLower : p ^ l ≤ Finsupp.weight (digitWeight (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ) a := by
    have := h2' a ha
    have he : Finsupp.weight (fun v : WittCoordIdx (fun _ : ι => m + 1) =>
        -(digitWeight p (m + 1) Finset.univ v : ℤ)) a =
        -(Finsupp.weight (digitWeight (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ) a : ℤ) := by
      simp only [Finsupp.weight_apply, Finsupp.sum, smul_neg, Finset.sum_neg_distrib, nsmul_eq_mul]
      push_cast
      rfl
    rw [he] at this
    exact Int.ofNat_le.1 (by linarith)
  have hw : Finsupp.weight (digitWeight p (m + 1) Finset.univ) a = p ^ l := le_antisymm hUpper hLower
  have h3 := scaled_weight_eq (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
    (fun _ => le_rfl) Finset.univ a
  simp only [indicator_univ, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end SubstitutionCorrection61139

section UnitPoints61139

variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

-- Project 11 · P.M61139 · lines 121–460
private theorem isUnit_map_matrix_det (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (hDet : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0)
    (i : Fin d) (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (hDet i f)

theorem inverseMappedMatrix_det_coeff_zero_ne_zero'
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (hDet : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0)
    (i : Fin d) (f : Fin q) :
    (inverseMappedMatrix p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (PrimeFieldClosure p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (isUnit_map_matrix_det p N q d σ B hDet i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold inverseMappedMatrix at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

open Classical in
private theorem unitInvRowCombination_degreeBound (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) (k : Fin N) :
    DegreeBound (digitFiltration p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (PrimeFieldClosure p) (auxWittDepth N q t + 1) Finset.univ) 1 (auxWittDepth N q t)
      (unitInvRowCombination p N q d t M i g a k) := by
  classical
  exact degreeBound_sum_wittMap_C_mul _ (fun c => constant_mem _ c) _ _ fun b =>
    degreeBound_wittVariables_digitFiltration _ _

theorem unitInvRowCombination_coeff_mem (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) (k : Fin N) {l : ℕ}
    (hl : l < auxWittDepth N q t + 1) :
    (unitInvRowCombination p N q d t M i g a k).coeff l ∈
      weightAtMost p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (auxWittDepth N q t + 1)) := by
  classical
  have h := coeff_mem_weightAtMost_of_degreeBound (c := 1) (unitInvRowCombination_degreeBound p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem wittMatrixFamily_coeff_mem {K : Type} [Field K] {m : ℕ}
    (B : Matrix (Fin N) (Fin N) (WittVector p K)) (k : Fin N) {l : ℕ} (hl : l < m + 1) :
    (wittMatrixFamily p K m N B k).coeff l ∈
      weightAtMost p (fun _ : Fin N => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have h := coeff_mem_weightAtMost_of_degreeBound (c := 1)
    (degreeBound_sum_wittMap_C_mul _ (fun c => constant_mem _ c) (B k) _ fun b =>
      degreeBound_wittVariables_digitFiltration (p := p) (K := K) m b) hl
  rwa [Nat.cast_one, one_mul] at h

theorem unitFormRowCombination_coeff_mem (i : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) (j : Fin N) {l : ℕ}
    (hl : l < auxWittDepth N q t + 1) :
    (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a j).coeff l ∈
      weightAtMost p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (auxWittDepth N q t + 1)) := by
  classical
  have h := coeff_mem_weightAtMost_of_degreeBound (c := 1)
    (degreeBound_sum_wittMap_C_mul _ (fun c => constant_mem _ c) a _ fun b =>
      degreeBound_wittVariables_digitFiltration (p := p) (K := PrimeFieldClosure p)
        (ι := ElimVar N q d × Fin d) _ (ElimVar.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem unitRelCorrectionBase_coeff_mem (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) (j : Fin N) {l : ℕ}
    (hl : l < auxWittDepth N q t + 1) :
    (unitRelCorrectionBase p N q d t σ B M i g a j).coeff l ∈
      exactWeight p (fun _ : ElimEqIdx N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (auxWittDepth N q t + 1)) := by
  classical
  exact coeff_mem_exactWeight_of_two_sided_filtration
    (degreeBound_sum_wittMap_C_mul _ (fun c => constant_mem _ c) _ _ fun k =>
      degreeBound_sum_wittMap_C_mul _ (fun c => constant_mem _ c) a _ fun b =>
        degreeBound_wittVariables_digitFiltration (p := p) (K := PrimeFieldClosure p)
          (ι := ElimEqIdx N q d × Fin d) _ _)
    (degreeBound_sum_wittMap_C_mul _ (fun c => constant_mem _ c) _ _ fun k =>
      degreeBound_sum_wittMap_C_mul _ (fun c => constant_mem _ c) a _ fun b =>
        degreeBound_wittVariables_negDigitFiltration (p := p) (K := PrimeFieldClosure p)
          (ι := ElimEqIdx N q d × Fin d) _ _) hl

private theorem wittMap_evalWitt_sum_wittMap_C_mul {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ]
    (dep : ι → ℕ) (dep' : ι' → ℕ) (z : WittFamily p ι (WittCoordinatePolynomial K dep'))
    (c : κ → WittVector p K) (w : κ → WittVector p (WittCoordinatePolynomial K dep)) :
    WittVector.map (evalWitt K dep z : WittCoordinatePolynomial K dep →+* WittCoordinatePolynomial K dep')
        (∑ b, WittVector.map (C : K →+* WittCoordinatePolynomial K dep) (c b) * w b) =
      ∑ b, WittVector.map (C : K →+* WittCoordinatePolynomial K dep') (c b) *
        WittVector.map (evalWitt K dep z : WittCoordinatePolynomial K dep →+* WittCoordinatePolynomial K dep')
          (w b) := by
  simp only [map_sum, map_mul, wittMap_evalWitt_wittMap_C_eq, MvPolynomial.algebraMap_eq]

theorem unitInvScaledFamily_coeff_mem (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) (j : Fin N) {l : ℕ}
    (hl : l < auxWittDepth N q t + 1) :
    (unitInvScaledFamily p N q d t σ B M i g a j).coeff l ∈
      weightAtMost p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p) 1
        ((auxPowerParam N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (auxWittDepth N q t + 1))) := by
  classical
  have hz : DegreeBound (digitFiltration p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (PrimeFieldClosure p) (auxWittDepth N q t + 1) Finset.univ)
      ((auxPowerParam N q t + 1 : ℕ) : ℤ) (auxWittDepth N q t)
      (unitInvScaledFamily p N q d t σ B M i g a j) := by
    simp only [unitInvScaledFamily, wittMatrixFamily, mapFamily, AlgHom.toRingHom_eq_coe,
      wittMap_evalWitt_sum_wittMap_C_mul]
    exact degreeBound_sum_wittMap_C_mul _ (fun c => constant_mem _ c) _ _ fun k =>
      degreeBound_wittMap_evalWitt _ _ _
        ((((degreeBound_wittVariables_digitFiltration (p := p) (K := PrimeFieldClosure p)
            (auxWittDepth N q t) (ElimVar.unitDenom g k, i)).pow (auxPowerParam N q t)).mul
          (unitInvRowCombination_degreeBound p N q d t M i g a k)).congr (by push_cast; ring))
  have h := coeff_mem_weightAtMost_of_degreeBound hz hl
  push_cast at h
  exact h

private theorem sum_mul_eq_transformed_sum_add_remainder {A : Type} [CommRing A] {N n : ℕ}
    (c : Fin N → A) (β : Fin N → Fin N → A) (s sInv : A) (u : Fin N → A)
    (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A) (j : Fin N)
    (hm : s * sInv = 1) (hInv : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u k * ∑ b, s * a b * y' k b) +
      ∑ k, c k * s * ∑ b, a b * (sInv * ∑ l, β k l * y b l - u k * y' k b) := by
  have h1 : ∀ k, c k * (u k * ∑ b, s * a b * y' k b) +
      c k * s * ∑ b, a b * (sInv * ∑ l, β k l * y b l - u k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u k * (s * a b * y' k b)) +
        c k * s * (a b * (sInv * ∑ l, β k l * y b l - u k * y' k b)) =
        a b * ∑ l, c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u k * ∑ b, s * a b * y' k b) = ∑ b, c k * (u k * (s * a b * y' k b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * s * ∑ b, a b * (sInv * ∑ l, β k l * y b l - u k * y' k b) =
        ∑ b, c k * s * (a b * (sInv * ∑ l, β k l * y b l - u k * y' k b)) := by
      rw [Finset.mul_sum]
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h2 b
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ l, ∑ k, c k * β k l * y b l = (if j = l then 1 else 0) * y b l := by
    intro l
    rw [← Finset.sum_mul, hInv l]
  simp only [h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem unitFormRelationFamily_unitRelCoordVar
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i : Fin d) (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)
        (unitRelCoordVar N q d g k b, i) =
      (M : WittVector p (WittCoordinatePolynomial (PrimeFieldClosure p)
          fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)) ^ auxPowerParam N q t *
          ∑ l, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (σ i (B g k l)) *
            wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
              (PrimeFieldClosure p) (ElimVar.y b l, i) -
        wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (ElimVar.unitDenom g k, i) ^ auxPowerParam N q t *
          wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (ElimVar.unitCoord g k b, i) := by
  simp only [unitFormRelationFamily, unitFormSystem, unitFormElimEquations, unitRelCoordVar,
    linearFormPoly, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X, eval₂_sum,
    RingHom.comp_apply, ← MvPolynomial.coe_eval₂Hom, map_intCast]

private theorem truncate_unitInvScaledFamily_eq
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (auxWittDepth N q t + 1) (unitInvScaledFamily p N q d t σ B M i g a j) =
      WittVector.truncate (auxWittDepth N q t + 1) (∑ k,
        WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (inverseMappedMatrix p N q d σ B i g j k) *
        (wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (ElimVar.unitDenom g k, i) ^ auxPowerParam N q t *
          ∑ b, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (unitScaleInv p N q t M) *
            WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (a b) *
            wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
              (PrimeFieldClosure p) (ElimVar.unitCoord g k b, i))) := by
  simp only [unitInvScaledFamily, wittMatrixFamily, mapFamily, AlgHom.toRingHom_eq_coe,
    wittMap_evalWitt_sum_wittMap_C_mul]
  simp only [map_sum (WittVector.truncate _), map_mul (WittVector.truncate _),
    truncate_wittMap_evalWitt_variables, unitInvRowCombination, map_mul (WittVector.map _)]

private theorem truncate_unitRelCorrectionFamily_eq
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (auxWittDepth N q t + 1)
        (unitRelCorrectionFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i g a j) =
      WittVector.truncate (auxWittDepth N q t + 1) (∑ k,
        WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (inverseMappedMatrix p N q d σ B i g j k) *
        WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (unitScaleInv p N q t M) *
        ∑ b, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (a b) *
          ((M : WittVector p (WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)) ^ auxPowerParam N q t *
            ∑ l, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
                fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (σ i (B g k l)) *
              wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
                (PrimeFieldClosure p) (ElimVar.y b l, i) -
            wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
                (PrimeFieldClosure p) (ElimVar.unitDenom g k, i) ^ auxPowerParam N q t *
              wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
                (PrimeFieldClosure p) (ElimVar.unitCoord g k b, i))) := by
  have h1 : WittVector.truncate (auxWittDepth N q t + 1)
        (unitRelCorrectionFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i g a j) =
      WittVector.truncate (auxWittDepth N q t + 1)
        (∑ k, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (inverseMappedMatrix p N q d σ B i g j k * unitScaleInv p N q t M) *
          ∑ b, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (a b) *
            unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)
              (unitRelCoordVar N q d g k b, i)) := by
    simp only [unitRelCorrectionFamily, unitRelCorrectionBase, mapFamily, AlgHom.toRingHom_eq_coe,
      map_sum, map_mul, wittMap_evalWitt_wittMap_C_eq, MvPolynomial.algebraMap_eq,
      truncate_wittMap_evalWitt_variables]
  have h2 : (∑ k, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (inverseMappedMatrix p N q d σ B i g j k * unitScaleInv p N q t M) *
      ∑ b, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
          fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (a b) *
        unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)
          (unitRelCoordVar N q d g k b, i)) =
      ∑ k, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
          fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (inverseMappedMatrix p N q d σ B i g j k) *
      WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
          fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (unitScaleInv p N q t M) *
      ∑ b, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
          fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (a b) *
        ((M : WittVector p (WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)) ^ auxPowerParam N q t *
          ∑ l, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (σ i (B g k l)) *
            wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
              (PrimeFieldClosure p) (ElimVar.y b l, i) -
          wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
              (PrimeFieldClosure p) (ElimVar.unitDenom g k, i) ^ auxPowerParam N q t *
            wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
              (PrimeFieldClosure p) (ElimVar.unitCoord g k b, i)) := by
    simp only [map_mul, unitFormRelationFamily_unitRelCoordVar]
  rw [h1, h2]

theorem truncate_unitFormRowCombination_eq_add_correction
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (hM : ¬ (p : ℤ) ∣ M) (hDet : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0)
    (i : Fin d) (g : Fin q) (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) (j : Fin N) :
    WittVector.truncate (auxWittDepth N q t + 1)
        (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a j) =
      WittVector.truncate (auxWittDepth N q t + 1)
        ((unitInvScaledFamily p N q d t σ B M i g a +
          unitRelCorrectionFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i g a) j) := by
  have : CharP (PrimeFieldClosure p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (PrimeFieldClosure p)).injective p
  have hM0 : (M : WittVector p (PrimeFieldClosure p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (PrimeFieldClosure p)).coeff 0 = (M : PrimeFieldClosure p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p M).1 h0)
  have hm : WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (unitScaleInv p N q t M) *
      (M : WittVector p (WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)) ^ auxPowerParam N q t = 1 := by
    have h1 : unitScaleInv p N q t M * (M : WittVector p (PrimeFieldClosure p)) ^ auxPowerParam N q t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ hM0).pow _)
    have h2 := congrArg (WittVector.map (p := p)
      (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have hInv : ∀ l, ∑ k, WittVector.map (C : PrimeFieldClosure p →+*
          WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (inverseMappedMatrix p N q d σ B i g j k) *
        WittVector.map (C : PrimeFieldClosure p →+*
          WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (σ i (B g k l)) =
      if j = l then 1 else 0 := by
    intro l
    have hinv : inverseMappedMatrix p N q d σ B i g * (B g).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_map_matrix_det p N q d σ B hDet i g)
    have h := congrArg (fun A => WittVector.map
      (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a j =
      (∑ k, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (inverseMappedMatrix p N q d σ B i g j k) *
        (wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p) (ElimVar.unitDenom g k, i) ^ auxPowerParam N q t *
          ∑ b, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (unitScaleInv p N q t M) *
            WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (a b) *
            wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
              (PrimeFieldClosure p) (ElimVar.unitCoord g k b, i))) +
      (∑ k, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (inverseMappedMatrix p N q d σ B i g j k) *
        WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (unitScaleInv p N q t M) *
        ∑ b, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
            fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (a b) *
          ((M : WittVector p (WittCoordinatePolynomial (PrimeFieldClosure p)
              fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)) ^ auxPowerParam N q t *
            ∑ l, WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
                fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (σ i (B g k l)) *
              wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
                (PrimeFieldClosure p) (ElimVar.y b l, i) -
            wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
                (PrimeFieldClosure p) (ElimVar.unitDenom g k, i) ^ auxPowerParam N q t *
              wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
                (PrimeFieldClosure p) (ElimVar.unitCoord g k b, i))) := by
    simp only [unitFormRowCombination]
    exact sum_mul_eq_transformed_sum_add_remainder
      (fun k => WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (inverseMappedMatrix p N q d σ B i g j k))
      (fun k l => WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (σ i (B g k l)))
      (WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (unitScaleInv p N q t M))
      ((M : WittVector p (WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)) ^ auxPowerParam N q t)
      (fun k => wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (PrimeFieldClosure p) (ElimVar.unitDenom g k, i) ^ auxPowerParam N q t)
      (fun b => WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (a b))
      (fun b l => wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (PrimeFieldClosure p) (ElimVar.y b l, i))
      (fun k b => wittVariables p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (PrimeFieldClosure p) (ElimVar.unitCoord g k b, i))
      j hm hInv
  rw [key, Pi.add_apply, map_add, map_add, truncate_unitInvScaledFamily_eq,
    truncate_unitRelCorrectionFamily_eq]

open Classical in
private theorem unitRelCorrectionBase_degreeBound (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) (j : Fin N) :
    DegreeBound (digitFiltration p (fun _ : ElimEqIdx N q d × Fin d => auxWittDepth N q t + 1)
      (PrimeFieldClosure p) (auxWittDepth N q t + 1) Finset.univ) 1 (auxWittDepth N q t)
      (unitRelCorrectionBase p N q d t σ B M i g a j) := by
  classical
  exact degreeBound_sum_wittMap_C_mul _ (fun c => constant_mem _ c) _ _ fun k =>
    degreeBound_sum_wittMap_C_mul _ (fun c => constant_mem _ c) a _ fun b =>
      degreeBound_wittVariables_digitFiltration _ _

open Classical in
private theorem unitFormRelationFamily_unitRelCoordVar_degreeBound
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i : Fin d) (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    DegreeBound (digitFiltration p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (PrimeFieldClosure p) (auxWittDepth N q t + 1) Finset.univ)
      ((auxPowerParam N q t + 1 : ℕ) : ℤ) (auxWittDepth N q t)
      (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)
        (unitRelCoordVar N q d g k b, i)) := by
  classical
  rw [unitFormRelationFamily_unitRelCoordVar, sub_eq_add_neg]
  have hM' : DegreeBound (digitFiltration p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (PrimeFieldClosure p) (auxWittDepth N q t + 1) Finset.univ) 0 (auxWittDepth N q t)
      (M : WittVector p (WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : PrimeFieldClosure p →+*
      WittCoordinatePolynomial (PrimeFieldClosure p)
        fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)) M]
    exact degreeBound_wittMap_C_poly _ (fun c => constant_mem _ c) _ _
  have h1 := (hM'.pow (auxPowerParam N q t)).mul (degreeBound_sum_wittMap_C_mul _ (fun c => constant_mem _ c)
    (fun l => σ i (B g k l)) _ fun l =>
      degreeBound_wittVariables_digitFiltration (p := p) (K := PrimeFieldClosure p)
        (auxWittDepth N q t) (ElimVar.y b l, i))
  have h2 := ((degreeBound_wittVariables_digitFiltration (p := p) (K := PrimeFieldClosure p)
      (ι := ElimVar N q d × Fin d) (auxWittDepth N q t) (ElimVar.unitDenom g k, i)).pow
    (auxPowerParam N q t)).mul
    (degreeBound_wittVariables_digitFiltration (p := p) (K := PrimeFieldClosure p)
      (ι := ElimVar N q d × Fin d) (auxWittDepth N q t) (ElimVar.unitCoord g k b, i))
  refine (h1.mono filtration_mono ?_).add (h2.mono filtration_mono ?_).neg
  · push_cast; omega
  · push_cast; omega

theorem unitRelCorrectionFamily_coeff_mem (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p)) (j : Fin N) {l : ℕ}
    (hl : l < auxWittDepth N q t + 1) :
    (unitRelCorrectionFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i g a j).coeff l ∈
      weightAtMost p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p) 1
        ((auxPowerParam N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (auxWittDepth N q t + 1))) := by
  classical
  have hz : DegreeBound (digitFiltration p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (PrimeFieldClosure p) (auxWittDepth N q t + 1) Finset.univ)
      ((auxPowerParam N q t + 1 : ℕ) : ℤ) (auxWittDepth N q t)
      (unitRelCorrectionFamily p N q d t σ B frameSel M M₀ s j₁ j₂ i g a j) := by
    simp only [unitRelCorrectionFamily, unitRelCorrectionBase, mapFamily, AlgHom.toRingHom_eq_coe,
      wittMap_evalWitt_sum_wittMap_C_mul]
    exact degreeBound_sum_wittMap_C_mul _ (fun c => constant_mem _ c) _ _ fun k =>
      degreeBound_sum_wittMap_C_mul _ (fun c => constant_mem _ c) a _ fun b =>
        degreeBound_wittMap_evalWitt _ _ _
          (unitFormRelationFamily_unitRelCoordVar_degreeBound p N q d t σ B frameSel M M₀ s j₁ j₂ i g k b)
  have h := coeff_mem_weightAtMost_of_degreeBound hz hl
  push_cast at h
  exact h

end UnitPoints61139

/-! ## Unit-Form Combination & Product Membership (`P.M22292`) -/

section UnitProduct22292

variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

-- Project 11 · P.M22292 · lines 249–357
theorem evalWitt_unitFormRowCombination_mem_weightAtMost (i : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    {P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => auxWittDepth N q t + 1}
    {γ : ℝ} (hP : P ∈ exactWeight p _ _ 1 γ) :
    evalWitt (PrimeFieldClosure p) (fun _ : Fin N => auxWittDepth N q t + 1)
        (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a) P ∈
      weightAtMost p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p) 1 γ := by
  classical
  have hz : ∀ j, DegreeBound (digitFiltration p
      (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (PrimeFieldClosure p) (auxWittDepth N q t + 1) Finset.univ) 1 (auxWittDepth N q t)
      (unitFormRowCombination p N q d (auxWittDepth N q t + 1) i a j) := by
    intro j
    refine DegreeBound.sum fun b _ => ?_
    have h1 : DegreeBound (digitFiltration p
        (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (PrimeFieldClosure p) (auxWittDepth N q t + 1) Finset.univ) 0 (auxWittDepth N q t)
        (WittVector.map (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p)
          fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (a b)) :=
      fun j' _ => by
        rw [WittVector.map_coeff, zero_mul]
        exact filtration_constant _
    have h2 := Membership.variableWeight (p := p) (K := PrimeFieldClosure p)
      (dep := fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (n := auxWittDepth N q t + 1) Finset.univ (ElimVar.y b j, i) (auxWittDepth N q t)
    exact (h1.mul h2).congr (by simp)
  simpa using weight_of_substitution (fun _ => le_rfl) hz (exactWeight_implies_upper_bound hP)

theorem unitFormScaledEval_mem_weightAtMost (i : Fin d)
    (a : Fin (N - 1) → WittVector p (PrimeFieldClosure p))
    {P : WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : Fin N => auxWittDepth N q t + 1}
    {γ : ℝ} (hP : P ∈ exactWeight p _ _ 1 γ) :
    unitFormScaledEval p N q d t (auxWittDepth N q t + 1) i a P ∈
      weightAtMost p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) (PrimeFieldClosure p) 1
        (auxInitialExponent N q d t + γ) := by
  classical
  exact mul_mem_weightAtMost (liftForm_X_pow_mem_weightAtMost (auxWittDepth N q t) _ _)
    (evalWitt_unitFormRowCombination_mem_weightAtMost i a hP)

theorem prod_mem_unitFormNullSpace_sup_relationSpace (hd : 1 ≤ d)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) {wDs : ℝ} (hDs : 0 ≤ wDs)
    (hk1 : (d : ℝ) * unitFormEvalWeightBound N q d t ≤ auxPrimeCutoff N q d t u)
    (hk2 : (d : ℝ) * (auxInitialExponent N q d t + unitFormEvalWeightBound N q d t) ≤
      auxPrimeCutoff N q d t u)
    (x r : Fin d → WittCoordinatePolynomial (PrimeFieldClosure p)
      fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
    (hr1 : ∀ i, r i ∈ weightAtMost p _ _ 1 (unitFormEvalWeightBound N q d t))
    (hr2 : ∀ i, r i ∈ weightAtMost p _ _ (fun x => auxVarWeight N q d t c h' x.1)
      (auxStageTargetWeight N q d t u h' 0 / d))
    (hxr : ∀ i, x i - r i ∈
      relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
        (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) *
      weightAtMost p _ _ 1 (unitFormEvalWeightBound N q d t))
    (hxd : ∀ i, x i ∈
      (Submodule.span (PrimeFieldClosure p)
          {liftForm p _ (PrimeFieldClosure p) (X (ElimVar.prodScale, i)) ^
            auxInitialExponent N q d t} ⊔
        relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
          (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1))) *
      weightAtMost p _ _ 1 (unitFormEvalWeightBound N q d t))
    (hxg : ∀ i, x i ∈ weightAtMost p _ _ 1 (auxInitialExponent N q d t + wDs)) :
    ∏ i, x i ∈
      (unitFormNullSpace p N q d σ (auxWittDepth N q t + 1)
          (auxPrimeCutoff N q d t u) (unitFormSystem N q d t R B frameSel M M₀ s j₁ j₂)
          (auxVarWeight N q d t c h') (auxStageTargetWeight N q d t u h')
          (auxStageExponent N q d t u) 1 ⊔
        relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
          (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1))) *
      weightAtMost p _ _ 1 (d * (auxInitialExponent N q d t + wDs + unitFormEvalWeightBound N q d t)) := by
  classical
  have hT0 : (0 : ℝ) ≤ auxInitialExponent N q d t := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ unitFormEvalWeightBound N q d t := Nat.cast_nonneg _
  have hd0 : (d : ℝ) ≠ 0 := by have : 0 < d := hd; positivity
  have hA : ∀ i : Fin d, Submodule.span (PrimeFieldClosure p)
      {liftForm p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p)
        (X (ElimVar.prodScale, i)) ^ auxInitialExponent N q d t} ≤
      weightAtMost p _ _ 1 (auxInitialExponent N q d t : ℝ) := by
    intro i
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact liftForm_X_pow_mem_weightAtMost (auxWittDepth N q t) _ (auxInitialExponent N q d t)
  have hy : ∀ i, r i ∈
      Submodule.span (PrimeFieldClosure p)
        {liftForm p (fun _ : ElimVar N q d × Fin d =>
            auxWittDepth N q t + 1) (PrimeFieldClosure p)
          (X (ElimVar.prodScale, i)) ^ auxInitialExponent N q d t} *
        weightAtMost p _ _ 1 (unitFormEvalWeightBound N q d t : ℝ) ⊔
      relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
        (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) *
        weightAtMost p _ _ 1 (unitFormEvalWeightBound N q d t : ℝ) := by
    intro i
    have h1 := hxd i
    rw [Submodule.sup_mul] at h1
    have e : r i = x i - (x i - r i) := by ring
    rw [e]
    exact sub_mem h1 (Submodule.mem_sup_right (hxr i))
  have key := (prod_mem_prod_mul_sup_mul
    (relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
      (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)))
    _ r (a := (unitFormEvalWeightBound N q d t : ℝ)) (b := (unitFormEvalWeightBound N q d t : ℝ))
    (c := (unitFormEvalWeightBound N q d t : ℝ)) (e := (auxInitialExponent N q d t : ℝ))
    (β := (auxInitialExponent N q d t : ℝ) + (unitFormEvalWeightBound N q d t : ℝ))
    le_rfl (by linarith) (by linarith) hA hy hr1 Finset.univ).2
  rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
  have hNull : ∏ i, r i ∈
      unitFormNullSpace p N q d σ (auxWittDepth N q t + 1)
        (auxPrimeCutoff N q d t u) (unitFormSystem N q d t R B frameSel M M₀ s j₁ j₂)
        (auxVarWeight N q d t c h') (auxStageTargetWeight N q d t u h')
        (auxStageExponent N q d t u) 1 := by
    simp only [unitFormNullSpace, nullFiltration, bot_sup_eq, sup_bot_eq]
    refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, Submodule.mem_iInf _ |>.2 fun _ => ?_⟩
    · exact mem_weightAtMost_of_le
        (prod_mem_weightAtMost_sum' _ _ (fun _ => (unitFormEvalWeightBound N q d t : ℝ)) fun i _ => hr1 i)
        (by simpa using hk1)
    · refine mem_weightAtMost_of_le
        (prod_mem_weightAtMost_sum' _ _ (fun _ => auxStageTargetWeight N q d t u h' 0 / d)
          fun i _ => hr2 i) ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by field_simp)
    · exact SetLike.le_def.1 (sup_le
        (Submodule.mul_le.2 fun u hu v hv =>
          Submodule.mul_mem_mul (Submodule.mem_sup_left hu) (weightAtMost_le_of_le hk1 hv))
        (Submodule.mul_le.2 fun u hu v hv =>
          Submodule.mul_mem_mul (Submodule.mem_sup_right hu) (weightAtMost_le_of_le hk2 hv))) key
  have hdiff := prod_sub_prod_mem_mul_weightAtMost
    (relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
      (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)))
    x r 0 (fun _ => (auxInitialExponent N q d t : ℝ) + wDs + (unitFormEvalWeightBound N q d t : ℝ))
    Finset.univ (fun _ _ => by linarith)
    (fun i _ => mem_mul_weightAtMost_of_le _ (hxr i) (by linarith))
    (fun i _ => mem_weightAtMost_of_le (hxg i) (by linarith))
    (fun i _ => mem_weightAtMost_of_le (hr1 i) (by linarith))
  have e : ∏ i, x i = (∏ i, x i - ∏ i, r i) + ∏ i, r i := by ring
  rw [e]
  refine add_mem ?_ ?_
  · exact mul_mem_mul_of_le le_sup_right (weightAtMost_le_of_le (le_of_eq (by
      rw [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))) hdiff
  · exact mem_mul_weightAtMost_of_mem _ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      (Submodule.mem_sup_left hNull)

end UnitProduct22292

/-! ## Unit-Form Weight Budgets and Lifted Minor Relations (`P.M18780`) -/

-- Project 11 · P.M18780 · lines 8–101
theorem unitForm_weight_budget_ineqs {N q d t u : ℕ} (_hN : 2 ≤ N) (hd : 1 ≤ d) :
    d * unitFormEvalWeightBound N q d t ≤ auxPrimeCutoff N q d t u ∧
    d * (auxInitialExponent N q d t + unitFormEvalWeightBound N q d t) ≤ auxPrimeCutoff N q d t u ∧
    d * (auxInitialExponent N q d t + auxPolyDegreeBound N q d t + unitFormEvalWeightBound N q d t) +
        d * minorIdealWeightBound N (auxWittDepth N q t) (auxPolyDegreeBound N q d t) +
        d * auxMinorDegreeBound N q d t ≤
      unitFormHalfCutoff N q d t u ∧
    d * ((N + 1) * auxMinorDegreeBound N q d t) +
        d * (auxInitialExponent N q d t + auxMinorDegreeBound N q d t) ≤
      unitFormHalfCutoff N q d t u ∧
    auxMinorDegreeBound N q d t ≤ auxPrimeCutoff N q d t u ∧
    auxPowerParam N q t ≤ auxPrimeCutoff N q d t u ∧
    1 ≤ auxPrimeCutoff N q d t u := by
  obtain ⟨S, hS⟩ : ∃ S, S = N + q + d + t + u + auxWittDepth N q t + auxPowerParam N q t +
      frameHeightScale N q d t + auxInitialExponent N q d t + auxScaleExponent N q d t +
      auxTotalShiftBound N q t + auxPolyDegreeBound N q d t + auxMinorDegreeBound N q d t +
      auxStageWeightGap N q d t u + auxStageWeight N q d t u (d + 1) +
      auxStageExponentNext N q d t u (d + 1) + auxLargeWeightBound N q d t +
      auxUnitIndexCard N q t + 10 := ⟨_, rfl⟩
  have hk : auxPrimeCutoff N q d t u = S ^ 8 := by rw [hS]; rfl
  have hkHalf : unitFormHalfCutoff N q d t u = S ^ 8 / 2 := by rw [← hk]; rfl
  have h10S : 10 ≤ S := by omega
  have hNS : N ≤ S := by omega
  have hdS : d ≤ S := by omega
  have hTS : auxInitialExponent N q d t ≤ S := by omega
  have hBS : auxPolyDegreeBound N q d t ≤ S := by omega
  have hDS : auxMinorDegreeBound N q d t ≤ S := by omega
  have hmS : auxWittDepth N q t ≤ S := by omega
  have hrS : auxPowerParam N q t ≤ S := by omega
  have hA1 : 1 ≤ frameHeightScale N q d t := by unfold frameHeightScale; omega
  have hGap : auxInitialExponent N q d t * (auxScaleExponent N q d t + 1) ≤ auxStageWeightGap N q d t u := by
    unfold auxStageWeightGap
    have h1 : auxInitialExponent N q d t * (auxScaleExponent N q d t + 1) ≤
        2 * auxInitialExponent N q d t *
            (2 * frameHeightScale N q d t * auxScaleExponent N q d t + 2 * frameHeightScale N q d t) +
          auxInitialExponent N q d t + 2 * auxMinorDegreeBound N q d t * N := by
      have hSc : auxScaleExponent N q d t ≤
          2 * frameHeightScale N q d t * auxScaleExponent N q d t + 2 * frameHeightScale N q d t := by
        have : auxScaleExponent N q d t ≤ frameHeightScale N q d t * auxScaleExponent N q d t :=
          Nat.le_mul_of_pos_left _ hA1
        rw [mul_assoc]
        omega
      have h1b : auxInitialExponent N q d t * (auxScaleExponent N q d t + 1) ≤
          auxInitialExponent N q d t *
              (2 * frameHeightScale N q d t * auxScaleExponent N q d t + 2 * frameHeightScale N q d t) +
            auxInitialExponent N q d t := by
        rw [mul_add, mul_one]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hSc) _
      have h2b : auxInitialExponent N q d t *
            (2 * frameHeightScale N q d t * auxScaleExponent N q d t + 2 * frameHeightScale N q d t) ≤
          2 * auxInitialExponent N q d t *
            (2 * frameHeightScale N q d t * auxScaleExponent N q d t + 2 * frameHeightScale N q d t) :=
        Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by norm_num))
      omega
    have h2 : 1 ≤ d * N * (u + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc _ ≤ _ := h1
      _ ≤ _ := Nat.le_mul_of_pos_left _ h2
  have hbase : auxInitialExponent N q d t * (auxScaleExponent N q d t + 1) +
      auxPolyDegreeBound N q d t + auxTotalShiftBound N q t + auxUnitIndexCard N q t + 4 ≤ S := by omega
  have hEvalBound : unitFormEvalWeightBound N q d t ≤ S ^ 4 := Nat.pow_le_pow_left hbase 4
  have hMinorWeight : minorIdealWeightBound N (auxWittDepth N q t) (auxPolyDegreeBound N q d t) ≤
      4 * S * (S + 1) * (S + S + 1) := by
    have e : minorHeightExpBound (auxWittDepth N q t) (auxPolyDegreeBound N q d t) =
        auxMinorDegreeBound N q d t := rfl
    unfold minorIdealWeightBound
    rw [e]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hNS) (by omega)) (by omega)
  have hS4 : 10 * S ^ 4 ≤ S ^ 5 := by rw [pow_succ' S 4]; exact Nat.mul_le_mul_right _ h10S
  have hS3 : 10 * S ^ 3 ≤ S ^ 4 := by rw [pow_succ' S 3]; exact Nat.mul_le_mul_right _ h10S
  have hS2 : 10 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ' S 2]; exact Nat.mul_le_mul_right _ h10S
  have hS58 : 1000 * S ^ 5 ≤ S ^ 8 := by
    have h3 : 1000 ≤ S ^ 3 := by simpa using Nat.pow_le_pow_left h10S 3
    calc 1000 * S ^ 5 ≤ S ^ 3 * S ^ 5 := Nat.mul_le_mul_right _ h3
      _ = S ^ 8 := by ring
  have hS8 : S ≤ S ^ 8 := Nat.le_self_pow (by norm_num) S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hk]
    calc d * unitFormEvalWeightBound N q d t ≤ S * S ^ 4 := Nat.mul_le_mul hdS hEvalBound
      _ = S ^ 5 := by ring
      _ ≤ S ^ 8 := by
        linarith only [hS4, hS3, hS2, hS58, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
          Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]
    calc d * (auxInitialExponent N q d t + unitFormEvalWeightBound N q d t) ≤ S * (S + S ^ 4) :=
          Nat.mul_le_mul hdS (by omega)
      _ = S ^ 2 + S ^ 5 := by ring
      _ ≤ S ^ 8 := by
        linarith only [hS4, hS3, hS2, hS58, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
          Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hkHalf, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * (auxInitialExponent N q d t + auxPolyDegreeBound N q d t +
        unitFormEvalWeightBound N q d t) ≤ S * (S + S + S ^ 4) := Nat.mul_le_mul hdS (by omega)
    have h2 : d * minorIdealWeightBound N (auxWittDepth N q t) (auxPolyDegreeBound N q d t) ≤
        S * (4 * S * (S + 1) * (S + S + 1)) := Nat.mul_le_mul hdS hMinorWeight
    have h3 : d * auxMinorDegreeBound N q d t ≤ S * S := Nat.mul_le_mul hdS hDS
    have e : (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 =
        2 * S ^ 5 + 16 * S ^ 4 + 24 * S ^ 3 + 14 * S ^ 2 := by ring
    calc _ ≤ (S * (S + S + S ^ 4) + S * (4 * S * (S + 1) * (S + S + 1)) + S * S) * 2 :=
          Nat.mul_le_mul_right 2 (add_le_add (add_le_add h1 h2) h3)
      _ = _ := e
      _ ≤ S ^ 8 := by
        linarith only [hS4, hS3, hS2, hS58, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
          Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hkHalf, Nat.le_div_iff_mul_le (by norm_num)]
    have h1 : d * ((N + 1) * auxMinorDegreeBound N q d t) ≤ S * ((S + 1) * S) :=
      Nat.mul_le_mul hdS (Nat.mul_le_mul (by omega) hDS)
    have h2 : d * (auxInitialExponent N q d t + auxMinorDegreeBound N q d t) ≤ S * (S + S) :=
      Nat.mul_le_mul hdS (by omega)
    have e : (S * ((S + 1) * S) + S * (S + S)) * 2 = 2 * S ^ 3 + 6 * S ^ 2 := by ring
    calc _ ≤ (S * ((S + 1) * S) + S * (S + S)) * 2 := Nat.mul_le_mul_right 2 (add_le_add h1 h2)
      _ = _ := e
      _ ≤ S ^ 8 := by
        linarith only [hS4, hS3, hS2, hS58, Nat.zero_le (S ^ 5), Nat.zero_le (S ^ 4),
          Nat.zero_le (S ^ 3), Nat.zero_le (S ^ 2)]
  · rw [hk]; exact hDS.trans hS8
  · rw [hk]; exact hrS.trans hS8
  · rw [hk]; exact (by omega : 1 ≤ S).trans hS8

section UnitLiftedMinorRelations

variable {p : ℕ} [Fact p.Prime] {N q d t u : ℕ} {R : Type} [CommRing R]

-- Project 11 · P.M18780 · lines 106–292
omit [Fact p.Prime] in
private theorem liftForm_C' {K : Type} [Field K] {κ : Type} [Fintype κ] [DecidableEq κ]
    (dep : κ → ℕ) (c : K) : liftForm p dep K (C c) = C c := by
  rw [← algebraMap_eq, AlgHom.commutes, algebraMap_eq]

private theorem map_rename_minorDetPoly {K : Type} [Field K] (φ : R →+* K) (i : Fin d) (j : Fin N) :
    map φ (rename (fun l : ElimVar N q d => (l, i))
        (minorDetPoly (N := N) (q := q) (d := d) R j)) =
      minorDetVarPoly K (fun b j' => (ElimVar.y b j', i)) j := by
  rw [minorDetPoly, minorDetVarPoly, map_mul, map_mul, map_pow, map_pow, map_neg, map_neg,
    map_one, map_one, AlgHom.map_det, RingHom.map_det]
  congr 2
  ext b i'
  simp

theorem unitForm_lifted_minor_relations_mem (hR : UnitFormLiftedRelationMembership)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p))) (B : Fin q → Matrix (Fin N) (Fin N) R)
    (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (hk : 1 ≤ auxPrimeCutoff N q d t u) :
    liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (PrimeFieldClosure p)
        (C (M₀ : PrimeFieldClosure p) *
            minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁ -
          X (ElimVar.gcdVal, i) * X (ElimVar.detOne, i)) ∈
      relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
        (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) ∧
    liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (PrimeFieldClosure p)
        (C (M₀ : PrimeFieldClosure p) *
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂ +
              C (s : PrimeFieldClosure p) *
                minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁) -
          X (ElimVar.gcdVal, i) * X (ElimVar.detTwo, i)) ∈
      relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
        (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) := by
  have key := fun x => hR N q d t u p R σ B frameSel M M₀ s j₁ j₂ x i hk
  constructor
  · convert key (.inr (.inr (.inr (.inr 1)))) using 2
    simp [unitFormSystem, unitFormElimEquations, map_rename_minorDetPoly]
  · convert key (.inr (.inr (.inr (.inr 2)))) using 2
    simp [unitFormSystem, unitFormElimEquations, map_rename_minorDetPoly]

theorem unitForm_shearBinaryForm_sub_lifted_minor_mem (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (i : Fin d)
    (h1 : liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (PrimeFieldClosure p)
        (C (M₀ : PrimeFieldClosure p) *
            minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁ -
          X (ElimVar.gcdVal, i) * X (ElimVar.detOne, i)) ∈
      relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
        (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)))
    (h2 : liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (PrimeFieldClosure p)
        (C (M₀ : PrimeFieldClosure p) *
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂ +
              C (s : PrimeFieldClosure p) *
                minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁) -
          X (ElimVar.gcdVal, i) * X (ElimVar.detTwo, i)) ∈
      relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
        (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)))
    (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) {δ : ℕ} (hh : h.IsHomogeneous δ) :
    liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) ^ δ *
        aeval
          ![liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (ElimVar.detOne, i)),
            liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
              (PrimeFieldClosure p) (X (ElimVar.detTwo, i))]
          (shearBinaryForm (s : PrimeFieldClosure p) h) -
      C (M₀ : PrimeFieldClosure p) ^ δ *
        liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p)
          (aeval
            ![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁,
              minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂] h) ∈
      relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
          (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)) *
        weightAtMost p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p) 1 (δ * ((N : ℝ) + 1)) := by
  classical
  rw [map_sub, map_mul, map_mul, liftForm_C'] at h1
  rw [map_sub, map_mul, map_mul, map_add, map_mul, liftForm_C', liftForm_C'] at h2
  have hLiftAeval : liftForm p
      (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (PrimeFieldClosure p)
      (aeval
        ![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁,
          minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂] h) =
      aeval
        ![liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁),
          liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂)] h := by
    rw [← AlgHom.comp_apply, comp_aeval]
    have e : (fun j => liftForm p
        (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (PrimeFieldClosure p)
        ((![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁,
            minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂] :
          Fin 2 → MvPolynomial _ (PrimeFieldClosure p)) j)) =
        ![liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁),
          liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
            (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂)] := by
      funext j
      fin_cases j <;> rfl
    rw [e]
  rw [aeval_shearBinaryForm, hLiftAeval, ← aeval_smul_isHomogeneous hh, ← aeval_smul_isHomogeneous hh]
  have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
    have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
    linarith
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hX1 : ∀ l, liftForm p
      (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (PrimeFieldClosure p) (X l) ∈
      weightAtMost p (fun _ : ElimVar N q d × Fin d =>
        auxWittDepth N q t + 1) (PrimeFieldClosure p) 1 1 :=
    fun l => liftForm_X_mem_weightAtMost_one (p := p) (K := PrimeFieldClosure p) (auxWittDepth N q t) l
  refine mem_mul_weightAtMost_of_le _ (aeval_sub_aeval_mem_mul_weightAtMost (b := 0) (c := (N : ℝ) + 1) _ _ _
    (by positivity) ?_ ?_ ?_ h hh.totalDegree_le) (by simp)
  · intro j
    let dep : ElimVar N q d × Fin d → ℕ :=
      fun _ => auxWittDepth N q t + 1
    fin_cases j
    · refine mem_mul_weightAtMost_of_mem _ le_rfl ?_
      show liftForm p dep (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) *
            liftForm p dep (PrimeFieldClosure p) (X (ElimVar.detOne, i)) -
          C (M₀ : PrimeFieldClosure p) * liftForm p dep (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁) ∈ _
      have e : liftForm p dep (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) *
            liftForm p dep (PrimeFieldClosure p) (X (ElimVar.detOne, i)) -
          C (M₀ : PrimeFieldClosure p) * liftForm p dep (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁) =
          -(C (M₀ : PrimeFieldClosure p) * liftForm p dep (PrimeFieldClosure p)
              (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁) -
            liftForm p dep (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) *
              liftForm p dep (PrimeFieldClosure p) (X (ElimVar.detOne, i))) := by ring
      rw [e]
      exact neg_mem h1
    · refine mem_mul_weightAtMost_of_mem _ le_rfl ?_
      show liftForm p dep (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) *
            (liftForm p dep (PrimeFieldClosure p) (X (ElimVar.detTwo, i)) -
              algebraMap (PrimeFieldClosure p) _ (s : PrimeFieldClosure p) *
                liftForm p dep (PrimeFieldClosure p) (X (ElimVar.detOne, i))) -
          C (M₀ : PrimeFieldClosure p) * liftForm p dep (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂) ∈ _
      have e : liftForm p dep (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) *
            (liftForm p dep (PrimeFieldClosure p) (X (ElimVar.detTwo, i)) -
              algebraMap (PrimeFieldClosure p) _ (s : PrimeFieldClosure p) *
                liftForm p dep (PrimeFieldClosure p) (X (ElimVar.detOne, i))) -
          C (M₀ : PrimeFieldClosure p) * liftForm p dep (PrimeFieldClosure p)
            (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂) =
          -(C (M₀ : PrimeFieldClosure p) * (liftForm p dep (PrimeFieldClosure p)
                (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂) +
              C (s : PrimeFieldClosure p) * liftForm p dep (PrimeFieldClosure p)
                (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁)) -
            liftForm p dep (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) *
              liftForm p dep (PrimeFieldClosure p) (X (ElimVar.detTwo, i))) +
          (s : PrimeFieldClosure p) • (C (M₀ : PrimeFieldClosure p) * liftForm p dep (PrimeFieldClosure p)
              (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁) -
            liftForm p dep (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) *
              liftForm p dep (PrimeFieldClosure p) (X (ElimVar.detOne, i))) := by
        rw [Algebra.smul_def, algebraMap_eq]
        ring
      rw [e]
      exact add_mem (neg_mem h2) (Submodule.smul_mem _ _ h1)
  · intro j
    fin_cases j
    · show liftForm p _ (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) *
          liftForm p _ (PrimeFieldClosure p) (X (ElimVar.detOne, i)) ∈ _
      exact mem_weightAtMost_of_le (mul_mem_weightAtMost (hX1 _) (hX1 _)) (by linarith)
    · show liftForm p _ (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) *
          (liftForm p _ (PrimeFieldClosure p) (X (ElimVar.detTwo, i)) -
            algebraMap (PrimeFieldClosure p) _ (s : PrimeFieldClosure p) *
              liftForm p _ (PrimeFieldClosure p) (X (ElimVar.detOne, i))) ∈ _
      rw [← Algebra.smul_def]
      exact mem_weightAtMost_of_le
        (mul_mem_weightAtMost (hX1 _) (sub_mem (hX1 _) (Submodule.smul_mem _ _ (hX1 _)))) (by linarith)
  · intro j
    fin_cases j
    · show C (M₀ : PrimeFieldClosure p) * liftForm p _ (PrimeFieldClosure p)
          (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁) ∈ _
      exact mem_weightAtMost_of_le
        (mul_mem_weightAtMost (C_mem_weightAtMost_of_nonneg le_rfl _)
          (liftForm_minorDetVarPoly_mem_weightAtMost (auxWittDepth N q t) N _ j₁))
        (by linarith)
    · show C (M₀ : PrimeFieldClosure p) * liftForm p _ (PrimeFieldClosure p)
          (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂) ∈ _
      exact mem_weightAtMost_of_le
        (mul_mem_weightAtMost (C_mem_weightAtMost_of_nonneg le_rfl _)
          (liftForm_minorDetVarPoly_mem_weightAtMost (auxWittDepth N q t) N _ j₂))
        (by linarith)

-- Project 11 · P.M18780 · lines 294–495
theorem mem_weightAtLeast_of_le' {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [Field K] {ω : ι → ℝ} {x y : ℝ} {Q : WittCoordinatePolynomial K dep}
    (hQ : Q ∈ weightAtLeast p dep K ω x) (h : y ≤ x) : Q ∈ weightAtLeast p dep K ω y :=
  mem_weightAtLeast_iff.2 fun a ha => h.trans (mem_weightAtLeast_iff.1 hQ a ha)

theorem liftForm_aeval_eq' {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (dep : ι → ℕ) {K : Type} [Field K] (f : Fin 2 → MvPolynomial ι K) (h : MvPolynomial (Fin 2) K) :
    liftForm p dep K (aeval f h) = aeval (fun j => liftForm p dep K (f j)) h := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem unitForm_shear_product_mem (hN : 2 ≤ N)
    (σ : Fin d → (R →+* WittVector p (PrimeFieldClosure p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (frameSel : Fin d → Fin q) (M M₀ : ℤ) (s : ℕ)
    (j₁ j₂ : Fin N) (c : Fin d → Fin N → ℝ) (h' : ℝ) (hR : UnitFormLiftedRelationMembership)
    (hk : 1 ≤ auxPrimeCutoff N q d t u)
    (h : Fin d → MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : Fin d → ℕ)
    (hhom : ∀ i, (h i).IsHomogeneous (δ i)) (hle : ∀ i, δ i ≤ auxMinorDegreeBound N q d t) {δ₁ : ℝ}
    (hAux : ∏ i, liftForm p
        (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
        (PrimeFieldClosure p) (X (ElimVar.powScale, i)) ^ auxInitialExponent N q d t *
        liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p)
          (aeval
            ![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁,
              minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂]
            (h i)) ∈
      (unitFormNullSpace p N q d σ (auxWittDepth N q t + 1)
          (auxPrimeCutoff N q d t u) (unitFormSystem N q d t R B frameSel M M₀ s j₁ j₂)
          (auxVarWeight N q d t c h') (auxStageTargetWeight N q d t u h')
          (auxStageExponent N q d t u) 1 ⊔
        relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
          (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1))) *
        weightAtMost p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p) 1 δ₁) :
    unitFormLiftedProd p N q d t *
        unitFormLiftedBinaryProd p N q d t (fun i => shearBinaryForm (s : PrimeFieldClosure p) (h i)) ∈
      (unitFormNullSpace p N q d σ (auxWittDepth N q t + 1)
          (auxPrimeCutoff N q d t u) (unitFormSystem N q d t R B frameSel M M₀ s j₁ j₂)
          (auxVarWeight N q d t c h') (auxStageTargetWeight N q d t u h')
          (auxStageExponent N q d t u) 1 ⊔
        relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
          (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1))) *
        weightAtMost p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p) 1
          (max (δ₁ + d * auxMinorDegreeBound N q d t)
            (0 + d * ((N + 1) * auxMinorDegreeBound N q d t) +
              d * (auxInitialExponent N q d t + auxMinorDegreeBound N q d t))) := by
  classical
  have hRel := fun i => unitForm_lifted_minor_relations_mem hR σ B frameSel M M₀ s j₁ j₂ i hk
  have hX1 : ∀ l, liftForm p
      (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (PrimeFieldClosure p) (X l) ∈
      weightAtMost p (fun _ : ElimVar N q d × Fin d =>
        auxWittDepth N q t + 1) (PrimeFieldClosure p) 1 1 :=
    fun l => liftForm_X_mem_weightAtMost_one (p := p) (K := PrimeFieldClosure p) (auxWittDepth N q t) l
  have hD0 : (0 : ℝ) ≤ auxMinorDegreeBound N q d t := Nat.cast_nonneg _
  have hT0 : (0 : ℝ) ≤ auxInitialExponent N q d t := Nat.cast_nonneg _
  have hN2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hDelta : ∀ i, (δ i : ℝ) ≤ auxMinorDegreeBound N q d t := fun i => by exact_mod_cast hle i
  have hProd1 : unitFormLiftedProd p N q d t =
      ∏ i, liftForm p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p) (X (ElimVar.powScale, i)) ^
          auxInitialExponent N q d t *
        liftForm p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) ^
          auxMinorDegreeBound N q d t := by
    simp only [unitFormLiftedProd, map_prod, map_mul, map_pow]
  have hProd2 : unitFormLiftedBinaryProd p N q d t (fun i => shearBinaryForm (s : PrimeFieldClosure p) (h i)) =
      ∏ i, aeval (fun j => liftForm p
          (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p)
          ((![X (ElimVar.detOne, i), X (ElimVar.detTwo, i)] :
            Fin 2 → MvPolynomial _ (PrimeFieldClosure p)) j))
        (shearBinaryForm (s : PrimeFieldClosure p) (h i)) := by
    simp only [unitFormLiftedBinaryProd, map_prod, liftForm_aeval_eq']
  have eA : ∀ i, (fun j => liftForm p
      (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
      (PrimeFieldClosure p)
      ((![X (ElimVar.detOne, i), X (ElimVar.detTwo, i)] :
        Fin 2 → MvPolynomial _ (PrimeFieldClosure p)) j)) =
      ![liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.detOne, i)),
        liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.detTwo, i))] := by
    intro i; funext j; fin_cases j <;> rfl
  simp only [eA] at hProd2
  rw [hProd1, hProd2, ← Finset.prod_mul_distrib]
  have eT : ∀ i, liftForm p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p) (X (ElimVar.powScale, i)) ^
          auxInitialExponent N q d t *
        liftForm p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) ^
          auxMinorDegreeBound N q d t *
        aeval
          ![liftForm p (fun _ : ElimVar N q d × Fin d =>
              auxWittDepth N q t + 1) (PrimeFieldClosure p) (X (ElimVar.detOne, i)),
            liftForm p (fun _ : ElimVar N q d × Fin d =>
              auxWittDepth N q t + 1) (PrimeFieldClosure p) (X (ElimVar.detTwo, i))]
          (shearBinaryForm (s : PrimeFieldClosure p) (h i)) =
      (liftForm p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p) (X (ElimVar.powScale, i)) ^
          auxInitialExponent N q d t *
        liftForm p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) ^
          (auxMinorDegreeBound N q d t - δ i)) *
      (liftForm p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) ^ δ i *
        aeval
          ![liftForm p (fun _ : ElimVar N q d × Fin d =>
              auxWittDepth N q t + 1) (PrimeFieldClosure p) (X (ElimVar.detOne, i)),
            liftForm p (fun _ : ElimVar N q d × Fin d =>
              auxWittDepth N q t + 1) (PrimeFieldClosure p) (X (ElimVar.detTwo, i))]
          (shearBinaryForm (s : PrimeFieldClosure p) (h i))) := by
    intro i
    have e : liftForm p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) ^
          auxMinorDegreeBound N q d t =
        liftForm p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) ^
          (auxMinorDegreeBound N q d t - δ i) *
        liftForm p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) ^ δ i := by
      rw [← pow_add, Nat.sub_add_cancel (hle i)]
    rw [e]; ring
  rw [Finset.prod_congr rfl fun i _ => eT i, Finset.prod_mul_distrib]
  set α : Fin d → WittCoordinatePolynomial (PrimeFieldClosure p)
      (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) :=
    fun i => liftForm p _ (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) ^ δ i *
      aeval
        ![liftForm p _ (PrimeFieldClosure p) (X (ElimVar.detOne, i)),
          liftForm p _ (PrimeFieldClosure p) (X (ElimVar.detTwo, i))]
        (shearBinaryForm (s : PrimeFieldClosure p) (h i)) with hα
  set β : Fin d → WittCoordinatePolynomial (PrimeFieldClosure p)
      (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) :=
    fun i => C (M₀ : PrimeFieldClosure p) ^ δ i *
      liftForm p _ (PrimeFieldClosure p)
        (aeval
          ![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁,
            minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂]
          (h i)) with hβ
  set P1 : Fin d → WittCoordinatePolynomial (PrimeFieldClosure p)
      (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1) :=
    fun i => liftForm p _ (PrimeFieldClosure p) (X (ElimVar.powScale, i)) ^
        auxInitialExponent N q d t *
      liftForm p _ (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) ^
        (auxMinorDegreeBound N q d t - δ i) with hP1
  have hαMem : ∀ i, α i ∈ weightAtMost p _ (PrimeFieldClosure p) 1
      (((N : ℝ) + 1) * auxMinorDegreeBound N q d t) := by
    intro i
    have h1 := aeval_mem_weightAtMost_of_totalDegree (p := p) (ω := 1)
      ![liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.detOne, i)),
        liftForm p (fun _ : ElimVar N q d × Fin d => auxWittDepth N q t + 1)
          (PrimeFieldClosure p) (X (ElimVar.detTwo, i))]
      zero_le_one (fun j => by fin_cases j <;> exact hX1 _)
      (shearBinaryForm (s : PrimeFieldClosure p) (h i))
      (shearBinaryForm_isHomogeneous _ (hhom i)).totalDegree_le
    refine mem_weightAtMost_of_le (mul_mem_weightAtMost
      (liftForm_X_pow_mem_weightAtMost (auxWittDepth N q t) _ (δ i)) h1) ?_
    nlinarith [hDelta i, Nat.cast_nonneg (α := ℝ) (δ i)]
  have hβMem : ∀ i, β i ∈ weightAtMost p _ (PrimeFieldClosure p) 1
      (((N : ℝ) + 1) * auxMinorDegreeBound N q d t) := by
    intro i
    have h1 := aeval_mem_weightAtMost_of_totalDegree (p := p) (ω := 1)
      (fun j => liftForm p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p)
        ((![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁,
            minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂] :
          Fin 2 → MvPolynomial _ (PrimeFieldClosure p)) j))
      (Nat.cast_nonneg (N - 1))
      (fun j => by
        fin_cases j
        · show liftForm p (fun _ : ElimVar N q d × Fin d =>
              auxWittDepth N q t + 1) (PrimeFieldClosure p)
              (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁) ∈ _
          exact liftForm_minorDetVarPoly_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
            (auxWittDepth N q t) N _ j₁
        · show liftForm p (fun _ : ElimVar N q d × Fin d =>
              auxWittDepth N q t + 1) (PrimeFieldClosure p)
              (minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂) ∈ _
          exact liftForm_minorDetVarPoly_mem_weightAtMost (p := p) (K := PrimeFieldClosure p)
            (auxWittDepth N q t) N _ j₂)
      (h i) (hhom i).totalDegree_le
    rw [← liftForm_aeval_eq'] at h1
    have hN1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      have : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    refine mem_weightAtMost_of_le (mul_mem_weightAtMost
      (pow_mem_weightAtMost (C_mem_weightAtMost_of_nonneg le_rfl (M₀ : PrimeFieldClosure p)) (δ i)) h1) ?_
    have : (δ i : ℝ) * ((N - 1 : ℕ) : ℝ) ≤ auxMinorDegreeBound N q d t * ((N : ℝ) + 1) :=
      mul_le_mul (hDelta i) hN1 (Nat.cast_nonneg _) hD0
    nlinarith
  have hdiff := prod_sub_prod_mem_mul_weightAtMost
    (relationSpace p (PrimeFieldClosure p) (auxWittDepth N q t + 1) (auxPrimeCutoff N q d t u)
      (unitFormRelationFamily p N q d t σ B frameSel M M₀ s j₁ j₂ (auxWittDepth N q t + 1)))
    α β 0 (fun _ : Fin d => ((N : ℝ) + 1) * (auxMinorDegreeBound N q d t : ℝ)) Finset.univ
    (fun _ _ => mul_nonneg (by linarith) hD0)
    (fun i _ => mem_mul_weightAtMost_of_le _ (unitForm_shearBinaryForm_sub_lifted_minor_mem hN σ B frameSel M M₀ s
        j₁ j₂ i (hRel i).1 (hRel i).2 (h i) (hhom i)) (by nlinarith [hDelta i]))
    (fun i _ => hαMem i) (fun i _ => hβMem i)
  have hP1Prod : ∏ i, P1 i ∈ weightAtMost p _ (PrimeFieldClosure p) 1
      (∑ _i : Fin d, ((auxInitialExponent N q d t : ℝ) + auxMinorDegreeBound N q d t)) :=
    prod_mem_weightAtMost_sum' _ _ _ fun i _ => mem_weightAtMost_of_le
      (mul_mem_weightAtMost (liftForm_X_pow_mem_weightAtMost (auxWittDepth N q t) _ _)
        (liftForm_X_pow_mem_weightAtMost (auxWittDepth N q t) _ _))
      (by
        have : ((auxMinorDegreeBound N q d t - δ i : ℕ) : ℝ) ≤ auxMinorDegreeBound N q d t :=
          Nat.cast_le.2 (Nat.sub_le _ _)
        linarith)
  have hSumConst : ∀ x : ℝ, ∑ _i : Fin d, x = d * x := fun x => by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hSumConst] at hP1Prod hdiff
  have e2 : (∏ i, P1 i) * ∏ i, α i = (∏ i, P1 i) * (∏ i, α i - ∏ i, β i) +
      (∏ i, (C (M₀ : PrimeFieldClosure p) ^ δ i *
          liftForm p _ (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) ^
            (auxMinorDegreeBound N q d t - δ i))) *
        ∏ i, liftForm p _ (PrimeFieldClosure p) (X (ElimVar.powScale, i)) ^
            auxInitialExponent N q d t *
          liftForm p _ (PrimeFieldClosure p)
            (aeval
              ![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁,
                minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂]
              (h i)) := by
    have : (∏ i, P1 i) * ∏ i, β i =
        (∏ i, (C (M₀ : PrimeFieldClosure p) ^ δ i *
            liftForm p _ (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) ^
              (auxMinorDegreeBound N q d t - δ i))) *
          ∏ i, liftForm p _ (PrimeFieldClosure p) (X (ElimVar.powScale, i)) ^
              auxInitialExponent N q d t *
            liftForm p _ (PrimeFieldClosure p)
              (aeval
                ![minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₁,
                  minorDetVarPoly (PrimeFieldClosure p) (fun b j' => (ElimVar.y b j', i)) j₂]
                (h i)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by simp only [hP1, hβ]; ring
    rw [mul_sub, this]; ring
  rw [e2]
  refine add_mem ?_ ?_
  · exact mul_mem_mul_of_le le_sup_right (weightAtMost_le_of_le (le_max_of_le_right (le_of_eq (by ring))))
      (mul_mem_mul_weightAtMost_left _ hP1Prod hdiff)
  · have hQ : ∏ i, (C (M₀ : PrimeFieldClosure p) ^ δ i *
          liftForm p (fun _ : ElimVar N q d × Fin d =>
              auxWittDepth N q t + 1) (PrimeFieldClosure p) (X (ElimVar.gcdVal, i)) ^
            (auxMinorDegreeBound N q d t - δ i)) ∈
        weightAtMost p (fun _ : ElimVar N q d × Fin d =>
          auxWittDepth N q t + 1) (PrimeFieldClosure p) 1 (∑ _i : Fin d, (auxMinorDegreeBound N q d t : ℝ)) :=
      prod_mem_weightAtMost_sum' _ _ _ fun i _ => mem_weightAtMost_of_le
        (mul_mem_weightAtMost (pow_mem_weightAtMost (C_mem_weightAtMost_of_nonneg le_rfl _) (δ i))
          (liftForm_X_pow_mem_weightAtMost (auxWittDepth N q t) _ _))
        (by
          have : ((auxMinorDegreeBound N q d t - δ i : ℕ) : ℝ) ≤ auxMinorDegreeBound N q d t :=
            Nat.cast_le.2 (Nat.sub_le _ _)
          simp only [mul_zero, zero_add]; linarith)
    rw [hSumConst] at hQ
    exact mem_mul_weightAtMost_of_le _ (mul_mem_mul_weightAtMost_left _ hQ hAux) (le_max_left _ _)

end UnitLiftedMinorRelations

end EffectiveSubspaceReading
