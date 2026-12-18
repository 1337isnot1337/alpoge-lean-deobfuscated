/- Reading edition
Defines torus-conjugated transvections indexed by t in PrimeFieldClosure p (1 at 0)
with homomorphism in u, torus conjugation, and X.ζ action. For i ≤ m, a ≠ b, s + t
≠ 0, ComplementaryUnitApprox yields stable_cocycle on X.ζ (twistedBlock i a b 0).
-/

module

public import P.CoordinateModels.C.ComplementaryUnitShearApproximation
import P.CoordinateModels.F.FourPointTorusCancellation

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : EquivariantGaussianEmbedding m Ω κ) {ι : Type}

namespace EquivariantGaussianEmbedding
open Classical in
def torusConjugate (a : ℕ) (u : LevelVector p m) (D : ℕ) (t : PrimeFieldClosure p) : ValPreservingAut (Ω.Sub Unit) :=
  if h : t = 0 then 1 else unitAction2 ((X.coordGrading a).tor p D (Units.mk0 t h))⁻¹ * X.a (transvectionElem a u) *
    unitAction2 ((X.coordGrading a).tor p D (Units.mk0 t h))
theorem torusConjugate_zero (a : ℕ) (u : LevelVector p m) (D : ℕ) : X.torusConjugate a u D 0 = 1 := dite_eq_left rfl
private theorem torusConjugate_unit (a : ℕ) (u : LevelVector p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.torusConjugate a u D t = unitAction2 ((X.coordGrading a).tor p D t)⁻¹ * X.a (transvectionElem a u) *
        unitAction2 ((X.coordGrading a).tor p D t) := by
  rw [torusConjugate, dite_eq_right t.ne_zero, Units.mk0_val]
theorem torusConjugate_zero_vector (a D : ℕ) (t : PrimeFieldClosure p) : X.torusConjugate a 0 D t = 1 := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · exact X.torusConjugate_zero a 0 D
  · rw [torusConjugate_unit, transvectionElem_zero, map_one, mul_one, map_inv, inv_mul_cancel]
theorem torusConjugate_add (a : ℕ) (u u' : LevelVector p m) (D : ℕ) (t : PrimeFieldClosure p) :
    X.torusConjugate a (u + u') D t = X.torusConjugate a u D t * X.torusConjugate a u' D t := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · simp only [torusConjugate_zero, mul_one]
  · simp only [torusConjugate_unit, transvectionElem_add, map_mul, map_inv unitAction2]
    group
theorem torusConjugate_conj_mul (a : ℕ) (u : LevelVector p m) (D : ℕ) (r : (PrimeFieldClosure p)ˣ) (t : PrimeFieldClosure p) :
    unitAction2 ((X.coordGrading a).tor p D r)⁻¹ * X.torusConjugate a u D t * unitAction2 ((X.coordGrading a).tor p D r) =
        X.torusConjugate a u D (r * t) := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [mul_zero, torusConjugate_zero, mul_one, map_inv, inv_mul_cancel]
  · rw [← Units.val_mul, mul_comm r t]
    simp only [torusConjugate_unit, map_mul, map_inv unitAction2]
    group
private theorem torusConjugate_smul_zeta (a : ℕ) (u : LevelVector p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) {N :
    Condition p m} (h : isTame N)
    (hN : SplitsByLevel (Finsupp.single a 1) N) :
    X.torusConjugate a u D t • X.ζ N = unitAction2 ((X.coordGrading a).tor p D t)⁻¹ • X.ζ (modularAction (transvectionElem a u) N) := by
  rw [torusConjugate_unit, mul_smul, mul_smul, PairedCoordinateShears.tor_smul_eq_of_cancels (n :=
      X.coordGrading a) (X.gradingOf_cancels_zeta h hN), X.action_smul_zeta _ h]
theorem torusConjugate_smul_of_le_hyp (a : ℕ) (u : LevelVector p m) (D : ℕ) (t : PrimeFieldClosure p) {N :
    Condition p m} (h : isTame N) (hN : N ≤ hyp 1 a) :
    X.torusConjugate a u D t • X.ζ N = X.ζ N := by
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [torusConjugate_zero, one_smul]
  · rw [X.torusConjugate_smul_zeta a u D t h (PairedCoordinateShears.homogeneous_single_of_le_hyp hN),
      PairedCoordinateShears.shear_fix_of_le_hyp u hN]
    exact PairedCoordinateShears.inv_tor_smul_eq_of_cancels (X.gradingOf_cancels_zeta h
        (PairedCoordinateShears.homogeneous_single_of_le_hyp hN)) D t

variable {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b)
include h in
private theorem torusConjugate_smul_twisted (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : X.torusConjugate a
    (basisVector b) D t • X.ζ (twistedBlock i a b 0) = X.inverseTorusTranslate i a b 1 D t ∧
    (X.torusConjugate a (basisVector b) D t)⁻¹ • X.ζ (twistedBlock i a b 0) = X.inverseTorusTranslate i a b (-1) D t := by
  have key : ∀ q, X.torusConjugate a (q • basisVector b) D t • X.ζ (twistedBlock i a b 0) =
      X.inverseTorusTranslate i a b q D t := fun q => by
    rw [X.torusConjugate_smul_zeta _ _ _ _ (.inl (PairedCoordinateShears.twistedBlock_fg _ _ _ _))
        (PairedCoordinateShears.homogeneous_twistedBlock_zero _), PairedCoordinateShears.shear_twistedBlock h,
        zero_add, inverseTorusTranslate]
  refine ⟨by simpa only [one_smul] using key 1, ?_⟩
  rw [← key, neg_smul, one_smul, inv_eq_of_mul_eq_one_right]
  rw [← torusConjugate_add, add_neg_cancel, torusConjugate_zero_vector]
private theorem twisted_mul_unit (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (PrimeFieldClosure p)ˣ) :
    X.inverseTorusTranslate i a b s D (t * r) = unitAction2 ((X.coordGrading a).tor p D r)⁻¹ • X.inverseTorusTranslate i a b s D t := by
  simp only [inverseTorusTranslate, map_mul, mul_inv_rev, mul_smul]
include hi h
set_option linter.unusedSectionVars false in
theorem graded_of_isUnit {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) : X.levelCompatible (Finsupp.single a 1)
    (twistedBlock i a b s) := PairedCoordinateShears.graded_of_isUnit X h hs
theorem complementary_unit_approx : X.ComplementaryUnitApprox i a b := PairedCoordinateShears.complementary_unit_approx X hi h
private theorem stable_cocycle_units (s t r : ι → (PrimeFieldClosure p)ˣ) (hr : ∀ x, (s x : PrimeFieldClosure p) + t x = r x) :
    UniformGeometricApprox p (fun D x => ((X.torusConjugate a (basisVector b) D (t x))⁻¹ * X.torusConjugate a
        (basisVector b) D (r x) * (X.torusConjugate a (basisVector b) D (s x))⁻¹) •
      X.ζ (twistedBlock i a b 0)) fun _ _ => X.ζ (twistedBlock i a b 0) := by
  have one : ∀ x, ((s x / r x : (PrimeFieldClosure p)ˣ) : PrimeFieldClosure p) + (t x / r x : (PrimeFieldClosure p)ˣ) = 1 := fun x => by
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, ← add_div, hr, div_self (r x).ne_zero]
  have base := (((X.complementary_unit_approx hi h).comp fun _ x => ⟨(s x / r x, t x / r x), one x⟩).smul
    fun D x => unitAction2 ((X.coordGrading a).tor p D (r x))⁻¹).smul fun D x => (X.torusConjugate a (basisVector b) D (t x))⁻¹
  refine (UniformGeometricApprox.of_eq2 fun D x => ?_).trans (base.trans (.of_eq2 fun D x => ?_))
  · have e := X.twisted_mul_unit (i := i) (a := a) (b := b) (-1) D (r x) (s x / r x)
    rw [div_mul_cancel] at e
    rw [mul_smul, mul_smul, (X.torusConjugate_smul_twisted h D (s x)).2, e, X.torusConjugate_unit a _ D (r x),
        mul_smul, mul_smul, map_inv unitAction2,
      smul_inv_smul]
  · rw [← twisted_mul_unit, div_mul_cancel, ← (X.torusConjugate_smul_twisted h D (t x)).1, inv_smul_smul]
theorem stable_cocycle (s t : ι → PrimeFieldClosure p) (hst : ∀ x, s x + t x ≠ 0) :
    UniformGeometricApprox p (fun D x => ((X.torusConjugate a (basisVector b) D (t x))⁻¹ * X.torusConjugate a
        (basisVector b) D (s x + t x) * (X.torusConjugate a (basisVector b) D (s x))⁻¹) •
      X.ζ (twistedBlock i a b 0)) fun _ _ => X.ζ (twistedBlock i a b 0) := by
  refine UniformGeometricApprox.of_finite_fibers2 (fun x => s x = 0 ∨ t x = 0) fun J => ?_
  by_cases hJ : J
  · refine .of_eq2 fun D x => ?_
    rcases x.2.mpr hJ with e | e <;> simp [e, torusConjugate_zero]
  · have ne : ∀ x : {x // (s x = 0 ∨ t x = 0) = J}, s x ≠ 0 ∧ t x ≠ 0 := fun x => not_or.1 fun e => hJ (x.2.mp e)
    exact X.stable_cocycle_units hi h (fun x => .mk0 _ (ne x).1) (fun x => .mk0 _ (ne x).2) (fun x => .mk0 _ (hst x))
      fun _ => rfl
end EquivariantGaussianEmbedding

end AuxiliaryTheory.CoordinateModels
