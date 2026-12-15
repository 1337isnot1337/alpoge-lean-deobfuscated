/- Reading edition
Defines transvections conjugated by floor-scaled torus actions, proving additivity,
triviality at zero, rescaling under conjugation, fixed submodules, and asymptotic packing
of the cocycle defect on twisted blocks.
-/

module

public import P.CoordinateModels.I.InverseTorusTranslateApproxPart2
import P.CoordinateModels.A.AuxiliaryTwistCancellationForSlopeBlocksPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : TorusOrbits m Ω κ) {ι : Type}

namespace TorusOrbits
open Classical in
def indicatorWeight (a : ℕ) (u : LevelVector p m) (D : ℕ) (t : PrimeFieldClosure p) : ValPreservingAut (Ω.Sub Unit) :=
  if h : t = 0 then 1 else unitAction2 ((X.coordGrading a).tor p D (Units.mk0 t h))⁻¹ * X.a (transvectionElem a u) *
    unitAction2 ((X.coordGrading a).tor p D (Units.mk0 t h))
theorem torusConjugate_zero (a : ℕ) (u : LevelVector p m) (D : ℕ) : X.indicatorWeight a u D 0 = 1 := dif_pos rfl
private theorem torusConjugate_unit (a : ℕ) (u : LevelVector p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.indicatorWeight a u D t =
      unitAction2 ((X.coordGrading a).tor p D t)⁻¹ * X.a (transvectionElem a u) * unitAction2 ((X.coordGrading a).tor p D t) := by
  rw [indicatorWeight, dif_neg t.ne_zero, Units.mk0_val]
theorem torusConjugate_zero_vector (a D : ℕ) (t : PrimeFieldClosure p) : X.indicatorWeight a 0 D t = 1 := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t <;> simp [torusConjugate_zero, torusConjugate_unit, transvectionElem_zero]
theorem torusConjugate_add (a : ℕ) (u u' : LevelVector p m) (D : ℕ) (t : PrimeFieldClosure p) :
    X.indicatorWeight a (u + u') D t = X.indicatorWeight a u D t * X.indicatorWeight a u' D t := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t <;> simp [torusConjugate_zero, torusConjugate_unit, transvectionElem_add]
  group
theorem torusConjugate_conj_mul (a : ℕ) (u : LevelVector p m) (D : ℕ) (r : (PrimeFieldClosure p)ˣ) (t : PrimeFieldClosure p) :
    unitAction2 ((X.coordGrading a).tor p D r)⁻¹ * X.indicatorWeight a u D t * unitAction2 ((X.coordGrading a).tor p D r) =
      X.indicatorWeight a u D (r * t) := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t
  · simp [torusConjugate_zero]
  rw [← Units.val_mul, mul_comm r t, torusConjugate_unit, torusConjugate_unit]
  simp only [map_mul, mul_inv_rev, map_inv]
  group
private theorem torusConjugate_smul_zeta (a : ℕ) (u : LevelVector p m) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) {N : Condition p m} (h : isTame N)
    (hN : PositivelyHomogeneous (Finsupp.single a 1) N) :
    X.indicatorWeight a u D t • X.ζ N = unitAction2 ((X.coordGrading a).tor p D t)⁻¹ • X.ζ (modularAction (transvectionElem a u) N) := by
  rw [torusConjugate_unit, mul_smul, mul_smul, PairedCoordinateShears.tor_smul_eq_of_cancels (n := X.coordGrading a) (X.gradingOf_cancels_zeta h hN),
    X.action_smul_zeta _ h]
theorem torusConjugate_smul_of_le_hyp (a : ℕ) (u : LevelVector p m) (D : ℕ) (t : PrimeFieldClosure p) {N : Condition p m} (h : isTame N)
    (hN : N ≤ hyp 1 a) : X.indicatorWeight a u D t • X.ζ N = X.ζ N := by
  obtain rfl | ⟨t, rfl⟩ := GroupWithZero.eq_zero_or_unit t
  · rw [torusConjugate_zero, one_smul]
  have k := PairedCoordinateShears.homogeneous_single_of_le_hyp hN
  rw [X.torusConjugate_smul_zeta a u D t h k, PairedCoordinateShears.shear_fix_of_le_hyp _ hN,
    PairedCoordinateShears.inv_tor_smul_eq_of_cancels (n := X.coordGrading a) (X.gradingOf_cancels_zeta h k)]

variable {i a b : ℕ} (hi : i ≤ m) (h : a ≠ b)
include h in
private theorem torusConjugate_smul_twisted (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    X.indicatorWeight a (basisVector b) D t • X.ζ (twistedBlock i a b 0) = X.inverseTorusTranslate i a b 1 D t ∧
      (X.indicatorWeight a (basisVector b) D t)⁻¹ • X.ζ (twistedBlock i a b 0) = X.inverseTorusTranslate i a b (-1) D t := by
  have e := X.torusConjugate_add a (basisVector b) (-basisVector b) D t
  rw [add_neg_cancel, torusConjugate_zero_vector, eq_comm, mul_eq_one_iff_inv_eq] at e
  have f := PairedCoordinateShears.shear_slopeBlock (i := i) h (0 : ZMod (p ^ (m + 1)))
  have g := fun u => X.torusConjugate_smul_zeta a u D t (.inl (PairedCoordinateShears.slopeBlock_fg i a b 0)) (PairedCoordinateShears.homogeneous_slopeBlock_zero _)
  rw [e, g, g, ← neg_one_smul (ZMod (p ^ (m + 1))), f, ← one_smul (ZMod (p ^ (m + 1))) (basisVector b), f,
    zero_add, zero_add]
  exact ⟨rfl, rfl⟩
private theorem twisted_mul_unit (s : ZMod (p ^ (m + 1))) (D : ℕ) (r t : (PrimeFieldClosure p)ˣ) :
    X.inverseTorusTranslate i a b s D (t * r) = unitAction2 ((X.coordGrading a).tor p D r)⁻¹ • X.inverseTorusTranslate i a b s D t := by
  simp only [inverseTorusTranslate, map_mul, mul_inv_rev, mul_smul]
include hi h
set_option linter.unusedSectionVars false in
theorem graded_of_isUnit {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.levelCompatible (Finsupp.single a 1) (twistedBlock i a b s) :=
  PairedCoordinateShears.graded_of_isUnit X h hs
private theorem stable_cocycle_units (s t r : ι → (PrimeFieldClosure p)ˣ) (hr : ∀ x, (s x : PrimeFieldClosure p) + t x = r x) :
    UniformGeometricApprox p (fun D x => ((X.indicatorWeight a (basisVector b) D (t x))⁻¹ * X.indicatorWeight a (basisVector b) D (r x) *
      (X.indicatorWeight a (basisVector b) D (s x))⁻¹) • X.ζ (twistedBlock i a b 0)) fun _ _ => X.ζ (twistedBlock i a b 0) := by
  refine (UniformGeometricApprox.of_eq2 fun D x => ?_).trans (((UniformGeometricApprox.comp (PairedCoordinateShears.commutation_relation X hi h)
    fun _ x => ⟨(s x * (r x)⁻¹, t x * (r x)⁻¹), by simp [← add_mul, hr]⟩).smul fun D x =>
      (X.indicatorWeight a (basisVector b) D (t x))⁻¹ * unitAction2 ((X.coordGrading a).tor p D (r x))⁻¹).trans
    (UniformGeometricApprox.of_eq2 fun D x => ?_))
  · have e := X.twisted_mul_unit (i := i) (a := a) (b := b) (-1) D (r x) (s x * (r x)⁻¹)
    rw [inv_mul_cancel_right] at e
    rw [mul_smul, mul_smul, (X.torusConjugate_smul_twisted h D (s x)).2, e, X.torusConjugate_unit a _ D (r x)]
    simp only [map_inv, mul_smul, smul_inv_smul]
  · dsimp only
    rw [mul_smul, ← X.twisted_mul_unit, inv_mul_cancel_right, ← (X.torusConjugate_smul_twisted h D (t x)).1, inv_smul_smul]
theorem stable_cocycle (s t : ι → PrimeFieldClosure p) (hst : ∀ x, s x + t x ≠ 0) :
    UniformGeometricApprox p (fun D x => ((X.indicatorWeight a (basisVector b) D (t x))⁻¹ * X.indicatorWeight a (basisVector b) D (s x + t x) *
      (X.indicatorWeight a (basisVector b) D (s x))⁻¹) • X.ζ (twistedBlock i a b 0)) fun _ _ => X.ζ (twistedBlock i a b 0) := by
  refine UniformGeometricApprox.of_finite_fibers2 (fun x => s x = 0 ∨ t x = 0) fun j => ?_
  by_cases hj : j
  · exact UniformGeometricApprox.of_eq2 fun D x => by obtain e | e := x.2.mpr hj <;> simp [e, torusConjugate_zero]
  have n (x : {x // (s x = 0 ∨ t x = 0) = j}) := not_or.1 (hj ∘ x.2.mp)
  exact X.stable_cocycle_units hi h (ι := {x // _ = j}) (fun x => .mk0 (s x) (n x).1)
    (fun x => .mk0 (t x) (n x).2) (fun x => .mk0 (s x + t x) (hst x)) fun _ => rfl
end TorusOrbits

end AuxiliaryTheory.CoordinateModels
