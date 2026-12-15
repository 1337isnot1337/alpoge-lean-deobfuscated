/- Reading edition
Shows cone sums of dominated tables are invariant under p-scaled transvections modulo p^n,
propagating invariance to p-power scaled unipotent matrices, plus reversal and gram
nonnegativity facts.
-/

module
public import P.Zeta.T.TriangularChangeOfDigitCoordinates
public import P.CoordinateModels.W.WindowSchemeGeneratorCone
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.I.IndependenceAndDeterminacy
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.ScaledTransvectionInvariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.ProjectiveLineShells ZetaTheory.ProjectiveLineShells.Rational2

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}

def pPowerScaleMod (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)) :=
  Matrix.of fun i l => (p : ZMod (p ^ n)) ^ ((l : ℕ) - i) * M i l

omit [Fact p.Prime] in
theorem transvection_block_triangular (i : Fin r) (y : ZMod (p ^ n)) :
    (transvection i.castSucc i.succ y : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))).BlockTriangular
      id := by
  intro j l hlj
  have hjl : j ≠ l := (ne_of_lt hlj).symm
  simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne hjl, Matrix.single_apply, zero_add]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hlj (lt_asymm ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))

omit [Fact p.Prime] in
theorem p_power_scale_mod_transvection_mul {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hM : M.BlockTriangular id)
    (i : Fin r) (y : ZMod (p ^ n)) :
    pPowerScaleMod (transvection i.castSucc i.succ y * M) =
      transvection i.castSucc i.succ ((p : ZMod (p ^ n)) * y) * pPowerScaleMod M := by
  ext j l
  by_cases hj : j = i.castSucc
  · subst hj
    simp only [pPowerScaleMod, Matrix.of_apply, transvection_mul_apply_same]
    by_cases hl : (i.succ : ℕ) ≤ l
    · have e : (l : ℕ) - (i.castSucc : ℕ) = ((l : ℕ) - (i.succ : ℕ)) + 1 := by
        simp only [Fin.coe_castSucc, Fin.val_succ] at hl ⊢
        omega
      rw [e, pow_succ]
      ring
    · rw [hM (show id l < id i.succ from (Fin.lt_def.2 (by omega) : l < i.succ))]
      ring
  · simp only [pPowerScaleMod, Matrix.of_apply, transvection_mul_apply_of_ne, hj, ne_eq, not_false_eq_true]

omit [Fact p.Prime] in
theorem p_power_scale_mod_one : pPowerScaleMod (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) = 1 := by
  ext i l
  by_cases h : i = l
  · subst h
    simp [pPowerScaleMod]
  · simp [pPowerScaleMod, Matrix.one_apply_ne h]

omit [Fact p.Prime] in
theorem p_power_scale_mod_binomial (s : ZMod (p ^ n)) : pPowerScaleMod (pascalShiftMatrix r s) = pascalShiftMatrix r ((p : ZMod (p ^ n)) * s) := by
  ext i l
  simp only [pPowerScaleMod, pascalShiftMatrix, Matrix.of_apply]
  ring

theorem cone_sum_p_transvection_invariant {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hia : isInterlaced p a) (i : Fin r) (y : ZMod (p ^ n))
    {G : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hG : Uniform2 G) :
    ZeroEstimates.Cone.coneSum2 S n a (fun ω => transvection i.castSucc i.succ ((p : ZMod (p ^ n)) * y) *ᵥ G ω) =
      ZeroEstimates.Cone.coneSum2 S n a G := by
  have hCastSuccNeSucc : i.castSucc ≠ i.succ := ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
  have h := ZeroEstimates.Cone.cone_update_eq S ha hCastSuccNeSucc 1 (fun m μ hμ => by simpa using hia.2 i m μ hμ) 1 y hG
  simp only [Units.val_one, one_mul, Fin.val_one, pow_one] at h
  simpa only [transvection_mul_vec_update hCastSuccNeSucc] using h

theorem transformed_filtration_eq {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hia : isInterlaced p a)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (i : Fin r) (y : ZMod (p ^ n))
    (hM : M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧ ∀ G : SampleDomain → Fin (r + 1) → ZMod (p ^ n), Uniform2 G →
      ZeroEstimates.Cone.coneSum2 S n a (fun ω => pPowerScaleMod M *ᵥ G ω) = ZeroEstimates.Cone.coneSum2 S n a G) :
    (transvection i.castSucc i.succ y * M).BlockTriangular id ∧
      (∀ j, (transvection i.castSucc i.succ y * M) j j = 1) ∧
      ∀ G : SampleDomain → Fin (r + 1) → ZMod (p ^ n), Uniform2 G →
        ZeroEstimates.Cone.coneSum2 S n a (fun ω => pPowerScaleMod (transvection i.castSucc i.succ y * M) *ᵥ G ω) =
          ZeroEstimates.Cone.coneSum2 S n a G := by
  obtain ⟨hu, hd, hm⟩ := hM
  refine ⟨(transvection_block_triangular i y).mul hu, fun j => ?_, fun G hG => ?_⟩
  · by_cases hj : j = i.castSucc
    · subst hj
      have h0 : M i.succ i.castSucc = 0 := hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [transvection_mul_apply_same, h0, mul_zero, add_zero, hd]
    · rw [transvection_mul_apply_of_ne (ha := hj), hd]
  · have hY : Uniform2 fun ω => pPowerScaleMod M *ᵥ G ω := by
      refine nondegenerate_mul_vec_of_is_unit_det hG (is_unit_det_block_tri (fun j l h => ?_) fun j => ?_)
      · simp only [pPowerScaleMod, Matrix.of_apply, hu h, mul_zero]
      · simp [pPowerScaleMod, hd j]
    rw [p_power_scale_mod_transvection_mul hu]
    simp only [← Matrix.mulVec_mulVec]
    rw [cone_sum_p_transvection_invariant S ha hia i y hY, hm G hG]

omit [Fact p.Prime] in
theorem is_unit_det_submatrix_rev (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (hM : IsUnit M.det) :
    IsUnit (M.submatrix Fin.rev id).det := by
  rw [show M.submatrix Fin.rev id = M.submatrix (Fin.revPerm : Equiv.Perm (Fin (r + 1))) id from rfl,
    Matrix.det_permute]
  refine IsUnit.mul ?_ hM
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (r + 1)))) with hs | hs
  · rw [hs]
    simp
  · rw [hs]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    exact isUnit_one.neg

theorem is_unit_sub_of_ne_mod_prime {u v : ℤ} (h : ((u : ℤ) : ZMod p) ≠ (v : ZMod p)) :
    IsUnit ((u : ZMod (p ^ n)) - (v : ZMod (p ^ n))) := by
  have hp : p.Prime := Fact.out
  have hd : ¬ (p : ℤ) ∣ u - v := fun hd => h ((ZMod.intCast_eq_intCast_iff_dvd_sub v u p).2 hd).symm
  have hc : Nat.Coprime (u - v).natAbs (p ^ n) :=
    Nat.Coprime.pow_right n ((hp.coprime_iff_not_dvd.2 fun h' => hd (Int.natCast_dvd.2 h')).symm)
  have hu : IsUnit (((u - v).natAbs : ℕ) : ZMod (p ^ n)) := (ZMod.isUnit_iff_coprime _ _).2 hc
  have he : (u : ZMod (p ^ n)) - v = ((u - v : ℤ) : ZMod (p ^ n)) := by push_cast; ring
  rw [he]
  rcases Int.natAbs_eq (u - v) with h1 | h1
  · rw [h1, Int.cast_natCast]
    exact hu
  · rw [h1, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

theorem cone_sum_gram_fixed_nonneg {A : ProfileFamily r} (hA : IsDecreasingTable n A) {F : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hF : Uniform2 F)
    {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u) : 0 ≤ pairing2 (ZeroEstimates.Cone.coneSum2 S n A F) u := by
  rw [inner_comm]
  unfold ZeroEstimates.Cone.coneSum2
  refine le_trans (Finset.sum_nonneg fun α _ => ?_) (sum_inner_le_inner_finset_box_sum u _ _)
  rw [inner_comm]
  exact ZeroEstimates.Cone.gram_layered_digit_sum_nonneg S (hA α) (nondegenerate_coord_family hF α) hu

end ZetaTheory.ProjectiveLineShells.ScaledTransvectionInvariance
