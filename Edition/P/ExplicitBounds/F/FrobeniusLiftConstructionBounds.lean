/- Reading edition
For a prime p, studies the Witt Frobenius substitution. In characteristic p
it identifies the lift of an integer polynomial with a power of the zeroth
Witt coefficient and computes evaluation at integer Witt points. It also
bounds the weight of a lift, shows that coefficient powers lie in the relation
space, and packages these results as the Frobenius lift properties.
Warning: `frobeniusLift_map_int_eq_coeff_zero` states equality with a power
of the zeroth coefficient, not with the zeroth coefficient itself.
-/

import P.CoordinateModels.M.MonomialPowerSubstitution
import P.ExplicitBounds.A.ArithmeticAuxiliaryPolynomialData

noncomputable section

namespace ArithBounds.AbcCriteria

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

theorem frobeniusLift_map_int_eq_coeff_zero [CharP K p] (n : ℕ) (F : MvPolynomial ι ℤ) :
    wittFrobeniusSubstitution p (fun _ : ι => n) K (map (Int.castRingHom K) F) =
      (aeval (wittVariables p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) := by
  have : CharP (CoordPolynomial K fun _ : ι => n) p :=
    charP_of_injective_algebraMap (MvPolynomial.C_injective _ K) p
  have : ExpChar (CoordPolynomial K fun _ : ι => n) p := ExpChar.prime Fact.out
  have h : (wittFrobeniusSubstitution p (fun _ : ι => n) K).toRingHom.comp (map (Int.castRingHom K)) =
      (iterateFrobenius (CoordPolynomial K fun _ : ι => n) p (n - 1)).comp
        (WittVector.constantCoeff.comp (aeval (wittVariables p (fun _ : ι => n) K)).toRingHom) :=
    MvPolynomial.ringHom_ext (fun _ => by simp) fun _ => by simp [iterateFrobenius_def, wittFrobeniusSubstitution]
  exact RingHom.congr_fun h F

private def zeroWittCoordIdx (m : ℕ) (l : ι) : CoordIndex fun _ : ι => m + 1 := ⟨(l, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem witt_variables_coeff_zero (m : ℕ) (l : ι) :
    (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 = X (zeroWittCoordIdx m l) := by
  simp only [wittVariables, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private theorem frobenius_lift_x_eq_pow (m : ℕ) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (X l) = X (zeroWittCoordIdx m l) ^ p ^ m := by
  rw [wittFrobeniusSubstitution, aeval_X, witt_variables_coeff_zero, Nat.add_sub_cancel]

private theorem pow_mul_zero_coord_weight (m : ℕ) (τ : ι → ℝ) (l : ι) :
    ((p ^ m : ℕ) : ℝ) * (τ l * coordWeight p (zeroWittCoordIdx m l)) = τ l := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [coordWeight, zeroWittCoordIdx, Nat.cast_pow, zero_add, pow_succ]
  field_simp

theorem coeff_zero_pow_mem_relation_space (m : ℕ) {κ : Type} (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => m + 1)) (k : ℕ)
    (i : κ) (hk : 1 ≤ k) : (r i).coeff 0 ^ p ^ m ∈ ArithmeticCore.relationSpace p K (m + 1) k r := by
  have hd : indexWeight p (1 : κ → ℝ) (Finsupp.single (zeroWittCoordIdx m i) (p ^ m)) = 1 := by
    rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]
    exact pow_mul_zero_coord_weight m 1 i
  have hs : ∀ a ∈ (X (zeroWittCoordIdx m i) ^ p ^ m : CoordPolynomial K fun _ : κ => m + 1).support,
      a = Finsupp.single (zeroWittCoordIdx m i) (p ^ m) := fun a ha => by
    rw [X_pow_eq_monomial] at ha
    exact Finset.mem_singleton.1 (support_monomial_subset ha)
  refine Submodule.mem_map.2 ⟨X (zeroWittCoordIdx m i) ^ p ^ m,
    Submodule.mem_inf.2 ⟨mem_weightAtLeast_iff.2 fun a ha => ?_, mem_weightAtMost_iff.2 fun a ha => ?_⟩, ?_⟩
  · rw [hs a ha, hd]
  · rw [hs a ha, hd]
    exact_mod_cast hk
  · change ev K (fun _ : κ => m + 1) r (X (zeroWittCoordIdx m i) ^ p ^ m) = _
    rw [map_pow, ev, aeval_X]
    rfl

theorem frobenius_lift_mem_weight_of_vars_le (m : ℕ) (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ)
    (ht : 0 ≤ t₀) (hτ : ∀ l ∈ F.vars, τ l ≤ t₀) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K F ∈ weightAtMost p _ K τ (t₀ * F.totalDegree) := by
  classical
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := PolynomialElimination.exists_up_of_mem_map_support (f := zeroWittCoordIdx m)
    (e := fun _ => p ^ m) (fun l => frobenius_lift_x_eq_pow m l) hb
  have hw : indexWeight p τ (PolynomialElimination.up (zeroWittCoordIdx m) (fun _ => p ^ m) a) = Finsupp.weight τ a :=
    PolynomialElimination.weight_up (fun l => pow_mul_zero_coord_weight m τ l) a
  rw [hw, Finsupp.weight_apply, Finsupp.sum]
  have hle : ∑ l ∈ a.support, (a l : ℝ) ≤ F.totalDegree := by exact_mod_cast le_totalDegree ha
  calc ∑ l ∈ a.support, a l • τ l ≤ ∑ l ∈ a.support, t₀ * a l :=
        Finset.sum_le_sum fun l hl => by
          rw [nsmul_eq_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            (hτ l ((mem_vars_iff_mem_support l).2 ⟨a, ha, hl⟩)) (Nat.cast_nonneg _)
    _ ≤ t₀ * F.totalDegree := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hle ht

theorem ev_integer_witt_point_frobenius_lift [CharP K p] (m : ℕ) (F : MvPolynomial ι K) (z : ι → ℤ) :
    ev K (fun _ : ι => m + 1) (integerWittPoint p K z) (wittFrobeniusSubstitution p (fun _ : ι => m + 1) K F) =
      eval (fun l => (z l : K)) F := by
  have : ExpChar K p := ExpChar.prime Fact.out
  rw [← AlgHom.comp_apply, wittFrobeniusSubstitution, comp_aeval]
  refine (congrArg (fun x => aeval x F) (funext fun l => ?_)).trans rfl
  rw [witt_variables_coeff_zero, Nat.add_sub_cancel, map_pow, ev, aeval_X]
  change WittVector.constantCoeff (z l : WittVector p K) ^ p ^ m = (z l : K)
  rw [map_intCast, ← iterateFrobenius_def, map_intCast]

theorem frobenius_lift_specification : Construction6.frobeniusLiftProperties := by
  intro p hp K hK hc ι hι n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨fun F => frobeniusLift_map_int_eq_coeff_zero (m + 1) F, fun κ r k i hk => ?_,
    fun F τ t₀ ht hτ => frobenius_lift_mem_weight_of_vars_le m F τ t₀ ht hτ, fun F z => ev_integer_witt_point_frobenius_lift m F z⟩
  rw [Nat.add_sub_cancel]
  exact coeff_zero_pow_mem_relation_space m r k i hk

end ArithBounds.AbcCriteria
