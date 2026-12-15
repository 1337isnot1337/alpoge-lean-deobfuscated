import RationalAbc.LocalEstimate.FrameBoxes
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# One vector in a frame

For P.M00706:169–172 we need only the one-vector case of P.M07926:275–278.
We give a direct proof. A nonzero reduction supplies a unit coordinate k.
Changing the k-th column to the given vector is invertible by solving for
the k-th coordinate first. A swap lets us put this vector at any index.
-/

noncomputable section
open Filter
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
variable {p m : ℕ}

-- P.M07926:220
def reduceModPrime (a : BlockVector p m) : ℕ →₀ ZMod p :=
  a.mapRange (residueDigit p 0) (by simp [residueDigit])

private theorem frame_of_unit_coordinate (a : BlockVector p m) (k j : ℕ) (hu : IsUnit (a k)) :
    ∃ g : BlockFrame p m, frameVector g j = a := by
  obtain ⟨t, ht⟩ := isUnit_iff_exists_inv.mp hu
  let T : BlockVector p m →ₗ[ZMod (p ^ (m + 1))] BlockVector p m :=
    LinearMap.id + (Finsupp.lapply k).smulRight (a - basisVector k)
  have apply_T (x : BlockVector p m) : T x = x + x k • (a - basisVector k) := rfl
  have pivot (x : BlockVector p m) : T x k = x k * a k := by
    rw [apply_T, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply,
      Finsupp.single_eq_same, smul_eq_mul, mul_sub, mul_one, add_comm (x k), sub_add_cancel]
  let U : BlockVector p m → BlockVector p m := fun x => x - (x k * t) • (a - basisVector k)
  have left : Function.LeftInverse U T := by
    intro x
    change T x - (T x k * t) • (a - basisVector k) = x
    rw [pivot, mul_assoc, ht, mul_one, apply_T, add_sub_cancel_right]
  have right : Function.RightInverse U T := by
    intro x
    have h : U x k = x k * t := by
      unfold U
      rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_sub, mul_one, mul_assoc, mul_comm t, ht, mul_one, sub_sub_cancel]
    rw [apply_T, h]
    exact sub_add_cancel _ _
  let e := LinearEquiv.ofBijective T ⟨left.injective, right.surjective⟩
  let s : BlockVector p m ≃ₗ[ZMod (p ^ (m + 1))] BlockVector p m :=
    Finsupp.domLCongr (Equiv.swap j k)
  refine ⟨⟨s.trans e, ?_⟩, ?_⟩
  · filter_upwards [eventually_ne_atTop j, eventually_ne_atTop k] with l hj hk
    change T (s (Finsupp.single l 1)) = _
    rw [show s (Finsupp.single l 1) = Finsupp.single l 1 by
          simp only [s, Finsupp.domLCongr_single, Equiv.swap_apply_of_ne_of_ne hj hk],
        apply_T, Finsupp.single_eq_of_ne hk.symm, zero_smul, add_zero]
  · change T (s (Finsupp.single j 1)) = _
    rw [show s (Finsupp.single j 1) = Finsupp.single k 1 by
          simp only [s, Finsupp.domLCongr_single, Equiv.swap_apply_left],
        apply_T, Finsupp.single_eq_same, one_smul]
    rw [add_comm, sub_add_cancel]

/-- P.M07926:275–278, specialized to a singleton family. -/
theorem extend_single_vector [Fact p.Prime] (a : Fin 1 → BlockVector p m)
    (h : LinearIndependent (ZMod p) fun i => reduceModPrime (a i)) (i : Fin 1 ↪ ℕ) :
    ∃ g : BlockFrame p m, ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  have ne : reduceModPrime (a default) ≠ 0 := linearIndependent_unique_iff.mp h
  have ex : ∃ k, residueDigit p 0 (a default k) ≠ 0 := by
    by_contra! no
    exact ne (Finsupp.ext fun k => no k)
  obtain ⟨k, hk⟩ := ex
  rw [residueDigit, pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff] at hk
  have hu : IsUnit (a default k) := by
    simpa only [ZMod.natCast_zmod_val] using
      (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (Nat.succ_pos m)).2 hk
  obtain ⟨g, hg⟩ := frame_of_unit_coordinate _ k (i default) hu
  exact ⟨g, fun l => by rw [Subsingleton.elim l default]; exact hg⟩

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
