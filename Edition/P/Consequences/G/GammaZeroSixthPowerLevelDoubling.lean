/- Reading edition
Shows that for odd M the sixth power of any element of Γ0(M) lies in Γ0(2M), using that
every element of SL2(ℤ/2) has order dividing six.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

theorem pow_six_mem_gamma0_two_mul {M : ℕ} (hM : Odd M) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) :
    γ ^ 6 ∈ Gamma0 (2 * M) := by
  have key : ∀ g : SL(2, ZMod 2), g ^ 6 = 1 := by decide
  have h2 : ((γ ^ 6) 1 0 : ZMod 2) = 0 := by
    have := congrArg (fun g : SL(2, ZMod 2) => g 1 0)
      (key (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) γ))
    simpa [← map_pow] using this
  have hM' : ((γ ^ 6) 1 0 : ZMod M) = 0 := Gamma0_mem.mp (Subgroup.pow_mem _ hγ 6)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2 hM'
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hcop : IsCoprime (2 : ℤ) (M : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact_mod_cast (Nat.coprime_two_left.mpr hM)
  exact hcop.mul_dvd h2 hM'

end ArithmeticResults
