/- Reading edition
Proves that a solution of aᴺ + bᴺ = a′ᴺ + b′ᴺ factors through the common gcd into a
primitive solution, using elementary divisibility lemmas.
-/

module
public import P.Arithmetic.E.EqualPowerSumsExplicitThreshold

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

private theorem eq_one_of_mul_dvd_self {d g : ℕ} (hg : 0 < g) (h : d * g ∣ g) : d = 1 := by
  have h1 : d * g ∣ 1 * g := by rwa [one_mul]
  exact Nat.dvd_one.mp (Nat.dvd_of_mul_dvd_mul_right hg h1)

private theorem mul_dvd_of_dvd_cofactor {a g A d : ℕ} (ha : a = g * A) (hd : d ∣ A) : d * g ∣ a := by
  rw [ha, mul_comm g A]
  exact Nat.mul_dvd_mul_right hd g

theorem equal_power_sums_gcd_reduction_proof : EqualPowerSumsGcdReduction := by
  intro N a b a' b' _ ha _ _ _ h
  set g := Nat.gcd (Nat.gcd a b) (Nat.gcd a' b') with hgDef
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ ha)
  have hga : g ∣ a := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  have hgb : g ∣ b := (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  have hgDvdA : g ∣ a' := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hgDvdB : g ∣ b' := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have haEq : a = g * (a / g) := (Nat.mul_div_cancel' hga).symm
  have hbEq : b = g * (b / g) := (Nat.mul_div_cancel' hgb).symm
  have ea' : a' = g * (a' / g) := (Nat.mul_div_cancel' hgDvdA).symm
  have eb' : b' = g * (b' / g) := (Nat.mul_div_cancel' hgDvdB).symm
  refine ⟨g, a / g, b / g, a' / g, b' / g, hg, haEq, hbEq, ea', eb', ?_, ?_⟩
  · intro d hdA2 hdAp hdBp hdB
    apply eq_one_of_mul_dvd_self hg
    rw [hgDef]
    exact Nat.dvd_gcd (Nat.dvd_gcd (mul_dvd_of_dvd_cofactor haEq hdA2) (mul_dvd_of_dvd_cofactor hbEq hdAp))
      (Nat.dvd_gcd (mul_dvd_of_dvd_cofactor ea' hdBp) (mul_dvd_of_dvd_cofactor eb' hdB))
  · apply Nat.eq_of_mul_eq_mul_left (pow_pos hg N)
    rw [mul_add, mul_add, ← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow, ← haEq, ← hbEq, ← ea', ← eb']
    exact h

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
