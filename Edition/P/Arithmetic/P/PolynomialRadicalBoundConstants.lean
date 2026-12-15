/- Reading edition
Defines explicit constants for polynomial radical inequalities, consecutive integer
products and related product and finite prime set estimates from height bounds.
-/

module
public import P.Arithmetic.C.ConsecutiveProductRadicalBound

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

def polyRadicalConstant (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := 3 ^ (d * T (d + 1) j * (1 + H))

def intervalRadicalConstant (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  polyRadicalConstant T k (Nat.factorial (k + 1)) j + 1

def intervalProductConstant (c : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ := c k (2 * j + 1) ^ 2 * (k + 1) ^ (2 * k)

def intervalProductConstantFromHeight (T : ℕ → ℕ → ℕ) (k j : ℕ) : ℕ :=
  intervalProductConstant (intervalRadicalConstant T) k j

def polySPartConstant (R : ℕ → ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := (d + 1) * H * R d H j

def polySPartConstantFromHeight (T : ℕ → ℕ → ℕ) (d H j : ℕ) : ℕ := polySPartConstant (polyRadicalConstant T) d H j

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
