/- Reading edition
Defines the base polynomial growth function, admissible majorants and forward steps
requiring domination of nine iterates, together with the desired iteration estimates.
-/

import P.Vojta.E.EffectiveGrowthAndPolynomialBounds

section

namespace ArithBounds.ProjectiveEstimates.OrderedLevels

def baseGrowth (a b : ℕ) : ℕ := (a + b + 2) ^ (a + 10) ^ 2

def AdmissibleGrowth (a : ℕ) (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, baseGrowth a b ≤ G b

def ForwardStep (a : ℕ) (G G' : ℕ → ℕ) : Prop := AdmissibleGrowth a G ∧ ∀ b, G^[9] b ≤ G' b

def GrowthProperties : Prop := ∀ a : ℕ, AdmissibleGrowth a (baseGrowth a) ∧
  (∀ i b, (baseGrowth a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)) ∧ ∀ G, AdmissibleGrowth a G →
    (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
        (∀ i b x e, x ≤ G^[i] b + a + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G^[i + 1] b) ∧
    (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → 1000 * (x + y + x * y + 1) ≤ G^[i + 1] b ∧ G x ≤
        G^[i + 1] b) ∧
    ∀ i G', (∀ b, G^[9 ^ (i + 1)] b ≤ G' b) → ForwardStep a G^[9 ^ i] G'

end ArithBounds.ProjectiveEstimates.OrderedLevels
