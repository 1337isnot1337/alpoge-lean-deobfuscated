/- Reading edition
Defines hypotheses on a bilinear pairing and submodule invariants for an inequality
bounding three times the top characteristic times the self-pairing of H.
-/

import Mathlib

namespace ArithmeticCore.BogomolovMiyaokaYauTheory

open Module

structure IntersectionData (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N] where
  B : N →ₗ[ℚ] N →ₗ[ℚ] ℝ
  f : N
  H : N
  Vojta : N → Prop
  c : Submodule K W → N
  ch : Submodule K W → ℝ

variable {K W N : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]

noncomputable def rankDifference (A A' : Submodule K W) : ℝ := (finrank K A' : ℝ) - finrank K A

structure IntersectionData.BoxEstimates (Z : IntersectionData K W N) : Prop where
  fin : Module.Finite K W
  symm : ∀ D D', Z.B D D' = Z.B D' D
  iso : Z.B Z.f Z.f = 0
  rat : ∀ D, ∃ q : ℚ, Z.B Z.f D = q
  neg_def_on_orth : ∀ D, Z.B Z.f D = 0 → Z.B D D ≤ 0
  zero : Z.Vojta 0
  add : ∀ D D', Z.Vojta D → Z.Vojta D' → Z.Vojta (D + D')
  smul : ∀ (q : ℚ) D, 0 ≤ q → Z.Vojta D → Z.Vojta (q • D)
  hNonneg61 : ∀ D, Z.Vojta D → 0 ≤ Z.B Z.f D ∧ 0 ≤ Z.B Z.H D
  coordinateForm : 0 < Z.B Z.H Z.H ∧ 0 ≤ Z.B Z.f Z.H
  bot : Z.c ⊥ = 0 ∧ Z.ch ⊥ = 0
  step : ∀ A A', A ≤ A' → rankDifference A A' = 1 → Z.ch A' - Z.ch A = Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)
  bound : ∃ C : ℝ, ∀ A, Z.B Z.f (Z.c A) ≤ C
  interpMono : ∀ A A', A ≤ A' → (∀ A'', A ≤ A'' → A'' ≤ A' →
    rankDifference A A' * Z.B Z.f (Z.c A'' - Z.c A) ≤ rankDifference A A'' * Z.B Z.f (Z.c A' - Z.c A)) →
      rankDifference A A' * (Z.ch A' - Z.ch A) ≤ Z.B (Z.c A' - Z.c A) (Z.c A' - Z.c A)
  two : ∀ (Q : Submodule K W) X, finrank K Q = 2 → 0 < Z.B Z.f X → Z.B (Z.c Q) (Z.c Q) - 2 * Z.ch Q < 12 * Z.B X X →
    ∃ m : ℕ, 0 < m ∧ ∃ l : Fin m → Submodule K W, (∀ i, l i ≤ Q ∧ finrank K (l i) = 1) ∧
      (Z.Vojta (∑ i, Z.c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • Z.c Q - X)) ∨
        Z.Vojta (∑ i, Z.c (l i) - (m : ℚ) • ((1 / 2 : ℚ) • Z.c Q + X)))
  line : ∀ (l : Submodule K W) P, finrank K l = 1 → Z.Vojta (Z.c l - P) → 0 < Z.B Z.f P → Z.B P P ≤ 0
  pos : ∀ A, Z.B Z.H (Z.c A) ≤ Z.B Z.H (Z.c ⊤)

def TopCharacteristicQuadraticBound : Prop := ∀ (K W N : Type) [Field K] [AddCommGroup W] [Module K W] [AddCommGroup N] [Module ℚ N]
  (Z : IntersectionData K W N), Z.BoxEstimates → 3 * Z.ch ⊤ * Z.B Z.H Z.H ≤ Z.B Z.H (Z.c ⊤) ^ 2

end ArithmeticCore.BogomolovMiyaokaYauTheory
