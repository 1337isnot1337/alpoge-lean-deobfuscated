/- Reading edition
Organizes auxiliary parameters, scale constraints, and power-of-two identities into a
choice condition and derives expanded linear formulas for the chosen parameters.
-/

module

public import P.Auxiliary.C.ConstructionParameterBudgets
public import P.Auxiliary.P.PowerOfTwoBoundCalculus

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Log2

structure AuxiliaryParameters where
  (ν ζ μ τ Γ Ω A₁ A₂ α₀ p R w₀ remainingWidth w₃ s₁ s₂ : ℕ)

structure IsCompatible3 (k : ConstParams) (choiceData : AuxConstants) (P : ParameterSet) (g : AuxiliaryParameters) : Prop where
  A₁ : k.a * P.I₁ = g.A₁
  A₂ : k.a * P.I₂ = g.A₂
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = g.Γ + 2 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  I₂ : P.I₂ = g.Γ + 2 * g.α₀
  l₂ : P.l₂ = 1021 * (g.A₂ + P.I₂)
  τ : g.τ = g.A₂ + P.l₂ + g.ζ
  l : P.l = 1040 * g.τ + choiceData.C₂ * (2 * g.τ)
  T₂ : P.T₂ = g.A₁ + P.I₂ + g.A₂ + (P.l + 1) + g.ζ
  Λ : P.Λ = P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + 2 * g.ζ
  w₀ : g.w₀ = g.remainingWidth + g.A₂ + P.I₂
  p : g.p = g.w₀ + (g.A₁ + P.I₂ + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  R : g.R = g.w₀ + (g.A₁ + (463 * g.ζ + 2 * g.α₀) + g.A₂ + (P.l + 1)) + P.l₂ + g.A₁
  Ω : g.Ω = g.p + (P.l + 1)
  T' : P.T' = g.Ω + g.Γ + g.A₁ + g.ζ
  s₁ : g.s₁ = g.Γ + g.p + (g.Ω + g.Γ + g.ζ + (P.l + 1))
  s₂ : g.s₂ = g.remainingWidth + 2 * g.A₁ + P.I₂ + 2 * (P.l + 1) + P.T + g.Γ
  b : P.b = 10 * g.ζ
  zetaEq : P.zetaEq = g.ζ
  alphaBound : P.alphaBound = 4 * P.α k + g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2 * P.l₂
  w : P.w = 3 * P.T
  branchSize : P.branchSize = P.kt

structure ScaleConstraints (k : ConstParams) (choiceData : AuxConstants) (P : ParameterSet) (g : AuxiliaryParameters) : Prop where
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ P.I₁ ≤ g.A₁ ∧ P.I₂ ≤ g.A₂ ∧ 10 * P.l ≤ g.μ ∧
    g.Ω = 10 * P.levelStepCount
  kt : 100 * g.μ ≤ P.kt ∧ 100 * P.kt ≤ P.levelStepCount
  sumSmall : 1000 + k.a + k.e + k.K + k.n₀ + k.cp + choiceData.x + choiceData.C + choiceData.C₂ + choiceData.C₃ + choiceData.n₀ + choiceData.β + choiceData.K +
    choiceData.C₃ * (2 * g.τ) ≤ g.μ
  ζ : choiceData.C₃ * g.ν ≤ g.ζ
  τ : 2 * g.τ ≤ choiceData.e' * g.ζ
  w₃ : g.w₃ + g.τ + 2 * P.levelStepCount = g.Ω + 4 * g.ζ

structure PowerOfTwoConstraints (P : ParameterSet) (g : AuxiliaryParameters) : Prop where
  μ : Upper g.μ g.ν
  z : Exact2 P.z g.ζ
  lam : Exact2 P.lam g.ζ
  levelStepCount : Exact2 P.levelStepCount g.τ
  H : Exact2 (P.H + 1) P.b
  π : Exact2 P.π g.p
  q : Exact2 P.q (22 * g.ζ)
  baseScale2 : Exact2 P.baseScale2 g.R
  firstRadius : Exact2 P.firstRadius g.R
  layoutScale : Exact2 P.layoutScale g.R
  primeScale : Exact2 P.primeScale (g.p + 1032 * g.τ)
  y : Exact2 P.y (g.Γ + g.Ω)
  γ₁ : Exact2 P.γ₁ g.Γ
  k₀ : Exact2 P.k₀ (g.A₁ + g.Γ + g.p + g.ζ)
  σ₁ : Exact2 P.σ₁ g.s₁
  Co : Exact2 P.Co (2 * g.A₁ + 2 * g.ζ)
  coefficientScale : Exact2 P.coefficientScale (4 * g.A₁ + 3 * g.ζ)
  no : Exact2 P.no (12 * g.A₁ + 10 * g.ζ)
  firstScale : Exact2 P.firstScale (g.Ω + P.T + g.A₁ + g.Γ + g.ζ)
  γ₂ : Exact2 P.γ₂ P.I₂
  W₀ : Exact2 P.W₀ g.w₀
  sizeFactor : Exact2 P.sizeFactor g.remainingWidth
  W₃ : Exact2 P.W₃ g.w₃
  σ₂ : Exact2 P.σ₂ g.s₂
  σ₃ : Exact2 P.σ₃ (2 * g.A₁ + g.Γ + 2 * (P.l + 1) + P.I₂ + g.ζ)
  RoutingDataIndex : Exact2 P.RoutingDataIndex (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ)
  thirdScaleBound : Exact2 P.thirdScaleBound (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ)
  secondaryScale : Exact2 P.secondaryScale (18 * g.A₂ + 12 * P.I₂ + 16 * g.ζ)
  secondScaleBound : Exact2 P.secondScaleBound (g.Ω + P.T + g.A₂ + P.I₂ + 2 * g.ζ)
  localScale : Exact2 P.localScale (2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ)
  firstScaleBound : Exact2 P.firstScaleBound (2 * g.A₁ + 2 * (P.l + 1) + 2 * P.I₂ + g.A₂ + 2 * g.ζ)
  x₂ : Exact2 P.x₂ (g.w₀ + 5 * g.τ + g.ζ)
  D₁ : Exact2 P.D₁ (25 * (g.A₂ + P.I₂))
  D : Exact2 P.D P.d
  v₀ : Exact2 P.v₀ g.Ω
  v : Exact2 P.v (g.Ω + 5 * g.ζ)
  C₀ : Exact2 P.C₀ (23 * g.ζ)
  C₀' : Exact2 P.C₀' (24 * g.ζ)
  n : Exact2 P.n (73 * g.ζ)
  kt : Exact2 P.kt (74 * g.ζ)
  Δ : Exact2 P.Δ (g.Ω + P.T)
  m₃ : Exact2 P.m₃ (g.Ω + P.T + 9 * g.ζ)
  g' : Exact2 P.g (g.Ω + P.T + 11 * g.ζ)
  s : Exact2 P.s (g.Ω + P.T + 11 * g.ζ)
  h₀ : Exact2 P.h₀ (g.Ω + 22 * g.ζ)
  c₁ : Exact2 P.c₁ (g.Ω + P.T + 23 * g.ζ)
  m₁ : Exact2 P.m₁ (g.Ω + P.T + g.Γ + 2 * g.ζ)
  c : Exact2 P.c (g.Ω + P.T + g.Γ + 13 * g.ζ)
  c₂ : Exact2 P.c₂ (g.Ω + P.T + g.Γ + 14 * g.ζ)
  finalScale : Exact2 P.finalScale (g.Ω + 167 * g.ζ)

structure Choice (k : ConstParams) (choiceData : AuxConstants) (P : ParameterSet) (g : AuxiliaryParameters) : Prop where
  lin : IsCompatible3 k choiceData P g
  sc : ScaleConstraints k choiceData P g
  scale2 : PowerOfTwoConstraints P g
  h : P.h = P.h₀ * 2 ^ P.T + 1
  K : 1 ≤ k.K

structure Flat (P : ParameterSet) (g : AuxiliaryParameters) : Prop where
  Γ : g.Γ = 464 * g.ζ
  I₁ : P.I₁ = 466 * g.ζ
  α₀ : g.α₀ = 12 * g.A₁ + 11 * g.ζ
  l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂
  T₂ : P.T₂ = g.A₁ + g.A₂ + P.I₂ + P.l + g.ζ + 1
  Λ : P.Λ = 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 3 * g.ζ + 2
  w₀ : g.w₀ = g.remainingWidth + g.A₂ + P.I₂
  p : g.p = g.remainingWidth + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + P.l + 1
  R : g.R = g.remainingWidth + 26 * g.A₁ + 1023 * g.A₂ + 1022 * P.I₂ + P.l + 485 * g.ζ + 1
  Ω : g.Ω = g.remainingWidth + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2
  T' : P.T' = g.remainingWidth + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2
  T : P.T = g.remainingWidth + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 3 * P.l + 465 * g.ζ + 3
  s₁ : g.s₁ = 2 * g.remainingWidth + 4 * g.A₁ + 2046 * g.A₂ + 2046 * P.I₂ + 4 * P.l + 929 * g.ζ + 4
  s₂ : g.s₂ = 2 * g.remainingWidth + 5 * g.A₁ + 1023 * g.A₂ + 1024 * P.I₂ + 5 * P.l + 929 * g.ζ + 5
  b : P.b = 10 * g.ζ
  zetaEq : P.zetaEq = g.ζ
  q₁ : P.q₁ = g.μ
  d : P.d = 2042 * g.A₂ + 2042 * P.I₂
  branchSize : P.branchSize = P.kt
  order : 10000 ≤ g.ν ∧ 10000 * g.ν ≤ g.ζ ∧ 466 * g.ζ ≤ g.A₁ ∧ P.I₂ = 24 * g.A₁ + 486 * g.ζ ∧ P.I₂ ≤ g.A₂ ∧
    g.τ = 1022 * g.A₂ + 1021 * P.I₂ + g.ζ ∧ 1040 * g.τ ≤ P.l ∧ 10 * P.l ≤ g.μ ∧ 10000 * g.μ ≤ P.levelStepCount ∧
    g.remainingWidth + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 = 10 * P.levelStepCount

theorem Choice.flat {k : ConstParams} {choiceData : AuxConstants} {P : ParameterSet} {g : AuxiliaryParameters} (h : Choice k choiceData P g) : Flat P g := by
  have l := h.lin
  have Γ := l.Γ
  have I₁ : P.I₁ = 466 * g.ζ := by rw [l.I₁, Γ]; ring
  have I₂ : P.I₂ = 24 * g.A₁ + 486 * g.ζ := by rw [l.I₂, l.α₀, Γ]; ring
  have l₂ : P.l₂ = 1021 * g.A₂ + 1021 * P.I₂ := by rw [l.l₂]; ring
  have Ω : g.Ω = g.remainingWidth + 2 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 2 := by rw [l.Ω, l.p, l.w₀, l₂]; ring
  have T' : P.T' = g.remainingWidth + 3 * g.A₁ + 1023 * g.A₂ + 1023 * P.I₂ + 2 * P.l + 465 * g.ζ + 2 := by rw [l.T', Ω, Γ]; ring
  obtain ⟨hOneLeIOne, hThreeLeTwoPowIOne, hOneLeCo, hKMulCoLeFirstAux, hFirstCubicLeNo, hNoDvdTwoPowLSucc⟩ := h.sc.order
  obtain ⟨t1, t2⟩ := h.sc.kt
  refine ⟨Γ, I₁, l.α₀, l₂, ?_, ?_, l.w₀, ?_, ?_, Ω, T', ?_, ?_, ?_, l.b, l.zetaEq, l.q₁, ?_, l.branchSize, hOneLeIOne, hThreeLeTwoPowIOne, I₁ ▸ hOneLeCo, I₂, hKMulCoLeFirstAux,
    ?_, l.l ▸ Nat.le_add_right .., hFirstCubicLeNo, by omega, Ω ▸ hNoDvdTwoPowLSucc⟩
  · rw [l.T₂]; ring
  · rw [l.Λ, l.T₂, l₂]; ring
  · rw [l.p, l.w₀, l₂]; ring
  · rw [l.R, l.w₀, l₂, l.α₀]; ring
  · rw [ParameterSet.T, T']; ring
  · rw [l.s₁, Ω, l.p, l.w₀, l₂, Γ]; ring
  · rw [l.s₂, ParameterSet.T, T', Γ]; ring
  · rw [l.d, l₂]; ring
  · rw [l.τ, l₂]; ring

macro "simplify_choice_constraints " h:ident : tactic => `(tactic|
  (have lin := Choice.lin $h
   have fl := Choice.flat $h
   try simp only [max_add, add_max, mul_max, max_le_iff, max_lt_iff, lin.A₁, lin.A₂, lin.w] at *
   try simp only [fl.Γ, fl.I₁, fl.α₀, fl.l₂, fl.T₂, fl.Λ, fl.w₀, fl.p, fl.R, fl.Ω, fl.T', fl.T, fl.s₁, fl.s₂, fl.b,
     fl.zetaEq, fl.q₁, fl.d, fl.branchSize] at *
   have order := fl.order
   repeat' apply And.intro
   all_goals omega))
macro "prove_choice_size_bound " h:ident : tactic => `(tactic|
  ((with_reducible first | apply le_of_pow_bounds | apply lt_of_exponent_lt); (· solve_dependence_goals); (· solve_bound_goals); (· clear * - $h; simplify_choice_constraints $h)))
macro "weaken_choice_upper_bound " h:ident : tactic => `(tactic| (apply Upper.mono; (· solve_dependence_goals); (· clear * - $h; simplify_choice_constraints $h)))
macro "weaken_choice_estimate " h:ident : tactic => `(tactic| (apply Lower.mono; (· solve_bound_goals); (· clear * - $h; simplify_choice_constraints $h)))

end AuxiliaryTheory.SignedSumProduct
