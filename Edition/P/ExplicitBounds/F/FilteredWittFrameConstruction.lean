/- Reading edition
Defines filtered algebras, coordinate exchanges and Witt frame realizations, then states
the existence of a nonzero weighted polynomial with bounded chart representations.
-/

import Q.AdditionalResults.W.WittAuxiliaryPolynomialSetup
import P.CoordinateModels.W.WeightedWittCoordinatePolynomials

noncomputable section

namespace ArithBounds.Construction6

open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

structure PolynomialGrowthFiltration (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  space : ℕ → Submodule K R
  mono : Monotone space
  one_mem : (1 : R) ∈ space 0
  mul_mem : ∀ {a b x y}, x ∈ space a → y ∈ space b → x * y ∈ space (a + b)
  finite : ∀ D, Module.Finite K (space D) ∧ Module.finrank K (space D) ≤ H * (D + 1) ^ s

abbrev WittChartPoly (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R

def wittBlockWeight {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ :=
  if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0

def chartLevelWeight {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)

def evalConstantCoeff {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R)
    (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P

def evalWittLift {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A)
    (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (WittAuxiliary.constantLift p K A) x P

def wittOfInitialCoeffs {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with
    | 0 => x₀
    | j + 1 => if h : j < m then y ⟨j, h⟩ else 0

structure CoordinateExchange {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H)
    (g : ℕ) (y : R) (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  totalDegreeLt : P.totalDegree < g
  mem : y ∈ Φ.space 1 ∧ (∀ i, ξ i ∈ Φ.space 1) ∧ u ∈ Φ.space 1 ∧ u' ∈ Φ.space 1
  evalZero : evalConstantCoeff p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  invPartialY : u * evalConstantCoeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  invPartialXi :
    u' * evalConstantCoeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1

def CoordinateExchange.exchangeDerivative {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : PolynomialGrowthFiltration K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : CoordinateExchange p K Φ g y ξ) : R :=
  -(E.u * evalConstantCoeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))

def CoordinateExchange.inverseExchangeDerivative {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : PolynomialGrowthFiltration K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : CoordinateExchange p K Φ g y ξ) : R :=
  -(E.u' * evalConstantCoeff p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))

structure CoordinateExchangeTree {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : PolynomialGrowthFiltration K R s H)
    (g : ℕ) (B : Type) where
  ξ : B → Fin s → R
  compositeMap : B → Fin s → R
  inv : ∀ β i, ξ β i * compositeMap β i = 1 ∧ ξ β i ∈ Φ.space 1 ∧ compositeMap β i ∈ Φ.space 1
  root : B
  parent : B → B
  depth : B → ℕ
  depth_le : ∀ β, depth β ≤ s
  depthRoot : depth root = 0
  pos : B → Fin s
  exchange : ∀ β, β ≠ root → CoordinateExchange p K Φ g (ξ (parent β) (pos β)) (ξ β)
  step : ∀ β h, depth (parent β) < depth β ∧ (exchange β h).i₀ = pos β ∧
    ∀ i ≠ pos β, ξ (parent β) i = ξ β i
  jac : B → R
  jacRoot : jac root = 1
  jacParent : ∀ β h, jac β = jac (parent β) * (exchange β h).exchangeDerivative

structure CoordinateExchangeTree.isWittFrameRealization {R : Type} [CommRing R] [Algebra K R] {s H : ℕ}
    {Φ : PolynomialGrowthFiltration K R s H} {g : ℕ} {B : Type} (𝒯 : CoordinateExchangeTree p K Φ g B) (m : ℕ) (A : Type)
    [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  coeff_zero : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  coeff_eq : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.parent β) i).coeff j = (x β i).coeff j
  edgeCondition : ∀ β h, ∀ j ≤ m, (evalWittLift p K
    (fun o : Option (Fin s) => o.elim (x (𝒯.parent β) (𝒯.pos β)) (x β))
      (𝒯.exchange β h).P).coeff j = 0

def wittMonomialSubstitution (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) :
    WittChartPoly R s m →ₐ[R] WittChartPoly R s m :=
  aeval fun v => ((wittOfInitialCoeffs p (A := WittChartPoly R s m) 1 (fun j => X (i₀, j)) ^
      (e v.1 % (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else wittOfInitialCoeffs p (A := WittChartPoly R s m) 1 fun j => X (v.1, j)) :
      WittVector p (WittChartPoly R s m))).coeff (v.2 + 1)

def wittFramePolynomialExists : Prop :=
  ∀ (s g H l c' : ℕ) (B R : Type) [Fintype B] [CommRing R] [Algebra K R]
    (Φ : PolynomialGrowthFiltration K R s H) (𝒯 : CoordinateExchangeTree p K Φ g B), 0 < s → 0 < g → 0 < H →
    2 * 2 ^ l ≤ p → 100 * Fintype.card B * H * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
    let m := 2 ^ l; let c := 4 * c'
    ∃ (Q : CoordPolynomial K fun _ : Fin s => m + 1) (q : B → WittChartPoly R s m), Q ≠ 0 ∧
      Q ∈ weightAtMost p _ K 1 (s * (l + c + 1) : ℕ) ∧
      (∀ β, (∀ b, (q β).coeff b ∈ Φ.space (27 * g * s ^ 2 * c * p ^ m)) ∧
        WeightedDegreeAtMost (chartLevelWeight p) ((m * s * (l + c) + c) * p ^ m) (q β) ∧
        ∀ e i₀, WeightedDegreeAtMost (wittBlockWeight p i₀) ((l + c + ∑ i, (e i).natAbs) * p ^ m)
          (wittMonomialSubstitution p R m e i₀ (q β))) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.isWittFrameRealization p K m A) (β : B),
        AuxiliaryTheory.CoordinateModels.WittPolynomials.ev K _ (z.x 𝒯.root) Q =
          z.f (𝒯.jac β * ∏ i, 𝒯.ξ β i) ^ (l * p ^ m) *
            eval₂ z.f.toRingHom
              (fun v => (z.x β v.1).coeff (v.2 + 1) * z.f (𝒯.compositeMap β v.1) ^ p ^ (v.2 + 1 : ℕ)) (q β)

end ArithBounds.Construction6
