/- Reading edition
Defines matrix-indexed coefficient families, finite and infinite two-variable q-products,
discriminant twists, cusp-order exponents, truncated power series and the auxiliary data
structure used to build two-variable modular functions mod p.
-/

module
public import P.Consequences.E.ExtendedPeriodWeightsAndCoefficientBounds

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

abbrev ModMatrix (p : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod p)

abbrev CoeffFamily (p : ℕ) := ModMatrix p → ℤ → ModMatrix p → ℤ

variable {p : ℕ} [Fact p.Prime]

noncomputable def zetaP (p : ℕ) [Fact p.Prime] : cyclotomicIntegers p :=
  ⟨ZMod.stdAddChar (1 : ZMod p), Subring.subset_closure (Set.mem_singleton _)⟩

def upperTriangular (a : ℤ) (b : ZMod p) (d : ℤ) : ModMatrix p :=
  !![(a : ZMod p), b; 0, (d : ZMod p)]

def triangularCoeff (c : CoeffFamily p) (ψ : ModMatrix p) (a : ℤ) (b : ZMod p) (d : ℤ) : ℤ :=
  c ψ (-(a * d)) (upperTriangular a b d)

noncomputable def finiteProduct (c : CoeffFamily p) (ψ : ModMatrix p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    (qParam p τ₂ ^ d - ZMod.stdAddChar b * qParam p τ₁ ^ a) ^ triangularCoeff c ψ a b d

noncomputable def logTail (c : CoeffFamily p) (ψ : ModMatrix p) (τ₁ τ₂ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p × ℕ, (triangularCoeff c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2.1 * qParam p τ₁ ^ (x.1 + 1) * qParam p τ₂ ^ (x.2.2 + 1))

noncomputable def singleLogTail (k : Fin 2) (c : CoeffFamily p) (ψ : ModMatrix p) (τ : ℍ) : ℂ :=
  ∑' x : ℕ × ZMod p, (c ψ 0 (if k = 0 then upperTriangular (x.1 + 1 : ℕ) x.2 0
      else upperTriangular 0 x.2 (-((x.1 + 1 : ℕ) : ℤ))) : ℂ) *
    Complex.log (1 - ZMod.stdAddChar x.2 * qParam p τ ^ (x.1 + 1))

def exponentSum2 (k : Fin 2) (c : CoeffFamily p) (ψ : ModMatrix p) (m₀ : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
    (if k = 0 then (a : ℤ) else d) * triangularCoeff c ψ a b d

noncomputable def normalizedProduct (c : CoeffFamily p) (ψ : ModMatrix p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₁ ^ (-exponentSum2 0 c ψ m₀) * qParam p τ₂ ^ (-exponentSum2 1 c ψ m₀) *
    finiteProduct c ψ m₀ τ₁ τ₂ * Complex.exp (logTail c ψ τ₁ τ₂)

noncomputable def partialProduct (c : CoeffFamily p) (ψ : ModMatrix p) (m₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  qParam p τ₂ ^ (-exponentSum2 1 c ψ m₀) * finiteProduct c ψ m₀ τ₁ τ₂ *
    Complex.exp (logTail c ψ τ₁ τ₂ + singleLogTail 0 c ψ τ₁)

noncomputable def discriminantTwist (k : Fin 2) (ψ : ModMatrix p) (τ : ℍ) : ℂ :=
  if ψ 1 0 = 0 then ModularForm.discriminant (ofComplex ((p : ℂ) * τ))
  else ModularForm.discriminant
    (ofComplex (((τ : ℂ) + ((if k = 0 then ψ 1 1 / ψ 1 0 else -ψ 0 0 / ψ 1 0).val : ℂ)) / p))

def levelFactor (ψ : ModMatrix p) : ℕ := if ψ 1 0 = 0 then p ^ 2 else 1

def jExponent (c : CoeffFamily p) (ψ : ModMatrix p) (m₀ : ℕ) : ℤ :=
  24 * ∑ k ∈ Finset.Icc 1 m₀, c ψ (-((p * k : ℕ) : ℤ) ^ 2) 0

noncomputable def modularRatio (c : CoeffFamily p) (ψ : ModMatrix p) (m₀ N₀ : ℕ) (τ₁ τ₂ : ℍ) : ℂ :=
  (p : ℂ) ^ (if ψ 1 0 = 0 then 12 * N₀ else 0) * normalizedProduct c ψ m₀ τ₁ τ₂ ^ 24 *
    (discriminantTwist 0 ψ τ₁ * discriminantTwist 1 ψ τ₂ /
      (ModularForm.discriminant τ₁ * ModularForm.discriminant τ₂)) ^ N₀ /
    (modularJ τ₁ - modularJ τ₂) ^ jExponent c ψ m₀

def firstCuspOrder (c : CoeffFamily p) (ψ : ModMatrix p) (m₀ N₀ : ℕ) : ℤ :=
  N₀ * ((levelFactor ψ : ℤ) + p) - 24 * exponentSum2 0 c ψ m₀

def secondCuspOrder (k : Fin 2) (c : CoeffFamily p) (ψ : ModMatrix p) (m₀ N₀ : ℕ) : ℤ :=
  24 * exponentSum2 k c ψ m₀ - N₀ * ((levelFactor ψ : ℤ) - p) - p * jExponent c ψ m₀

noncomputable def truncatedSeries (c : CoeffFamily p) (ψ : ModMatrix p) (m₀ : ℕ) :
    MvPowerSeries (Fin 2) (cyclotomicIntegers p) :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then 1 else
      (MvPowerSeries.X 1 ^ d - MvPowerSeries.C (zetaP p ^ b.val) * MvPowerSeries.X 0 ^ a) ^
        (24 * triangularCoeff c ψ a b d).toNat

noncomputable def fourierTransformRow (F : ModMatrix p → ModMatrix p → ℍ → ℂ) (ψ Y : ModMatrix p) (τ : ℍ) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    F ψ !![Y 0 0, v 0; Y 1 0, v 1] τ * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

def HasDoubleQExpansion (A : ℕ) (R : ℍ → ℍ → ℂ) (S : MvPowerSeries (Fin 2) (cyclotomicIntegers p)) : Prop :=
  ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im → modularJ τ₁ ≠ modularJ τ₂ →
    HasSum (fun e : Fin 2 →₀ ℕ => ((MvPowerSeries.coeff e S : cyclotomicIntegers p) : ℂ) *
      qParam p τ₁ ^ e 0 * qParam p τ₂ ^ e 1) ((qParam p τ₁ * qParam p τ₂) ^ A * R τ₁ τ₂)

open Classical in
noncomputable def latticeCoeff (c : CoeffFamily p) (ψ : ModMatrix p)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  if ∃ (k : ℤ) (g : SL(2, ℤ)), X = (p * k) • g.1 then 0
  else c ψ (-X.det) (X.map ((↑) : ℤ → ZMod p))

open Classical in
noncomputable def summedCoeff (c : CoeffFamily p) (t : ZMod p) (Y : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : ModMatrix p => ψ.det = t), latticeCoeff c ψ Y.adjugate

structure AuxiliaryData (c : CoeffFamily p) (m₀ N₀ : ℕ) (t : ZMod p) (A r : ℕ) (b : Fin r → ℍ → ℂ)
    (β : Fin r → ℕ → cyclotomicIntegers p) (n : ℕ) (m : ModMatrix p → Fin r → Fin r → cyclotomicIntegers p)
    (R : ModMatrix p → ℍ → ℍ → ℂ) : Prop where
  pos : 0 < N₀ / 50000 ∧ 0 < n
  pole : A ≤ 10 ^ 8 * p * (N₀ / 50000)
  expansion : ∀ i, HasShiftedQExpansion p A (b i) fun k => β i k
  base12 : ∀ (g : SL(2, ℤ)) i, ∃ i', ∀ τ, b i (g • τ) = b i' τ
  level : ∀ (g : SL(2, ℤ)) i, g.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ τ, b i (g • τ) = b i τ
  tensor : ∀ ψ τ₁ τ₂, ψ.det = t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂
  twist : ∀ σ : cyclotomicIntegers p ≃+* cyclotomicIntegers p, ∃ u : Equiv.Perm (Fin r),
    (∀ i k, σ (β i k) = β (u i) k) ∧ ∀ ψ, ψ.det = t → ∃ ψ', ψ'.det = t ∧ ∀ τ₁ τ₂,
      n * R ψ' τ₁ τ₂ = ∑ i, ∑ i', (σ (m ψ i i') : ℂ) * b (u i) τ₁ * b (u i') τ₂
  center_equivariant : ∀ ψ (g₁ g₂ : SL(2, ℤ)) τ₁ τ₂, ψ.det = t →
    R (g₂.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g₂ • τ₂) = R ψ τ₁ τ₂ ∧
      R ψ (g₁ • τ₁) τ₂ = R (ψ * g₁.1.map ((↑) : ℤ → ZMod p)) τ₁ τ₂
  cusp_of_orders_11223 : ∀ ψ (s : Finset (ℕ × ZMod p × ℕ)), ψ.det = t →
    (∀ z ∈ s, IsSmallModularWitness ψ !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)]) →
    ∃ (ζ : cyclotomicIntegers p) (G : MvPowerSeries (Fin 2) (cyclotomicIntegers p)),
      (ζ : ℂ) = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ e : Fin 2 →₀ ℕ,
        ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * ∏ z ∈ s,
          (MvPowerSeries.X 1 ^ z.2.2 - MvPowerSeries.C (ζ ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^
            (N₀ / 50000))
  agree : ∀ ψ, ψ.det = t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im → modularJ τ₁ ≠ modularJ τ₂ →
    R ψ τ₁ τ₂ = modularRatio c ψ m₀ N₀ τ₁ τ₂
  pole_eq_red : ∀ ψ, ψ.det = t → A = (secondCuspOrder 0 c ψ m₀ N₀).toNat
  shape : ∀ ψ, ψ.det = t → ∃ G : MvPowerSeries (Fin 2) (cyclotomicIntegers p), ∀ e : Fin 2 →₀ ℕ,
    ∑ i, ∑ i', m ψ i i' * β i (e 0) * β i' (e 1) = n * MvPowerSeries.coeff e (G * truncatedSeries c ψ m₀)

end ArithmeticResults
