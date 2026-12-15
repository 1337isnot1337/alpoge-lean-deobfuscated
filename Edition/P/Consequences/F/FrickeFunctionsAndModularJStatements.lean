/- Reading edition
Defines lattice invariants, ℘ at p-torsion points, Fricke functions and Hecke-type
polynomials on ℍ, and states properties of j such as surjectivity, ramification, growth,
integral q-expansions and Galois compatibility.
-/

module
public import P.Consequences.T.TorsionIsogenyAndExplicitPrimeBounds

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups NNReal

noncomputable def periodPairOf (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h2 := congrArg Complex.im h
    have h1 := congrArg Complex.re h
    simp only [Complex.real_smul, mul_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      coe_re, Complex.ofReal_im, coe_im, zero_mul, sub_zero, Complex.zero_re, Complex.add_im,
      Complex.mul_im, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at h1 h2
    have ht : t = 0 := by
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd h2 τ.im_pos.ne'
    subst ht
    simpa using h1

noncomputable def torsionPoint (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (((v 0).val : ℂ) - ((v 1).val : ℂ) * τ) / p

noncomputable def latticeC4 (τ : ℍ) : ℂ := 12 * (periodPairOf τ).g₂

noncomputable def latticeC6 (τ : ℍ) : ℂ := 216 * (periodPairOf τ).g₃

noncomputable def latticeDiscriminant (τ : ℍ) : ℂ := (latticeC4 τ ^ 3 - latticeC6 τ ^ 2) / 1728

noncomputable def latticeJ (τ : ℍ) : ℂ := latticeC4 τ ^ 3 / latticeDiscriminant τ

noncomputable def torsionWeierstrassP (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (periodPairOf τ).weierstrassP (torsionPoint p v τ)

noncomputable def frickeFunction (k : Fin 3) (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  match k with
  | 0 => latticeC4 τ * latticeC6 τ * torsionWeierstrassP p v τ / latticeDiscriminant τ
  | 1 => latticeC4 τ ^ 2 * torsionWeierstrassP p v τ ^ 2 / latticeDiscriminant τ
  | 2 => latticeC6 τ * torsionWeierstrassP p v τ ^ 3 / latticeDiscriminant τ

def frickeScale (k : Fin 3) (p : ℕ) : ℕ := (12 * p) ^ (k.val + 1)

noncomputable def rootOfUnity (p : ℕ) [NeZero p] : ℂ := ZMod.stdAddChar (1 : ZMod p)

noncomputable def wpDifferenceRatio (p : ℕ) (a b : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (torsionWeierstrassP p a τ - torsionWeierstrassP p b τ) ^ 12 / latticeDiscriminant τ ^ 2

def jSurjectiveOrbits : Prop :=
  (∀ z : ℂ, ∃ τ : ℍ, modularJ τ = z) ∧ ∀ τ₁ τ₂ : ℍ, modularJ τ₁ = modularJ τ₂ ↔ ∃ g : SL(2, ℤ), g • τ₁ = τ₂

def jRamificationOrder : Prop :=
  ∀ τ₀ : ℍ, analyticOrderAt (fun z : ℂ => modularJ (ofComplex z) - modularJ τ₀) (τ₀ : ℂ) =
    if modularJ τ₀ = 0 then 3 else if modularJ τ₀ = 1728 then 2 else 1

def jLogGrowth : Prop :=
  ∀ τ ∈ ModularGroup.fd, |log⁺ ‖modularJ τ‖ - 2 * π * τ.im| ≤ 100

def latticeJEqJ : Prop := ∀ τ : ℍ, latticeJ τ = modularJ τ

def frickeInvariance : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    frickeFunction k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = frickeFunction k p v τ

def frickeIntegralExpansion : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p), v ≠ 0 → ∃ β : ℕ → ℂ,
    (∀ n, β n ∈ cyclotomicIntegers p) ∧
      HasShiftedQExpansion2 p p (fun τ => frickeScale k p * frickeFunction k p v τ) β

def frickeGaloisAction : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (s : ZMod p) (σ : ℂ ≃+* ℂ)
    (β β' : ℕ → ℂ), v ≠ 0 → s ≠ 0 → σ (rootOfUnity p) = rootOfUnity p ^ s.val →
    HasShiftedQExpansion2 p p (fun τ => frickeScale k p * frickeFunction k p v τ) β →
    HasShiftedQExpansion2 p p (fun τ => frickeScale k p * frickeFunction k p ![s * v 0, v 1] τ) β' →
      ∀ n, σ (β n) = β' n

def frickeRelations : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (τ : ℍ),
    frickeFunction 0 p v τ ^ 2 = (modularJ τ - 1728) * frickeFunction 1 p v τ ∧
      frickeFunction 0 p v τ ^ 3 = modularJ τ * (modularJ τ - 1728) * frickeFunction 2 p v τ

def wpDifferenceUnits : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : Fin 2 → ZMod p), a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    (∀ τ, torsionWeierstrassP p a τ ≠ torsionWeierstrassP p b τ) ∧ ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ cyclotomicIntegers p ∧ β' n ∈ cyclotomicIntegers p) ∧
      HasShiftedQExpansion2 p A (fun τ => p ^ m * wpDifferenceRatio p a b τ) β ∧
      HasShiftedQExpansion2 p A (fun τ => p ^ m / wpDifferenceRatio p a b τ) β'

open Classical in
def orbitPolynomialIntegral : Prop :=
  ∀ (A : Subring ℂ) (ι : Type) [Fintype ι] [MulAction SL(2, ℤ) ι] (n N : ℕ) (f : ι → ℍ → ℂ), 0 < n →
    (∀ a, ∃ β : ℕ → ℂ, (∀ k, β k ∈ A) ∧ HasShiftedQExpansion2 n N (f a) β) →
    (∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) →
    ∃ H : MvPolynomial (Option ι) (Polynomial A), ∀ τ : ℍ,
      ∏ e ∈ Finset.univ.filter (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
        (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (modularJ τ)) H

def matrixAgreementRigidity : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)), 7 ≤ p → μ.card ≤ 6 →
    (∀ a, ∃ U ∈ μ, M.mulVec a = U.mulVec (M'.mulVec a)) → ∃ U ∈ μ, M = U * M'

def puiseuxRootBound : Prop :=
  ∀ (K : Type) [Field K] (v : Valuation K ℝ≥0) (μ₀ : ℕ) (e : Fin 2 → ℕ) (x₀ x : Fin 2 → K)
    (Q : Polynomial (MvPolynomial (Fin 2) K)) (y : K), (∀ k, 0 < e k) → Q.Monic →
    (∀ k, v (x₀ k) ≤ 1 ∧ v (x k) ≤ 1) →
    (∀ i (m : Fin 2 →₀ ℕ), v ((MvPolynomial.aeval (fun k => MvPolynomial.X k +
      MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff m) ≤ 1) →
    (∀ i (m : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k => MvPolynomial.X k +
      MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff m ≠ 0 →
        (Q.natDegree - i) * μ₀ ≤ e 0 * m 0 + e 1 * m 1) →
    (Q.map (MvPolynomial.eval x)).eval y = 0 →
      v y ≤ (⨆ k, (v (x k - x₀ k) : ℝ≥0) ^ ((1 : ℝ) / e k)) ^ μ₀

def heckeMatrix (l : ℕ) : Option (Fin l) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![(l : ℤ), 0; 0, 1]
  | some k => !![1, (k.val : ℤ); 0, (l : ℤ)]

noncomputable def heckeAction (l : ℕ) (k : Option (Fin l)) (τ : ℍ) : ℍ :=
  ofComplex (match k with
    | none => (l : ℂ) * τ
    | some k => ((τ : ℂ) + k.val) / l)

noncomputable def kroneckerPolynomial (k : Fin 3) (p l : ℕ) [NeZero p] (τ : ℍ) :
    MvPolynomial (Option (Fin 2 → ZMod p)) ℂ :=
  let Ξ : (Fin 2 → ZMod p) → ℍ → ℂ := fun a σ => frickeScale k p * frickeFunction k p a σ
  let s := Finset.univ.filter fun a : Fin 2 → ZMod p => a ≠ 0
  (∏ B : Option (Fin l), (MvPolynomial.X none - ∑ a ∈ s, MvPolynomial.X (some a) *
    MvPolynomial.C (Ξ (((heckeMatrix l B).map ((↑) : ℤ → ZMod p)).mulVec a) (heckeAction l B τ)))) -
  (MvPolynomial.X none - ∑ a ∈ s, MvPolynomial.X (some a) * MvPolynomial.C (Ξ a τ ^ l)) *
  (MvPolynomial.X none ^ l - ∑ a ∈ s, MvPolynomial.X (some a) ^ l *
    MvPolynomial.C (Ξ ((l : ZMod p) • a) τ))

def kroneckerCongruence : Prop :=
  ∀ (k : Fin 3) (p l : ℕ) [Fact p.Prime], l.Prime → ¬ l ∣ 6 * p →
    (∀ (g : SL(2, ℤ)) (τ : ℍ), kroneckerPolynomial k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (kroneckerPolynomial k p l τ)) ∧
    ∀ (m : Option (Fin 2 → ZMod p) →₀ ℕ) (g : SL(2, ℤ)), ∃ (A : ℕ) (β : ℕ → ℂ),
      (∀ n, ∃ c ∈ cyclotomicIntegers p, β n = l * c) ∧
      HasShiftedQExpansion2 p A (fun τ => (kroneckerPolynomial k p l (g • τ)).coeff m) β

def jIntegralExpansion : Prop :=
  ∃ c : ℕ → ℤ, c 0 = 1 ∧ HasShiftedQExpansion2 1 1 modularJ fun n => (c n : ℂ)

def weierstrassPTransform : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    torsionWeierstrassP p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ 2 * torsionWeierstrassP p v τ

def stabilizerCard : Prop :=
  ∀ τ : ℍ, Nat.card {g : SL(2, ℤ) // g • τ = τ} =
    2 * (if modularJ τ = 0 then 3 else if modularJ τ = 1728 then 2 else 1)

def frickeFirstCoeffDifference : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∃ c : ℤ, c ≠ 0 ∧ c ∣ 12 * p ∧
    ∀ (s s' : ZMod p) (β β' : ℕ → ℂ),
      HasShiftedQExpansion2 p p (fun τ => frickeScale 0 p * frickeFunction 0 p ![s, -1] τ) β →
      HasShiftedQExpansion2 p p (fun τ => frickeScale 0 p * frickeFunction 0 p ![s', -1] τ) β' →
      β 0 = β' 0 ∧ β 1 - β' 1 = c * (rootOfUnity p ^ s.val - rootOfUnity p ^ s'.val)

end ArithmeticResults
