/- Reading edition
Defines places, regular derivation flows, approximate p-adic logarithms, admissible disc
parameters, Gauss-type agreement data and atlases used to organise valuations on a
function field over a p-adic base.
-/

import P.Arithmetic.V.ValuationComplexesAndApproximateDerivations

noncomputable section
namespace ArithmeticCore.PadicCubicGrowth
open Classical ArithmeticCore.ValuationComplexes Polynomial IntermediateField

section
variable {p : ℕ} (K : Type) {F : Type} [Field K] [Field F] [Algebra K F]

def IsGeometricValuation (u : Valuation F Γ) : Prop := (∀ g, size2 (u g) = 0) ∧ ∀ c : K, secondaryOrder (u (algebraMap K F c)) = 0

variable {K}
structure RegularDerivationWithConstantKernel (D : Derivation K F F) : Prop where
  ker : ∀ g, D g = 0 → ∃ c : K, g = algebraMap K F c
  reg : ∀ u, IsGeometricValuation K u → ∀ g, u g ≤ 1 → u (D g) ≤ 1
  const : ∀ g : F, (∀ u, IsGeometricValuation K u → u g ≤ 1) → ∃ c : K, g = algebraMap K F c

def ValuationResidueCompatibility (p : ℕ) (K : Type) [Field K] [Algebra K F] (pairing_radical_bound : Set F) (w : Valuation F Γ) (δ : F → F)
    (u : Valuation F Γ) : Prop :=
  (∀ g ∈ pairing_radical_bound, (w g ≤ 1 → u g ≤ 1) ∧
    ∀ c : K, c ≠ 0 → u (g - algebraMap K F c) < 1 → w g = w (algebraMap K F c)) ∧
  ∀ g (c : K), c ≠ 0 → u (g - algebraMap K F c) < 1 → ∃ c' : K, u (δ g - algebraMap K F c') < 1 ∧
    w (algebraMap K F c' - δ (algebraMap K F c)) ≤ w p * w (algebraMap K F c)

variable {D : Derivation K F F}
def IsLogDerivativeCompatible (S : DirectionalValuationSystem p K F D) (d : S.Dir) : Prop := ∃ c : K, c ≠ 0 ∧ ∀ g, g ≠ 0 →
  S.projectedUnitValuation (secondaryOrder (S.w d g) * algebraMap K F c) ≤ S.projectedUnitValuation (D g / g) ∧
  ∀ κ : K, S.projectedUnitValuation (D g / g - algebraMap K F κ) < S.projectedUnitValuation (algebraMap K F κ) →
    S.projectedUnitValuation (secondaryOrder (S.w d g) * algebraMap K F c) = S.projectedUnitValuation (algebraMap K F κ)

structure Core {base : Set F} {pairing_radical_bound : (F → F) → Set F} (C : Complex p K F D base pairing_radical_bound) where
  core : C.V → Prop
  up : ∀ x, (C.S x).Dir
  permutePairing : ∀ x, Bool → (C.S x).Dir
  height : C.V → ℕ
  side : ∀ e e', C.Edge e e' → (¬ core e'.1 ∧ e'.2 = up e'.1 ∧ height e'.1 < height e.1) ∨
    (¬ core e.1 ∧ e.2 = up e.1) ∨
    (core e.1 ∧ core e'.1 ∧ IsLogDerivativeCompatible (C.S e.1) e.2 ∧ ∃ b, e.2 = permutePairing e.1 b)
  full : ∀ g ∈ base, ∀ h ∈ base, D (g / h) ≠ 0 → ∃ x d, (C.S x).w d g < (C.S x).w d h
  marks : ∀ u, IsGeometricValuation K u → (∃ g ∈ base, secondaryOrder (u g) ≠ 0) →
    ∃ x d, ValuationResidueCompatibility p K (pairing_radical_bound ((C.S x).δ d)) ((C.S x).w d) ((C.S x).δ d) u

structure NormalizedWeierstrassModel (D : Derivation K F F) (α : K) (x y : F) : Prop where
  eq : y ^ 2 + algebraMap K F α * x * y + y = x ^ 3
  free : Transcendental K x
  gen : K⟮x, y⟯ = ⊤
  field : D x = 2 * y + algebraMap K F α * x + 1
end

section
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (PadicAlgCl p) F]
  (l : PadicAlgCl p → PadicAlgCl p)
local notation "K" => PadicAlgCl p
local notation "ι" => algebraMap (PadicAlgCl p) F

def isApproxLog : Prop := (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : K)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : K)‖ * max ‖a‖ ‖b‖) ∧ ‖l p - 1‖ ≤ ‖(p : K)‖

variable {p}
def InOpenDiscOrAnnulus (c a : K) : Prop := ‖a‖ < 1 ∧ (c = 0 ∨ ‖c‖ < ‖a‖)
def AdmissibleRadius (c a ρ : K) : Prop := (InOpenDiscOrAnnulus c a ∨ a = 0) ∧ ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ ‖c‖ < max ‖a‖ ‖ρ‖

variable {F}
structure Hypotheses2 (D : Derivation K F F) (z : F) (c : K) where
  v : K → K → Valuation F Γ
  u : K → Valuation F Γ
  thin : ‖c‖ < 1
  real : ∀ a ρ g, secondaryOrder (v a ρ g) = 0
  norm : ∀ a ρ (t : K), size2 (v a ρ (ι t)) = Real.log ‖t‖
  coneMetricMatrix : ∀ a ρ, AdmissibleRadius c a ρ → ∀ P : K[X],
    v a ρ (aeval ((z - ι a) / ι ρ) P) = P.support.sup fun n => v a ρ (ι (P.coeff n))
  target_matches : ∀ a ρ b σ, AdmissibleRadius c a ρ → AdmissibleRadius c b σ → ‖ρ‖ = ‖σ‖ → ‖a - b‖ ≤ ‖ρ‖ → v a ρ = v b σ
  place : ∀ a, InOpenDiscOrAnnulus c a → IsGeometricValuation K (u a) ∧ secondaryOrder (u a (z - ι a)) = 1
  split : ∀ g, g ≠ 0 → ∃ P Q : K[X], (∀ a ρ, AdmissibleRadius c a ρ → v a ρ (g * aeval z Q / aeval z P - 1) < 1) ∧
    ∀ a, InOpenDiscOrAnnulus c a → ∃ t : K, ‖t‖ < 1 ∧ u a (g * aeval z Q / aeval z P - 1 - ι t) < 1
  dense : ∀ a ρ, AdmissibleRadius c a ρ → ∀ g (t : K), t ≠ 0 → ∃ P Q : K[X],
    v a ρ (g - aeval z P / aeval z Q) < v a ρ (ι t)
  profile_le_add_abs : ∀ a ρ, AdmissibleRadius c a ρ → ∀ g, v a ρ (D g * ι ρ) ≤ v a ρ g * v a ρ (D z)

structure AdmissibleTransformation (D : Derivation K F F) (z : F) (c : K) extends Hypotheses2 D z c where
  δ : K → F → F
  ap : ∀ a ρ, AdmissibleRadius c a ρ → IsApproximateDerivation2 p (v a ρ) (δ a)
  constants5 : ∀ a (t : K), δ a (ι t) = ι (t * l t)
  compat : ∀ a b ρ, AdmissibleRadius c a ρ → AdmissibleRadius c b ρ → ‖a - b‖ ≤ ‖ρ‖ →
    ∃ φ : F, ∀ g, v a ρ (δ b g - δ a g - φ * D g) ≤ v a ρ p * v a ρ g
  proveFueterPolyaFromIntegerStatement : ∀ a b g, InOpenDiscOrAnnulus c b → u b g ≤ 1 → u b (δ a g) ≤ 1
  centre : ∀ a g, InOpenDiscOrAnnulus c a → u a (δ a g) ≤ u a g ∧ ∀ t : K, t ≠ 0 → u a (g - ι t) < 1 →
    ∃ t' : K, u a (δ a g - ι t') < 1 ∧ ‖t' - t * l t‖ ≤ ‖(p : K)‖ * ‖t‖

variable {l}
def AdmissibleTransformation.Germ {D : Derivation K F F} {z : F} {c : K} (H : AdmissibleTransformation l D z c) (b : Bool)
    (w : Valuation F Γ) : Prop := (b = false → c ≠ 0) ∧ ∀ g, g ≠ 0 → ∃ r : ℝ, r < 1 ∧ ∀ ρ, AdmissibleRadius c 0 ρ →
      r < ‖if b then ρ else c / ρ‖ →
      size2 (H.v 0 ρ g) = size2 (w g) + secondaryOrder (w g) * Real.log ‖if b then ρ else c / ρ‖

def AdmissibleTransformation.normalizedField {D : Derivation K F F} {z : F} {c : K} (H : AdmissibleTransformation l D z c) : Prop :=
  ∃ κ : K, κ ≠ 0 ∧ ∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ (D z / (ι κ * if c = 0 then 1 else z) - 1) < 1

variable (l)
structure SquareStepRayCover (D : Derivation K F F) where
  V : Type
  finite : Finite V
  root : V
  S : V → DirectionalValuationSystem p K F D
  I : Type
  z : I → F
  c : I → K
  H : ∀ i, AdmissibleTransformation l D (z i) (c i)
  mkLabeled : (Σ x, (S x).Dir) → I × Bool
  inj : Function.Injective mkLabeled
  jet_block_map_eq_top : ∀ i b, (b = false → c i ≠ 0) → ∃ e, mkLabeled e = (i, b)
  germ : ∀ e, (H (mkLabeled e).1).Germ (mkLabeled e).2 ((S e.1).w e.2) ∧ (S e.1).δ e.2 = (H (mkLabeled e).1).δ 0
  one4 : ∀ i, (H i).normalizedField
  two : ∀ x, ∃ t : Bool → (S x).Dir, ∀ d, c (mkLabeled ⟨x, d⟩).1 ≠ 0 → ∃ b, d = t b
  conn : ∀ x, Relation.ReflTransGen (fun y y' => ∃ d d', (mkLabeled ⟨y, d⟩).1 = (mkLabeled ⟨y', d'⟩).1) root x
  unmatched_card_bound_of_mixing : ∀ g : F, {i | ∃ a, InOpenDiscOrAnnulus (c i) a ∧ secondaryOrder ((H i).u a g) ≠ 0}.Finite
  all : ∀ u, IsGeometricValuation K u → (∃ g, secondaryOrder (u g) ≠ 0) → ∃ i a, InOpenDiscOrAnnulus (c i) a ∧ ∀ g, u g ≤ 1 ↔ (H i).u a g ≤ 1

variable {l}
structure IsIntegralAnnulusPresentation (z : F) (c : K) (η : F) (Φ : MvPolynomial (Fin 3) K) : Prop where
  thin : ‖c‖ < 1
  free : Transcendental K z
  gen : K⟮z, η⟯ = ⊤
  int : ∀ m, ‖Φ.coeff m‖ ≤ 1
  zero : ‖Φ.coeff 0‖ < 1
  one : ‖Φ.coeff (Finsupp.single 2 1)‖ < 1
  root : η = MvPolynomial.aeval ![z, ι c / z, η] Φ
  least : (X - MvPolynomial.aeval ![C z, C (ι c / z), X] Φ : F[X]).natDegree = Module.finrank K⟮z⟯ F

def compare_of_coordinate_dependence (z : F) (c : K) (η : F) : Set F := {g | ∃ A B : MvPolynomial (Fin 3) K, (∀ m, ‖A.coeff m‖ ≤ 1) ∧
  (∀ m, ‖B.coeff m‖ ≤ 1) ∧ ‖B.coeff 0‖ = 1 ∧
  g = MvPolynomial.aeval ![z, ι c / z, η] A / MvPolynomial.aeval ![z, ι c / z, η] B}

structure Hypotheses2.IsAdapted3 {D : Derivation K F F} {z : F} {c : K} (H : Hypotheses2 D z c) (η : F) : Prop where
  small : ∀ a ρ, AdmissibleRadius c a ρ → H.v a ρ η < 1
  value : ∀ a, InOpenDiscOrAnnulus c a → ∃ t : K, ‖t‖ < 1 ∧ H.u a (η - ι t) < 1
  only : ∀ a u (t : K), InOpenDiscOrAnnulus c a → IsGeometricValuation K u → u (z - ι a) < 1 → ‖t‖ < 1 → u (η - ι t) < 1 →
    ∀ g, u g ≤ 1 ↔ H.u a g ≤ 1
def HasCoprimeRationalUnitFactorization (z : F) (c : K) (η : F) : Prop := ∀ g : F, g ≠ 0 → ∃ P Q : K[X], IsCoprime P Q ∧ P ≠ 0 ∧ Q ≠ 0 ∧
  g * aeval z Q / aeval z P ∈ compare_of_coordinate_dependence z c η ∧ aeval z P / (g * aeval z Q) ∈ compare_of_coordinate_dependence z c η
def AdmissibleWeierstrassParameter (α : K) : Prop := (‖α‖ ≤ 1 ∧ ‖α ^ 3 - 27‖ = 1) ∨ 1 < ‖α‖
end

end ArithmeticCore.PadicCubicGrowth
