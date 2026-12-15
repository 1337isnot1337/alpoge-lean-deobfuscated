/- Reading edition
Defines places, relative log discriminants, normal crossings, smooth proper varieties,
divisors, big and canonical divisors, local height functions, proximity functions, and
truncated counting functions.
-/

module
public import P.Vojta.S.SchemeChartsAndBadPlaces
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Flat.Basic

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter ArithmeticCore.V.SchemeSetting2

abbrev IndexSet (F : Type) [Field F] [NumberField F] : Type := InfinitePlace F ⊕ FinitePlace F

namespace IndexSet
variable {F : Type} [Field F] [NumberField F]

def norm : IndexSet F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x

def logNorm2 : IndexSet F → ℝ
  | .inl _ => 0
  | .inr v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)

def bound (w : IndexSet F) (N : ℕ+) : ℝ := max (w.norm ((N : ℕ) : F)) (w.norm ((N : ℕ) : F))⁻¹

def IsCompatibleOver {k : Type} [Field k] [NumberField k] [Algebra k F] (w : IndexSet F) (v : IndexSet k) : Prop :=
  ∀ c : k, w.norm (algebraMap k F c) < 1 ↔ v.norm c < 1
end IndexSet

def relLogDiscriminant (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F] : ℝ :=
  Real.log |(discr F : ℝ)| / finrank k F - Real.log |(discr k : ℝ)|

def IsCotangentIndependent {R : Type} [CommRing R] [IsLocalRing R] {r : ℕ} (z : Fin r → R) : Prop :=
  (∀ i, z i ∈ maximalIdeal R) ∧ ∀ c : Fin r → R, ∑ i, c i * z i ∈ maximalIdeal R ^ 2 → ∀ i, c i ∈ maximalIdeal R

def IsNormalCrossing {A : Type} [CommRing A] [IsLocalRing A] (h : A) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R) (_ : Algebra A R),
    Module.Flat A R ∧ Algebra.FormallySmooth A R ∧ (maximalIdeal A).map (algebraMap A R) = maximalIdeal R ∧
      ∃ (r : ℕ) (z : Fin r → AdicCompletion (maximalIdeal R) R), IsCotangentIndependent z ∧
        Associated (algebraMap R _ (algebraMap A R h)) (∏ i, z i)

structure Variety2 (k : Type) [Field k] : Type 1 where
  X : Scheme.{0}
  toBase : X ⟶ Spec (CommRingCat.of k)
  [isIntegral : IsIntegral X]
  [isProper : IsProper toBase]
  dim : ℕ
  [smooth : SmoothOfRelativeDimension dim toBase]
  [algebra : Algebra k X.functionField]
  algebraMap_eq : algebraMap k X.functionField =
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ toBase.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

attribute [instance] Variety2.isIntegral Variety2.isProper Variety2.smooth Variety2.algebra

namespace Variety2
variable {k : Type} [Field k] (V : Variety2 k)

abbrev K : Type := V.X.functionField

structure RationalPoint2 (F : Type) [Field F] [Algebra k F] where
  pt : V.X
  eval : V.X.presheaf.stalk pt →+* F
  isLocalHom : IsLocalHom eval
  eval_const : ∀ c a, algebraMap _ V.K a = algebraMap k V.K c → eval a = algebraMap k F c

variable {V}

def RationalPoint2.value2 {F : Type} [Field F] [Algebra k F] (P : V.RationalPoint2 F) : V.K → F :=
  Function.extend (algebraMap (V.X.presheaf.stalk P.pt) V.K) P.eval 0

def IsUnitAt2 (x : V.X) (f : V.K) : Prop := f ≠ 0 ∧ IsRegularAt2 x f ∧ IsRegularAt2 x f⁻¹

def AffineCoordinates (U : V.X.affineOpens) {s : ℕ} (t : Fin s → V.K) : Prop :=
  ∀ f, (∀ x ∈ U.1, IsRegularAt2 x f) ↔ f ∈ Algebra.adjoin k (Set.range t)

def wedge2 (z : Fin V.dim → V.K) : ⋀[V.K]^V.dim Ω[V.K⁄k] :=
  exteriorPower.ιMulti V.K V.dim fun i => KaehlerDifferential.D k V.K (z i)

def IsRegularFormAt2 (x : V.X) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ∃ (T : ℕ) (c : Fin T → V.K) (z : Fin T → Fin V.dim → V.K), (∀ a, IsRegularAt2 x (c a)) ∧
    (∀ a i, IsRegularAt2 x (z a i)) ∧ ω = ∑ a, c a • wedge2 (z a)

variable (V) in
structure Divisor2 where
  eqn : V.X → V.K
  locally : ∀ x, ∃ U : V.X.Opens, x ∈ U ∧ ∀ y ∈ U, IsUnitAt2 y (eqn x / eqn y)

namespace Divisor2
variable (D : V.Divisor2)

def IsEquationOn2 (U : V.X.affineOpens) (f : V.K) : Prop := ∀ x ∈ U.1, IsUnitAt2 x (f / D.eqn x)

def support2 : Set V.X := {x | ¬ IsUnitAt2 x (D.eqn x)}

def PoleOrderAtMost (m : ℕ) (f : V.K) : Prop := ∀ x, IsRegularAt2 x (f * D.eqn x ^ m)

def IsBig2 : Prop :=
  ∃ c > (0 : ℝ), ∃ᶠ m : ℕ in atTop, c * m ^ V.dim ≤ finrank k (Submodule.span k {f | D.PoleOrderAtMost m f})

def IsDivisorOf2 (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  ω ≠ 0 ∧ ∀ x f, IsRegularFormAt2 x (f • ω) ↔ IsRegularAt2 x (f * D.eqn x)

def IsCanonical2 : Prop := ∃ ω, D.IsDivisorOf2 ω

def IsNormalCrossings2 : Prop := ∀ x : V.X, IsClosed ({x} : Set V.X) →
  ∃ h : V.X.presheaf.stalk x, algebraMap _ V.K h = D.eqn x ∧ IsNormalCrossing h
end Divisor2

variable (V) in
def LocalHeight2 : Type 1 := ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.RationalPoint2 F → IndexSet F → ℝ

def Divisor2.IsWeilFunction2 (D : V.Divisor2) (l : V.LocalHeight2) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (f : V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧ D.IsEquationOn2 U f ∧
    AffineCoordinates U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (w : IndexSet F),
      P.pt ∈ U.1 → P.pt ∉ D.support2 → (∀ j, w.norm (P.value2 (t j)) ≤ w.bound N) →
        |l F P w + Real.log (w.norm (P.value2 f))| ≤ Real.log (w.bound N')

namespace LocalHeight2
variable (l : V.LocalHeight2) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.RationalPoint2 F)

def height2 : ℝ := (∑ᶠ w, l F P w) / finrank k F

variable [NumberField k] (S : Finset (IndexSet k))

def proximity : ℝ := (∑ᶠ (w : IndexSet F) (_ : ∃ v ∈ S, w.IsCompatibleOver v), l F P w) / finrank k F

def truncatedCount2 : ℝ := (∑ᶠ (w : IndexSet F) (_ : ∀ v ∈ S, ¬ w.IsCompatibleOver v), min (l F P w) w.logNorm2) / finrank k F
end LocalHeight2

end Variety2
end ArithmeticCore.Complete2
