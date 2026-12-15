/- Reading edition
Packages statements on atypical intersections, finiteness on curves, density criteria for
graph-type special points, Hodge-equation degree bounds and field-degree height bounds
into one main conclusions proposition.
-/

import P.PureShimura.W.WeaklySpecialStrataAndDefect

set_option autoImplicit false
noncomputable section
namespace PureShimura2
open Matrix

variable {n : ℕ} (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def AtypicalIntersectionsContained : Prop :=
  ∀ V S, Subvariety2 L J₀ Γ V → IsLeast {S | IsSpecialSet L J₀ Γ S ∧ V ⊆ S} S → ∃ W, Closed2 L J₀ Γ W ∧ ¬ V ⊆ W ∧
    ∀ T, IsSpecialSet L J₀ Γ T → T ⊆ S → dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ W

def AtypicalCurveFiniteness : Prop :=
  ∀ V S, Subvariety2 L J₀ Γ V → dim L J₀ Γ V = 1 → IsLeast {S | IsSpecialSet L J₀ Γ S ∧ V ⊆ S} S →
    ∃ F : Set (Fin n → ℝ), F.Finite ∧ ∀ T, IsSpecialSet L J₀ Γ T → T ⊆ S → dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S →
      ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, act2 γ J ∈ F

def IsRationalLieHull (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ J ∈ realSpanOfRat U

section
variable {m : ℕ} (L' : LieLattice2 m)

def IsLieHomOn (U : Submodule ℚ (Fin m → ℚ)) (φ : Matrix (Fin n) (Fin m) ℚ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, φ *ᵥ (ad L' ℚ x *ᵥ y) = ad L ℚ (φ *ᵥ x) *ᵥ (φ *ᵥ y)

def imagePointsOfMorphisms (P : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {J | ∃ U φ, IsRationalLieHull L' U P ∧ IsLieHomOn L L' U φ ∧ J = φ.map (Rat.cast : ℚ → ℝ) *ᵥ P}

def graphSpecialPoints (P : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {J | ∃ G : Submodule ℚ ((Fin m → ℚ) × (Fin n → ℚ)),
    (∀ x ∈ G, ∀ y ∈ G, (ad L' ℚ x.1 *ᵥ y.1, ad L ℚ x.2 *ᵥ y.2) ∈ G) ∧
    (P, J) ∈ Submodule.span ℝ {z | ∃ x ∈ G, z = (fun i => (x.1 i : ℝ), fun i => (x.2 i : ℝ))} ∧
    ∀ b, (0, b) ∈ G → (ad L ℝ J *ᵥ fun i => (b i : ℝ)) = 0}
end

def IsZariskiDenseIn (A V : Set (Fin n → ℝ)) : Prop := ∀ W, Closed2 L J₀ Γ W → A ∩ V ⊆ W → V ⊆ W

def DensityImpliesSpecial : Prop :=
  ∀ (m : ℕ) (L' : LieLattice2 m), ∀ P ∈ periodPoints2 L', ∀ V, Subvariety2 L J₀ Γ V →
    (IsZariskiDenseIn L J₀ Γ (imagePointsOfMorphisms L L' P) V → IsWeaklySpecial L J₀ Γ V) ∧ (IsZariskiDenseIn L J₀ Γ (graphSpecialPoints L L' P) V → IsWeaklySpecial L J₀ Γ V)

def DefinedByLowDegreeForms (δ : ℕ) (V : Set (Fin n → ℝ)) : Prop :=
  ∃ T : Set (Frame2 L J₀ → ℂ), (∀ f ∈ T, ∃ k ≤ δ, IsForm2 L J₀ Γ k f) ∧
    V = {J ∈ hermitianDomain2 L J₀ | ∀ f ∈ T, ∀ B, IsAdaptedFrame2 L J₀ J B → f B = 0}

def OptimalFiniteness : Prop :=
  (∀ V, Closed2 L J₀ Γ V → ∃ δ, DefinedByLowDegreeForms L J₀ Γ δ V) ∧
    ∀ δ, ∃ C : ℕ, ∀ V, DefinedByLowDegreeForms L J₀ Γ δ V → {W | Optimal2 L J₀ Γ V W}.encard ≤ C ∧
      ∀ W, Optimal2 L J₀ Γ V W → ∃ Z, DefinedByLowDegreeForms L J₀ Γ C Z ∧ Maximal (fun Y => Subvariety2 L J₀ Γ Y ∧ Y ⊆ Z) W

structure SeparatingForms where
  r : ℕ
  k : ℕ
  f : Fin r → Frame2 L J₀ → ℂ
  form : ∀ i, IsForm2 L J₀ Γ k (f i)
  ne : ∀ J B, IsAdaptedFrame2 L J₀ J B → ∃ i, f i B ≠ 0
  sep : ∀ J B J' B', IsAdaptedFrame2 L J₀ J B → IsAdaptedFrame2 L J₀ J' B' → (∀ i j, f i B * f j B' = f j B * f i B') →
    ∃ γ ∈ Γ, J' = act2 γ J

variable {L J₀ Γ} in
def SeparatingForms.IsDefinedOverDegree (c : SeparatingForms L J₀ Γ) (s : Finset ℂ) (d : ℕ) (J : Fin n → ℝ) : Prop :=
  J ∈ hermitianDomain2 L J₀ ∧ ∃ E : IntermediateField (Subfield.closure (s : Set ℂ)) ℂ,
    FiniteDimensional (Subfield.closure (s : Set ℂ)) E ∧ Module.finrank (Subfield.closure (s : Set ℂ)) E ≤ d ∧
      ∀ B, IsAdaptedFrame2 L J₀ J B → ∀ i j, c.f i B / c.f j B ∈ E

def Small2 (U : Submodule ℚ (Fin n → ℚ)) (N : ℕ) : Prop :=
  U ≤ Submodule.span ℚ {x ∈ U | ∃ a : Fin n → ℤ, (x = fun i => (a i : ℚ)) ∧ ∀ i, |a i| ≤ N}

def SpecialPointsAlgebraic : Prop :=
  Nonempty (SeparatingForms L J₀ Γ) ∧ ∀ c : SeparatingForms L J₀ Γ, ∃ s, ∀ S, IsSpecialSet L J₀ Γ S → dim L J₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.IsDefinedOverDegree s d J

def BoundedLeafRepresentative : Prop :=
  ∀ (c : SeparatingForms L J₀ Γ) s, ∃ e : ℕ, ∀ d J, c.IsDefinedOverDegree s d J → ∃ γ ∈ Γ, ∃ U, IsLeast {U | IsRationalLieHull L U (act2 γ J)} U ∧
    Small2 U ((d + 1) ^ e) ∧ IsLeast {S | IsSpecialSet L J₀ Γ S ∧ J ∈ S} (leftLeaf L J₀ Γ U (act2 γ J))

def BoundedDenominators : Prop :=
  ∀ (c : SeparatingForms L J₀ Γ) s, ∃ e : ℕ, ∀ d J U φ, IsLeast {U | IsRationalLieHull L U J} U → IsLieHomOn L L U φ → c.IsDefinedOverDegree s d J →
    c.IsDefinedOverDegree s d (φ.map (Rat.cast : ℚ → ℝ) *ᵥ J) → ∃ N : ℕ, 0 < N ∧ N ≤ (d + 1) ^ e ∧ ∀ a : Fin n → ℤ,
      (fun i => (a i : ℚ)) ∈ U → ∃ b : Fin n → ℤ, ((N : ℚ) • φ *ᵥ fun i => (a i : ℚ)) = fun i => (b i : ℚ)

def MainStatements : Prop :=
  ∀ (n : ℕ) (L : LieLattice2 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ periodPoints2 L → IsArithmeticSubgroup L J₀ Γ →
    AtypicalIntersectionsContained L J₀ Γ ∧ AtypicalCurveFiniteness L J₀ Γ ∧ DensityImpliesSpecial L J₀ Γ ∧ OptimalFiniteness L J₀ Γ ∧ SpecialPointsAlgebraic L J₀ Γ ∧ BoundedLeafRepresentative L J₀ Γ ∧
      BoundedDenominators L J₀ Γ

end PureShimura2
