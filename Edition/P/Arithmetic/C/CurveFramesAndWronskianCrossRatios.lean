/- Reading edition
Defines Wronskians, their vanishing loci, cross ratios of tricanonical sections and
compatibility conditions for extending curve frames across fields.
-/

import P.Arithmetic.M.ModuliHeightWronskianStatements

noncomputable section

namespace ArithmeticCore.CurveModuli.IsometryClass

open ValuedFunctionFields Conjugation
open scoped Classical

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def wronskian5 (D : Derivation k F F) {r : ℕ} (e : Fin r → F) : F := (Matrix.of fun i l : Fin r => D^[i] (e l)).det

def wt (n r : ℕ) : ℕ := n * r + r.choose 2

variable (X : Frame k F)

def Vanishes (n : ℤ) (y : Place5 k F) (q : F) : Prop := y.OrderAtLeast3 (1 - n * X.K y) q

def wronskianZeroLocus (n : ℕ) : Set (Place5 k F) :=
  {y | ∃ (r : ℕ) (e : Fin r → F), IsBasisOf k e (X.R n 0) ∧ Vanishes X (wt n r) y (wronskian5 X.D e)}

def placeDivisor (T : Finset (Place5 k F)) : Divisor2 k F := ∑ y ∈ T, Finsupp.single y 1

def tricanonicalSectionGenerators (S : Set (Place5 k F)) : Set F := {q | q ≠ 0 ∧ ∃ T : Finset (Place5 k F), ↑T ⊆ S ∧ X.R 3 (-placeDivisor T) = k ∙ q}

def sectionCrossRatios (S : Set (Place5 k F)) : Set k := {c | ∃ q ∈ tricanonicalSectionGenerators X S, ∃ q' ∈ tricanonicalSectionGenerators X S, ∃ y ∈ S, ∃ y' ∈ S,
  ¬Vanishes X 3 y q' ∧ ¬Vanishes X 3 y' q ∧ c = y.val (q / q') * y'.val (q' / q)}

variable {k' F' : Type} [Field k'] [Field F'] [Algebra k' F']

structure FrameBaseChange (X' : Frame k' F') (i : k →+* k') (j : F →+* F') (π : Place5 k F → Place5 k' F') (u : F') : Prop where
  ne : u ≠ 0
  inj : Function.Injective π
  comm : ∀ a, j (algebraMap k F a) = algebraMap k' F' (i a)
  exists_dualising_nodal_derivation2 : ∀ f, X'.D (j f) = u * j (X.D f)
  on : ∀ P, X'.K (π P) + (π P).order3 u = X.K P ∧ ∀ f, (π P).order3 (j f) = P.order3 f
  off : ∀ P', P' ∉ Set.range π → X'.K P' + P'.order3 u = 0 ∧ ∀ f, P'.order3 (j f) = 0
  val : ∀ P f, P.OrderAtLeast3 0 f → (π P).val (j f) = i (P.val f)
  spanMap : ∀ (n : ℤ) E, X'.R n (Finsupp.mapDomain π E) = .span k' ((fun q => u ^ n * j q) '' X.R n E)
  indep : ∀ (r : ℕ) (v : Fin r → F), LinearIndependent k v → LinearIndependent k' (j ∘ v)

end

def ForAllFrameBaseChanges (p : ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']
    (_ : Frame k F) (_ : Frame k' F') (_ : k →+* k'), (Place5 k F → Place5 k' F') → Prop) : Prop :=
  ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F'] [Algebra k' F']
    [IsCurveFunctionField k' F'] (X : Frame k F) (X' : Frame k' F') (i : k →+* k') (j : F →+* F') (π : Place5 k F → Place5 k' F')
    (u : F'), FrameBaseChange X X' i j π u → p k F k' F' X X' i π

def DescendsTo (k₀ k F : Type) [Field k₀] [Field k] [Field F] [Algebra k₀ k] [Algebra k F] : Prop :=
  ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra k₀ F₀) (_ : IsCurveFunctionField k₀ F₀) (j : F₀ →+* F), IsFunctionFieldBaseChange (algebraMap k₀ k) j

end ArithmeticCore.CurveModuli.IsometryClass
