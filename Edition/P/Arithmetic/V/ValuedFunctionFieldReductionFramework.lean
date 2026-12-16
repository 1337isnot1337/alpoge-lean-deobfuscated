/- Reading edition
Defines the valued setting with algebraically closed residue field, Gauss norm axioms for
polynomials, reduction data for valuations on a function field, good coordinates, pole
separation choices and quantifiers over such settings.
-/

import P.Arithmetic.N.NodalConfigurationsAndReductionModels
import P.Arithmetic.N.NormMeanAndDegreeAxiomBundles
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields

open Module Polynomial
open scoped NNReal Classical

structure IsResidueSetting (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0) : Prop where
  char : CharZero L
  baseClosed : IsAlgClosed L
  closed : IsAlgClosed Ω
  const : ∀ a : L, a ≠ 0 → b (algebraMap L Ω a) = 1
  residue : ∀ a, b a ≤ 1 → ∃ c : L, b (a - algebraMap L Ω c) < 1
  small : ∃ c, c ≠ 0 ∧ b c < 1

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def gaussNorm2 (b : Valuation Ω ℝ≥0) (p : Polynomial Ω) : ℝ≥0 := p.support.sup fun k => b (p.coeff k)

def IsCoefficientwiseReduction (b : Valuation Ω ℝ≥0) (p : Polynomial Ω) (p' : Polynomial L) : Prop :=
  ∀ k, b (p.coeff k - algebraMap L Ω (p'.coeff k)) < 1

variable (L) in
structure GaussNormAxioms (b : Valuation Ω ℝ≥0) : Prop where
  coeff : ∀ p k, b (p.coeff k) ≤ gaussNorm2 b p
  exists_gauss_norm_eq_weighted_coeff : ∀ p, ∃ k, gaussNorm2 b p = b (p.coeff k)
  zero : ∀ p, gaussNorm2 b p = 0 ↔ p = 0
  add : ∀ p q, gaussNorm2 b (p + q) ≤ max (gaussNorm2 b p) (gaussNorm2 b q)
  mul : ∀ p q, gaussNorm2 b (p * q) = gaussNorm2 b p * gaussNorm2 b q
  const : ∀ c, gaussNorm2 b (C c) = b c
  lin : ∀ c, gaussNorm2 b (X - C c) = max 1 (b c)
  eval : ∀ p c, b c ≤ 1 → b (p.eval c) ≤ gaussNorm2 b p
  red : ∀ p, gaussNorm2 b p ≤ 1 → ∃ p' : Polynomial L, IsCoefficientwiseReduction b p p'
  uniq : ∀ p (p' p'' : Polynomial L), IsCoefficientwiseReduction b p p' → IsCoefficientwiseReduction b p p'' → p' = p''
  size : ∀ p (p' : Polynomial L), IsCoefficientwiseReduction b p p' → gaussNorm2 b p ≤ 1 ∧ (p' = 0 ↔ gaussNorm2 b p < 1)
  lift : ∀ p' : Polynomial L, IsCoefficientwiseReduction b (p'.map (algebraMap L Ω)) p'
  mulLe : ∀ p q (p' q' : Polynomial L), IsCoefficientwiseReduction b p p' → IsCoefficientwiseReduction b q q' → IsCoefficientwiseReduction b (p + q) (p' + q')
  addLe : ∀ p q (p' q' : Polynomial L), IsCoefficientwiseReduction b p p' → IsCoefficientwiseReduction b q q' → IsCoefficientwiseReduction b (p * q) (p' * q')
  matrixLift2 : ∀ (d : ℕ) (m : Matrix (Fin d) (Fin d) (Polynomial Ω)) (m' : Matrix (Fin d) (Fin d) (Polynomial L)),
    (∀ i j, IsCoefficientwiseReduction b (m i j) (m' i j)) → IsCoefficientwiseReduction b m.det m'.det
  between : ∀ c c' : Ω, b c < b c' → ∃ e, b c < b e ∧ b e < b c'
  exists_small2 : ∀ s : ℝ≥0, 0 < s → ∃ c, c ≠ 0 ∧ b c < s

def EnumeratesGaussValuations (b : Valuation Ω ℝ≥0) {ι : Type} (v : ι → Valuation F ℝ≥0) (z : F) : Prop :=
  ∀ w, IsGaussValuation2 b w z ↔ ∃ i, v i = w

def supValuation3 {ι : Type} [Fintype ι] (v : ι → Valuation F ℝ≥0) (a : F) : ℝ≥0 := Finset.univ.sup fun i => v i a

def IsValueGroupPreservingExtension (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) : Prop :=
  (∀ c, w (algebraMap Ω F c) = b c) ∧ ∀ f, ∃ c, w f = b c

variable (Ω) in
abbrev mapConstant (c : L) : F := algebraMap Ω F (algebraMap L Ω c)

def normalizedCoordinate2 (x : F) (a a' : Ω) : F := (x - algebraMap Ω F a) / algebraMap Ω F (a' - a)

structure SeparatedPoleChoice (b : Valuation Ω ℝ≥0) (B : Finset Ω) (p : Ω × Ω → Ω) : Prop where
  base_offDiag_eq : ∀ π ∈ B.offDiag, b (p π - π.1) = b (π.2 - π.1)
  off : ∀ π ∈ B.offDiag, ∀ a ∈ B, b (π.2 - π.1) ≤ b (p π - a)
  proximity2 : ∀ π ∈ B.offDiag, ∀ π' ∈ B.offDiag, π ≠ π' → b (π.2 - π.1) ≤ b (p π - p π')

def poleFunction (x : F) (p : Ω × Ω → Ω) (π : Ω × Ω) : F := algebraMap Ω F (π.2 - π.1) / (x - algebraMap Ω F (p π))

def NodalConfiguration.branchCanonicalOrder (S : NodalConfiguration L) (β : S.ComponentPlace) : ℤ := (S.X β.1).K β.2

namespace ReductionData5
variable {S : NodalConfiguration L} (V : ReductionData5 F S) (b : Valuation Ω ℝ≥0)

variable (Ω) in
def A (f : F) : Set F := {a | (∀ x : Place5 Ω F, x.OrderAtLeast3 0 f → x.OrderAtLeast3 0 a) ∧ ∀ i, V.v i a ≤ 1}

def ev (β : S.ComponentPlace) (a : F) : L := β.2.val (V.red β.1 a)

def IsRegular3 (f : F) (β : S.ComponentPlace) : Prop := β.2.OrderAtLeast3 0 (V.red β.1 f)

def Vanishes (β : S.ComponentPlace) (a : F) : Prop := V.v β.1 a ≤ 1 ∧ β.2.OrderAtLeast3 1 (V.red β.1 a)

variable (Ω) in
def Auxiliary3 (f : F) (β β' : S.ComponentPlace) : Prop := V.IsRegular3 f β ∧ V.IsRegular3 f β' ∧ ∀ a ∈ V.A Ω f, V.ev β a = V.ev β' a

def Compatibility2 (f : F) (β : S.ComponentPlace) (x : Place5 Ω F) : Prop :=
  V.IsRegular3 f β ∧ x.OrderAtLeast3 0 f ∧ ∀ a ∈ V.A Ω f, b (x.val a - algebraMap L Ω (V.ev β a)) < 1

variable (Ω) in
def normalizedReductionOrder (β : S.ComponentPlace) (a : F) : ℤ := β.2.order3 (V.red β.1 ((Classical.epsilon fun c : Ω => V.v β.1 (c • a) = 1) • a))

def Loc (β : S.ComponentPlace) (C : Place5 Ω F → Prop) : Set F :=
  {a | (∀ x, C x → x.OrderAtLeast3 0 a) ∧ V.v β.1 a ≤ 1 ∧ V.v (S.other4 β).1 a ≤ 1}

structure GaloisBasis : Prop where
  valuationCondition : ∀ i, IsValueGroupPreservingExtension b (V.v i)
  smul : ∀ i (c : Ω) a, V.v i (c • a) = b c * V.v i a
  scale : ∀ i a, a ≠ 0 → ∃ c : Ω, V.v i (c • a) = 1
  zero : ∀ i, V.red i 0 = 0
  one : ∀ i, V.red i 1 = 1
  neg : ∀ i a, V.v i a ≤ 1 → V.red i (-a) = -V.red i a
  sub : ∀ i a a', V.v i a ≤ 1 → V.v i a' ≤ 1 → V.red i (a - a') = V.red i a - V.red i a'
  pow : ∀ i a (n : ℕ), V.v i a ≤ 1 → V.red i (a ^ n) = V.red i a ^ n
  inv : ∀ i a, V.v i a = 1 → V.red i a⁻¹ = (V.red i a)⁻¹
  sum : ∀ i (J : Type) (s : Finset J) (a : J → F), (∀ j ∈ s, V.v i (a j) ≤ 1) →
    V.red i (∑ j ∈ s, a j) = ∑ j ∈ s, V.red i (a j)
  prod : ∀ i (J : Type) (s : Finset J) (a : J → F), (∀ j ∈ s, V.v i (a j) ≤ 1) →
    V.red i (∏ j ∈ s, a j) = ∏ j ∈ s, V.red i (a j)
  const : ∀ i (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → V.red i (algebraMap Ω F c) = algebraMap L (S.K i) l
  residue_map_smul : ∀ i (c : Ω) (l : L) a, b (c - algebraMap L Ω l) < 1 → V.v i a ≤ 1 → V.red i (c • a) = l • V.red i a
  poly : ∀ i f (p : Polynomial Ω) (p' : Polynomial L), V.v i f ≤ 1 → IsCoefficientwiseReduction b p p' →
    V.red i (aeval f p) = aeval (V.red i f) p'
  taylorGaussNorm : ∀ i f, IsGaussValuation2 b (V.v i) f ↔ V.v i f ≤ 1 ∧ ∀ l : L, V.red i f ≠ algebraMap L (S.K i) l
  parameterCondition : ∀ i, IsGaussValuation2 b (V.v i) (V.z i)
  reduceUnit : ∀ (β : S.ComponentPlace) a (c : Ω), V.v β.1 (c • a) = 1 → V.normalizedReductionOrder Ω β a = β.2.order3 (V.red β.1 (c • a))
  addMul : ∀ β a a', a ≠ 0 → a' ≠ 0 → V.normalizedReductionOrder Ω β (a * a') = V.normalizedReductionOrder Ω β a + V.normalizedReductionOrder Ω β a'
  constZero : ∀ β (c : Ω), c ≠ 0 → V.normalizedReductionOrder Ω β (algebraMap Ω F c) = 0

structure IsGoodCoordinate (f : F) : Prop where
  taylorGaussNorm : ∀ i, IsGaussValuation2 b (V.v i) f
  mem_or_inv_mem3 : ∀ c : Ω, f ≠ algebraMap Ω F c
  ring : ∃ R : Subring F, (R : Set F) = V.A Ω f
  self : f ∈ V.A Ω f
  const : ∀ c : Ω, b c ≤ 1 → algebraMap Ω F c ∈ V.A Ω f
  reg : ∀ a ∈ V.A Ω f, ∀ β, V.IsRegular3 f β → V.IsRegular3 a β
  point : ∀ a ∈ V.A Ω f, ∀ x : Place5 Ω F, x.OrderAtLeast3 0 f → b (x.val f) ≤ 1 → b (x.val a) ≤ 1
  val : ∀ a ∈ V.A Ω f, ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 →
    w a ≤ 1 ∧ ∀ l : L, w (f - mapConstant Ω l) < 1 → ∃ l' : L, w (a - mapConstant Ω l') < 1
  evalAdd2 : ∀ β, V.IsRegular3 f β → ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, V.ev β (a + a') = V.ev β a + V.ev β a'
  eventually_map_mul_on_finsets : ∀ β, V.IsRegular3 f β → ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, V.ev β (a * a') = V.ev β a * V.ev β a'
  evalConst : ∀ β (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → V.ev β (algebraMap Ω F c) = l
  fibre : ∀ l : L, {β : S.ComponentPlace | V.IsRegular3 f β ∧ V.ev β f = l}.Finite ∧
    ∀ i, ∃ P : Place5 L (S.K i), V.IsRegular3 f ⟨i, P⟩ ∧ V.ev ⟨i, P⟩ f = l
  fin : ∀ β, {β' | V.Auxiliary3 Ω f β β'}.Finite
  iff_of_mem : ∀ β β' x, V.Compatibility2 b f β x → (V.Compatibility2 b f β' x ↔ V.Auxiliary3 Ω f β β')
  clear : ∀ a : F, ∃ p : Polynomial Ω, gaussNorm2 b p = 1 ∧ (∀ x : Place5 Ω F, x.OrderAtLeast3 0 f → x.OrderAtLeast3 0 (aeval f p * a)) ∧
    ∀ c, p.IsRoot c → ∃ x : Place5 Ω F, x.OrderAtLeast3 0 f ∧ x.val f = c ∧ ¬x.OrderAtLeast3 0 a

structure GluingAndGenusBound (f : F) : Prop where
  full : EnumeratesGaussValuations b V.v f
  glue : ∀ β ∈ S.nodeSupport2, V.Auxiliary3 Ω f β (S.other4 β)
  count : 2 * (genus2 Ω F + S.n) ≤ 2 * ∑ i, genus2 L (S.K i) + S.nodeSupport2.card + 2

structure Germ (β : S.ComponentPlace) (C : Place5 Ω F → Prop) : Prop where
  exists_gauss_norm_eq_weighted_coeff : ∃ x, C x
  value : ∀ a ∈ V.Loc β C, V.IsRegular3 a β ∧ ∀ x, C x → b (x.val a - algebraMap L Ω (V.ev β a)) < 1
  lift : ∀ y, β.2.OrderAtLeast3 0 y → ∃ a ∈ V.Loc β C, V.red β.1 a = y ∧
    (β ∈ S.nodeSupport2 → V.red (S.other4 β).1 a = algebraMap L _ (β.2.val y))
  slope : ∀ a, a ≠ 0 → ∑ᶠ (x) (_ : C x), x.order3 a = V.normalizedReductionOrder Ω β a + if β ∈ S.nodeSupport2 then V.normalizedReductionOrder Ω (S.other4 β) a else 0

def ValuationSeparation2 (β β' : S.ComponentPlace) (C : Place5 Ω F → Prop) (t : F) : Prop := (∀ x, C x → x.order3 t = 0) ∧ V.v β.1 t ≠ V.v β'.1 t

structure AdaptedReductionData (X : Frame Ω F) (B : Finset Ω) (f : F) : Prop where
  full : EnumeratesGaussValuations b V.v f
  ramificationIndex : ∀ y : Place5 Ω F, y.OrderAtLeast3 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B
  vert : ∀ i, ∃ π ∈ B.offDiag, V.z i = normalizedCoordinate2 X.x π.1 π.2
  pole : ∃ p, SeparatedPoleChoice b B p ∧ ∀ π ∈ B.offDiag, poleFunction X.x p π ∈ V.A Ω f
  controlled_approx_of_same_point : ∀ y : Place5 Ω F, (y.OrderAtLeast3 0 X.x → y.val X.x ∈ B) → y.OrderAtLeast3 0 f ∧ b (y.val f) ≤ 1
  inf : ∀ β : S.ComponentPlace, ¬β.2.OrderAtLeast3 0 (S.X β.1).x → V.IsRegular3 f β

variable (Ω) in
def identifiedPlaceCount (f : F) (β : S.ComponentPlace) : ℕ := {β' | V.Auxiliary3 Ω f β β'}.ncard

def up (X : Frame Ω F) (f : F) (β : S.ComponentPlace) : ℤ := ∑ᶠ (x) (_ : V.Compatibility2 b f β x), X.K x

variable (Ω) in
def descentMultiplicity (f : F) (β : S.ComponentPlace) : ℤ := ∑ᶠ (β') (_ : V.Auxiliary3 Ω f β β'), S.branchCanonicalOrder β'

def ShiftChainCondition (X : Frame Ω F) (f : F) (β : S.ComponentPlace) : Prop := (∀ β', V.Auxiliary3 Ω f β β' → β' = β) ∨
  ∃ β', β' ≠ β ∧ (∀ γ, V.Auxiliary3 Ω f β γ ↔ γ = β ∨ γ = β') ∧ (S.branchCanonicalOrder β ≠ 0 ∨ S.branchCanonicalOrder β' ≠ 0) ∧
    ∃ a : Ω, V.ValuationSeparation2 β β' (V.Compatibility2 b f β) (X.x - algebraMap Ω F a)

variable (Ω) in
def DisjointSupport (f : F) (R : Finset S.ComponentPlace) : Prop :=
  (∀ β ∈ R, V.IsRegular3 f β) ∧ ∀ β ∈ R, ∀ β' ∈ R, V.Auxiliary3 Ω f β β' → β = β'

end ReductionData5

def holdsForResidueSettings (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F],
    Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (b : Valuation Ω ℝ≥0),
    IsResidueSetting L b → p L Ω F b

def holdsForValuedModels (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    (_ : Valuation Ω ℝ≥0) (S : NodalConfiguration L), ReductionData5 F S → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (b : Valuation Ω ℝ≥0)
    (S : NodalConfiguration L) (V : ReductionData5 F S), IsResidueSetting L b → IsReductionModel b V → p L Ω F b S V

def holdsForParameterSettings (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F], Ω → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F] (t : Ω),
    FunctionFieldBase L t → p L Ω F t

end ArithmeticCore.ValuedFunctionFields
