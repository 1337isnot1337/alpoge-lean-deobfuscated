/- Reading edition
Defines basic and invariant primes, bihomogeneous correspondences and bounded curve chains
for plane self maps, then states the intermediate implications leading to frame gluing or
a power span decomposition.
-/

import P.AdditionalResults.H.HomogeneousLiftsAndDescentDefinitions
import P.AdditionalResults.H.HomogeneousMapsAndJacobianIteration
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.TraceForms
open MvPolynomial IntermediateField ArithmeticBackground Matrix
open BoundContext (embed2 translateWitt)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 ConjugateDefinedOver Lift SpecializationProperty PeriodicPointsDense LiftDescentStatement TranscendentalOrbitStatement PrimeDivisorDescent IterateDescentStatement)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]

def IsPeriodic3 (f : HomogeneousSelfMap κ 2) (q : ArithmeticCompatibleForms κ 2) : Prop := Prime q ∧ CoordDual q ∧ ∃ l, 0 < l ∧ q ∣ (f.pow l).pull q
def hasBasicBound (f : HomogeneousSelfMap κ 2) (A : ArithmeticCompatibleForms κ 2) : Prop := CoordDual A ∧ ∀ E, Prime E → E ∣ A → ∃ q m, IsPeriodic3 f q ∧ E ∣ (f.pow m).pull q
def ManyInvariantPrimes (f : HomogeneousSelfMap κ 2) : Prop := ∀ G : ArithmeticCompatibleForms κ 2, G ≠ 0 → ∃ E, Prime E ∧ hasBasicBound f E ∧ ¬ E ∣ G
def HasInvariantPencil (f : HomogeneousSelfMap κ 2) : Prop := ∃ (l m : ℕ) (A : Fin 2 → ArithmeticCompatibleForms κ 2) (ψ : HomogeneousSelfMap κ 1), 0 < l ∧ 2 ≤ ψ.d ∧
  (∀ i, (A i).IsHomogeneous m) ∧ LinearIndependent κ A ∧ ∀ i, (f.pow l).pull (A i) = bind₁ A (ψ.F i)
structure TranscendentalLift (f : HomogeneousSelfMap κ 2) (x : Fin 3 → Ω) (φ : Ω →ₐ[κ] Ω) (u : Ω) : Prop where
  lift : Lift f.F x φ
  alg : IsAlgebraic (adjoin κ (embed2 x)) u
  transcendental_ratio : Transcendental κ u
  keep : IsAlgebraic κ⟮u⟯ (φ u)
def up (Ω : Type) [Field Ω] [Algebra κ Ω] (f : HomogeneousSelfMap κ 2) : ArithmeticCompatibleForms Ω 2 →ₐ[Ω] ArithmeticCompatibleForms Ω 2 := bind₁ fun i => map (algebraMap κ Ω) (f.F i)
def IsMember2 (f : HomogeneousSelfMap κ 2) (b : ℕ) (q : ArithmeticCompatibleForms Ω 2) : Prop :=
  Prime q ∧ CoordDual q ∧ ∀ i, ∃ r, CoordDual r ∧ r.totalDegree ≤ b ∧ q ∣ up Ω (f.pow i) r
def conjugationEndomorphism (q : ArithmeticCompatibleForms Ω 2) : Set Ω := {c | ∃ α β, c = q.coeff α / q.coeff β}
def Base (x : Fin 3 → Ω) (u : Ω) (y : Fin 3 → κ) : Prop := ∀ P : MvPolynomial (Option (Fin 3)) κ,
  aeval (fun o => o.elim u x) P = 0 → aeval (fun o => o.elim u fun i => algebraMap κ Ω (y i)) P = 0
structure pairConsistencyIndicator (m : ℕ) (ι : Fin 3 → ArithmeticCompatibleForms κ 1) (q : ArithmeticCompatibleForms κ 2) : Prop where
  hom : (∀ i, (ι i).IsHomogeneous m) ∧ q.IsHomogeneous m
  nz : ∀ t, (∀ i, eval t (ι i) = 0) → t = 0
  prime : Prime q
  on : bind₁ ι q = 0
def point2 (ι : Fin 3 → ArithmeticCompatibleForms κ 1) (t : Fin 2 → Ω) : Fin 3 → Ω := fun i => aeval t (ι i)
abbrev PointParamIndex : Type := Fin 3 ⊕ Fin 2
def isBihomogeneous (P : MvPolynomial PointParamIndex κ) (e : ℕ × ℕ) : Prop :=
  P.IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1)) e
def SystemVanishes (R : Finset (MvPolynomial PointParamIndex κ)) (y : Fin 3 → Ω) (s : Fin 2 → Ω) : Prop := ∀ P ∈ R, aeval (Sum.elim y s) P = 0
structure SemiconjugacySystem (f : HomogeneousSelfMap κ 2) (l : ℕ) (ψ : HomogeneousSelfMap κ 1) (R : Finset (MvPolynomial PointParamIndex κ)) : Prop where
  pos : 0 < l ∧ 2 ≤ ψ.d
  existsDegree : ∀ P ∈ R, ∃ e, isBihomogeneous P e
  fwd : ∀ (y : Fin 3 → κ) s, SystemVanishes R y s → SystemVanishes R ((f.pow l).map_mem2 y) (ψ.map_mem2 s)
  base : ∀ y : Fin 3 → κ, (∀ s, SystemVanishes R ((f.pow l).map_mem2 y) s) → ∀ s, SystemVanishes R y s
def ExtendedDegreeCondition (f : HomogeneousSelfMap κ 2) (Y : Set (PointParamIndex → κ)) : Prop := ∀ l ψ R (A : Fin 2 → MvPolynomial PointParamIndex κ) e, SemiconjugacySystem f l ψ R →
  (∀ i, isBihomogeneous (A i) e) → (∀ z ∈ Y, SystemVanishes R (z ∘ .inl) fun i => eval z (A i)) →
  (∀ z ∈ Y, ∀ s, SystemVanishes R (z ∘ .inl) s) ∨ ∃ c : Fin 2 → κ, c ≠ 0 ∧ ∀ z ∈ Y, ∑ i, c i * eval z (A i) = 0
def AvoidsForms (Y : Set (PointParamIndex → κ)) : Prop := ∀ G : ArithmeticCompatibleForms κ 2, CoordDual G → ∃ z ∈ Y, eval (z ∘ .inl) G ≠ 0
def RatiosInSubfield (f : HomogeneousSelfMap κ 2) (kt : Subfield κ) (Y : Set (PointParamIndex → κ)) : Prop := ∀ A B, hasBasicBound f A → hasBasicBound f B →
  A.totalDegree = B.totalDegree → ∀ z ∈ Y, ∀ z' ∈ Y,
    eval (z ∘ .inl) A * eval (z' ∘ .inl) B / (eval (z ∘ .inl) B * eval (z' ∘ .inl) A) ∈ kt

structure OrbitFamilyData (f : HomogeneousSelfMap κ 2) {P : Type} (p : ℤ → P → Fin 3 → Ω) (φ : ℤ → P → P) (e : ℤ → ℕ) (N : ℤ → Set P → Prop)
    (Z₂ : ℤ → ArithmeticCompatibleForms κ 2 → Set P) : Prop where
  ne : ∀ j a, p j a ≠ 0
  app : ∀ j a, ∃ c : Ω, p (j + 1) (φ j a) = c • f.map_mem2 (p j a)
  deg : (∀ j, 0 < e j ∧ e j ≤ f.d ^ 2) ∧ ∀ i : ℕ, f.d ^ i ≤ f.d * ∏ l ∈ Finset.range i, e l
  mono : ∀ j s s', s ⊆ s' → N j s' → N j s
  union : ∀ j s s', N j s → N j s' → N j (s ∪ s')
  pre : ∀ j s, N (j + 1) s ↔ N j (φ j ⁻¹' s)
  commutant_bound_of_pow_sub : ∀ j s, N j s → N (j + 1) (φ j '' s)
  card : ∀ j, N (j + 1) {a | (φ j ⁻¹' {a}).ncard ≠ e j}
  inj : ∀ j a a', φ j a = φ j a' → (∃ c : Ω, p j a' = c • p j a) → aeval (p j a) f.base_scale_input ≠ 0 → a = a'
  sub : ∀ j A, ∀ a ∈ Z₂ j A, aeval (p j a) A = 0
  mul : ∀ j A B a, CoordDual A → CoordDual B →
    (a ∈ Z₂ j (A * B) ↔ a ∈ Z₂ j A ∨ a ∈ Z₂ j B ∨ aeval (p j a) A = 0 ∧ aeval (p j a) B = 0)
  pull : ∀ j, ∃ s, N j s ∧ ∀ A, CoordDual A → ∀ a ∉ s, (a ∈ Z₂ j (f.pull A) ↔ φ j a ∈ Z₂ (j + 1) A)
  wittAdditionPullback : ∀ j (A B : ArithmeticCompatibleForms κ 2), CoordDual A → CoordDual B → IsRelPrime A B → N j {a | aeval (p j a) A = 0 ∧ aeval (p j a) B = 0}
  sq : ∀ j H, CoordDual H → (∀ u, Squarefree ((f.pow u).pull H)) → N j (Z₂ j H)
abbrev Frame2 (κ : Type) [Field κ] : Type := FractionRing (ArithmeticCompatibleForms κ 2)
def survives (A B : ArithmeticCompatibleForms κ 2) : Frame2 κ := algebraMap _ _ A / algebraMap _ _ B
def ratioField (κ : Type) [Field κ] : IntermediateField κ (Frame2 κ) := adjoin κ (Set.range fun i : Fin 3 × Fin 3 => survives (X i.1) (X i.2))
structure BoundedFieldOfDefinition2 (f : HomogeneousSelfMap κ 2) (T : Set (ArithmeticCompatibleForms κ 2)) (O : IntermediateField κ (Frame2 κ)) : Prop where
  lt : O < ratioField κ
  exists_eq_of_isIntegralElem : ∀ a ∈ ratioField κ, IsAlgebraic O a → a ∈ O
  pull : ∀ A B, survives A B ∈ O → survives (f.pull A) (f.pull B) ∈ O
  homogeneous_relation : ∀ (r m : ℕ) (A : Fin (r + 1) → ArithmeticCompatibleForms κ 2), (∀ i, A i ∈ T ∧ A i ≠ 0 ∧ (A i).IsHomogeneous m) → ∑ i, A i = 0 →
    LinearIndependent κ (fun i : Fin r => A i.succ) → ∀ i, survives (A i) (A 0) ∈ O

structure BoundedCurveChain (f : HomogeneousSelfMap κ 2) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → ArithmeticCompatibleForms Ω 1) (q : ℕ → ArithmeticCompatibleForms Ω 2) (φ : ℕ → HomogeneousSelfMap Ω 1) : Prop where
  pr : ∀ j, m j ≤ b ∧ pairConsistencyIndicator (m j) (ι j) (q j)
  step : ∀ j, ∃ c : Ω, ∀ i, (φ j).pull (ι (j + 1) i) = C c * bind₁ (ι j) (map (algebraMap κ Ω) (f.F i))
def One (f : HomogeneousSelfMap κ 2) (ι : Fin 3 → ArithmeticCompatibleForms Ω 1) : Prop := ∀ (l : ℕ) (Z : Finset (ArithmeticCompatibleForms κ 2)), 0 < l → Z.Nonempty →
  (∀ G ∈ Z, CoordDual G) → (∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).map_mem2 y) G = 0) →
  ∀ t t' : Fin 2 → Ω, t ≠ 0 → (∀ G ∈ Z, aeval (point2 ι t) G = 0 ∧ aeval (point2 ι t') G = 0) → ∃ c : Ω, t' = c • t
structure boundedStepSet (f : HomogeneousSelfMap κ 2) (kt : Subfield κ) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → ArithmeticCompatibleForms κ 1) (q : ℕ → ArithmeticCompatibleForms κ 2)
    (φ : ℕ → HomogeneousSelfMap κ 1) (Y : ℕ → Set (PointParamIndex → κ)) : Prop where
  familySpec : BoundedCurveChain f b m ι q φ
  exists_smul_bounded_of_eventually_height_le : ∀ j i, Support2 kt ((φ j).F i)
  ne : ∀ i j, q i ∣ q j → i = j
  one : ∀ j, One f (ι j)
  fiberCover : ∀ j, (∀ z ∈ Y j, z ∘ .inl = point2 (ι j) (z ∘ .inr)) ∧ ∀ G : ArithmeticCompatibleForms κ 1, CoordDual G → ∃ z ∈ Y j, eval (z ∘ .inr) G ≠ 0
  fx : ∀ j, ExtendedDegreeCondition f (Y j)
structure BoundedRepresentation (f : HomogeneousSelfMap κ 2) (kt : Subfield κ) (baseField3 : Subfield Ω) (b : ℕ) (m : ℕ → ℕ) (ι : ℕ → Fin 3 → ArithmeticCompatibleForms Ω 1)
    (q : ℕ → ArithmeticCompatibleForms Ω 2) (φ : ℕ → HomogeneousSelfMap Ω 1) : Prop where
  familySpec : BoundedCurveChain f b m ι q φ
  exists_eq_of_isIntegralElem : IsRelAlgClosed2 baseField3
  exists_smul_bounded_of_eventually_height_le : ∀ j i, Support2 baseField3 ((φ j).F i)
  periodPoints2 : SpecializationProperty kt (Subtype.val : baseField3 → Ω)
  gen : ∀ G : ArithmeticCompatibleForms κ 2, q 0 ∣ map (algebraMap κ Ω) G → G = 0
  one : One f (ι 0)
  fx : ∀ l ψ R (M : Matrix (Fin 2) (Fin 2) Ω), SemiconjugacySystem f l ψ R → M.det ≠ 0 → (∀ t, SystemVanishes R (point2 (ι 0) t) (M *ᵥ t)) → ∀ P ∈ R, P = 0
def comp (φ : ℕ → HomogeneousSelfMap Ω 1) : ℕ → HomogeneousSelfMap Ω 1
  | 0 => HomogeneousSelfMap.one2 Ω 1
  | n + 1 => (comp φ n).comp2 (φ n)
def HasThreeBranchPoints (Φ : HomogeneousSelfMap Ω 1) : Prop := ∃ M : Matrix (Fin 2) (Fin 2) Ω, M.det ≠ 0 ∧
  ∀ t ∈ ({![1, 0], ![0, 1], ![1, 1]} : Set (Fin 2 → Ω)), eval (M *ᵥ t) Φ.base_scale_input = 0

def FirstAuxIndex (P : ∀ (κ : Type) [Field κ], HomogeneousSelfMap κ 2 → Prop) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] (f : HomogeneousSelfMap κ 2), 2 ≤ f.d → P κ f
def SecondAuxIndex (P : ∀ (κ Ω : Type) [Field κ] [Field Ω] [Algebra κ Ω], HomogeneousSelfMap κ 2 → Prop) : Prop :=
  ∀ (κ Ω : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω] (f : HomogeneousSelfMap κ 2), 2 ≤ f.d → P κ Ω f

def PullbackPrimeFacts : Prop := (∀ (κ : Type) [Field κ] [IsAlgClosed κ] (N : ℕ) (f : HomogeneousSelfMap κ N), (∀ p, Prime p → ∃ q, Prime q ∧
    (CoordDual p → CoordDual q) ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a) ∧ ∀ a b, IsRelPrime a b → IsRelPrime (f.pull a) (f.pull b)) ∧
  SecondAuxIndex fun κ Ω _ _ _ f => ∀ x : Fin 3 → Ω, AlgebraicIndependent κ x → (∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a) →
    ∃ φ : Ω →ₐ[κ] Ω, Function.Bijective φ ∧ ∀ l, Lift (f.pow l).F x (φ ^ l)
def CurveParamFacts : Prop := ∀ (κ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] m (ι : Fin 3 → ArithmeticCompatibleForms κ 1) q, pairConsistencyIndicator m ι q →
  (∀ G, CoordDual G → (bind₁ ι G = 0 ↔ q ∣ G)) ∧
  (∀ (Ω : Type) [Field Ω] [Algebra κ Ω] (t : Fin 2 → Ω), Transcendental κ (t 0 / t 1) → t 0 / t 1 ∈ adjoin κ (embed2 (point2 ι t))) ∧
  (∀ ι', pairConsistencyIndicator m ι' q → ∃ M : Matrix (Fin 2) (Fin 2) κ, M.det ≠ 0 ∧ ∀ t : Fin 2 → κ, point2 ι' t = point2 ι (M *ᵥ t)) ∧
  (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra κ Ω], pairConsistencyIndicator m (fun i => map (algebraMap κ Ω) (ι i)) (map (algebraMap κ Ω) q)) ∧
  ∀ (f : HomogeneousSelfMap κ 2) (φ : HomogeneousSelfMap κ 1) (ι' : Fin 3 → ArithmeticCompatibleForms κ 1) m' (c : κ), (∀ i, (ι' i).IsHomogeneous m') → c ≠ 0 →
    (∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i)) → ∀ (t t' : Fin 2 → κ) (a a' : κ), φ.map_mem2 t' = a • φ.map_mem2 t →
      point2 ι t' = a' • point2 ι t → eval (point2 ι t) f.base_scale_input ≠ 0 → ∃ a'' : κ, t' = a'' • t
def NoInvariantCubic : Prop := FirstAuxIndex fun _ _ f => ∀ q c, Prime q → q.IsHomogeneous 3 → f.pull q ≠ C c * q ^ f.d
def ManyBasicOrPowerSpan : Prop := FirstAuxIndex fun _ _ f => hasBasicBound f f.base_scale_input → ManyInvariantPrimes f ∨ HasInvariantPencil f
def AlgebraicLiftImpliesPencil : Prop := SecondAuxIndex fun κ Ω _ _ _ f => ∀ l (x : Fin 3 → Ω) φ u, 0 < l → TranscendentalLift (f.pow l) x φ u → u ∈ adjoin κ (embed2 x) → HasInvariantPencil f
def CommonMultipleExists2 : Prop := SecondAuxIndex fun κ Ω _ _ _ f => ∀ b (x : Fin 3 → Ω), AlgebraicIndependent κ x →
  ∃ G : ArithmeticCompatibleForms Ω 2, G ≠ 0 ∧ ∀ q, IsMember2 f b q → eval x q = 0 → q ∣ G
def GenericLiftProperty : Prop := SecondAuxIndex fun κ Ω _ _ _ f => ∀ b (x : Fin 3 → Ω), AlgebraicIndependent κ x →
  (∀ q, IsMember2 f b q → eval x q = 0 → (∀ c ∈ conjugationEndomorphism q, IsAlgebraic (adjoin κ (embed2 x)) c) ∧ translateWitt κ (conjugationEndomorphism q) = 1) ∧
  ∀ φ : Ω →ₐ[κ] Ω, (∀ i, φ (x i) = f.map_mem2 x i) → Function.Bijective φ → ∃ l, 0 < l ∧ ∀ q, IsMember2 f b q → eval x q = 0 →
    q ∣ up Ω (f.pow l) (map ((φ ^ l : Ω →ₐ[κ] Ω) : Ω →+* Ω) q) ∧ ∀ c ∈ conjugationEndomorphism q, (φ ^ l) c ∈ adjoin κ (conjugationEndomorphism q)
def ConjugateLiftExists2 : Prop := SecondAuxIndex fun κ Ω _ _ _ f => ∀ (x : Fin 3 → Ω) φ (q : ArithmeticCompatibleForms Ω 2), Lift f.F x φ → Prime q → CoordDual q → eval x q = 0 →
  translateWitt κ (conjugationEndomorphism q) = 1 → q ∣ up Ω f (map (φ : Ω →+* Ω) q) → ∀ x', f.map_mem2 x' = f.map_mem2 x →
    ∃ σ : Ω ≃ₐ[κ] Ω, σ ∘ x = x' ∧ ∀ c ∈ conjugationEndomorphism q, σ (φ c) = φ c
def BaseDescends : Prop := SecondAuxIndex fun κ Ω _ _ _ f => ∀ (x : Fin 3 → Ω) φ u, TranscendentalLift f x φ u → ∀ y : Fin 3 → κ, Base x u (f.map_mem2 y) → Base x u y
def ManyBasicFromLift : Prop := SecondAuxIndex fun _ Ω _ _ _ f => ∀ l (x : Fin 3 → Ω) φ u, 0 < l → TranscendentalLift (f.pow l) x φ u → ManyInvariantPrimes f
def BoundedOrbitPrimeBasic : Prop := FirstAuxIndex fun κ _ f => ∀ b (E : ArithmeticCompatibleForms κ 2), IsMember2 f b E → hasBasicBound f E ∨ ManyInvariantPrimes f
def PowerSpanFromNonBasic : Prop := FirstAuxIndex fun κ _ f => ∀ (T : Set (ArithmeticCompatibleForms κ 2)) O E, BoundedFieldOfDefinition2 f T O → Prime E → CoordDual E → ¬ hasBasicBound f E →
  (∀ A n u, A ∣ (∏ i ∈ Finset.range u, (f.pow i).pull E) ^ n → A ∈ T) → HasInvariantPencil f
def BoundedOrbitFromSmallness : Prop := SecondAuxIndex fun _ Ω _ _ _ f => ∀ (P : Type) (p : ℤ → P → Fin 3 → Ω) φ e N Z₂ E j, OrbitFamilyData f p φ e N Z₂ → Prime E →
  E ∣ f.base_scale_input → ¬ hasBasicBound f E → ¬ N j {a | aeval (p j a) E = 0} → ∃ b, IsMember2 f b E
def FrameGluingOrPowerSpan : Prop := FirstAuxIndex fun _ _ f => ∀ kt Y, IsRelAlgClosed2 kt → ManyInvariantPrimes f → AvoidsForms Y → RatiosInSubfield f kt Y → ConjugateDefinedOver kt f.d f.F ∨ HasInvariantPencil f
def FrameGluingFromChainData : Prop := SecondAuxIndex fun _ Ω _ _ _ f => ∀ (P : Type) (p : ℤ → P → Fin 3 → Ω) φ e N Z₂ O kt Y, OrbitFamilyData f p φ e N Z₂ →
  BoundedFieldOfDefinition2 f {A | ∀ j, N j {a | aeval (p j a) A = 0}} O → IsRelAlgClosed2 kt → AvoidsForms Y → RatiosInSubfield f kt Y → ExtendedDegreeCondition f Y → ConjugateDefinedOver kt f.d f.F
def BoundedRepresentationExists : Prop := FirstAuxIndex fun κ _ f => ∀ kt b m ι q φ Y, IsRelAlgClosed2 kt → boundedStepSet f kt b m ι q φ Y → ∃ (Ω : Type) (_ : Field Ω)
  (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (baseField3 : Subfield Ω), ∃ m ι q φ, BoundedRepresentation f kt baseField3 b m ι q φ
def EventuallyThreeBranch : Prop := SecondAuxIndex fun _ Ω _ _ _ f => ∀ kt (baseField3 : Subfield Ω) b m ι q φ, BoundedRepresentation f kt baseField3 b m ι q φ → ∃ n, HasThreeBranchPoints (comp φ n)
def FrameGluingFromApproximation : Prop := SecondAuxIndex fun _ Ω _ _ _ f => ∀ kt (baseField3 : Subfield Ω) b m ι q φ n, IsRelAlgClosed2 kt → BoundedRepresentation f kt baseField3 b m ι q φ →
  HasThreeBranchPoints (comp φ n) → ConjugateDefinedOver kt f.d f.F

def ManyBasicFromNoCubic : Prop := PullbackPrimeFacts → NoInvariantCubic → ManyBasicOrPowerSpan
def PullbackFactsImplyPencil : Prop := PullbackPrimeFacts → AlgebraicLiftImpliesPencil
def ZeroDivisorFromPrimeFacts : Prop := PullbackPrimeFacts → CommonMultipleExists2
def CommonMultipleImpliesLift : Prop := PullbackPrimeFacts → CommonMultipleExists2 → GenericLiftProperty
def LiftConjugacyImpliesDescent : Prop := PullbackPrimeFacts → ConjugateLiftExists2 → BaseDescends
def ManyBasicFromBase : Prop := PullbackPrimeFacts → PeriodicPointsDense → BaseDescends → ManyBasicFromLift
def BasicFromCoefficientField : Prop := PullbackPrimeFacts → GenericLiftProperty → ManyBasicFromLift → BoundedOrbitPrimeBasic
def PowerSpanFromAlgebraicity : Prop := PullbackPrimeFacts → AlgebraicLiftImpliesPencil → PowerSpanFromNonBasic
def BoundedOrbitFromPrimeFacts : Prop := PullbackPrimeFacts → BoundedOrbitFromSmallness
def FrameGluingFromJacobianBasis : Prop := PullbackPrimeFacts → TranscendentalOrbitStatement → AlgebraicLiftImpliesPencil → FrameGluingOrPowerSpan
def FrameGluingFromCases : Prop := ManyBasicOrPowerSpan → BoundedOrbitPrimeBasic → PowerSpanFromNonBasic → BoundedOrbitFromSmallness → FrameGluingOrPowerSpan → FrameGluingFromChainData
def FactsImplyBoundedRepresentation : Prop := CurveParamFacts → BoundedRepresentationExists
def ApproximationFromEmbeddings : Prop := PullbackPrimeFacts → CurveParamFacts → GenericLiftProperty → ConjugateLiftExists2 → EventuallyThreeBranch
def FrameGluingFromCoordinates : Prop := PullbackPrimeFacts → CurveParamFacts → GenericLiftProperty → BaseDescends → LiftDescentStatement → IterateDescentStatement → FrameGluingFromApproximation

end
end SupplementaryConditions.TraceForms
