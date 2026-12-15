/- Reading edition
Defines a finite enumeration of period encodings using bounded algebra searches,
bidirectional correspondence tests, and selection of representatives by numerical code.
-/

import P.Periods.E.ExplicitPeriodEncodingSearch

section
open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix NumberField MvPolynomial

abbrev CertificatePoint (g k : ℕ) : Type := BoundedCoordinatePair (Fin g) (16 * k * certificateDenominator g k)

def densityDegreeBound (g q d : ℕ) : ℕ := relationDegree2 g (16 * q) * d + 8 * d + d * d + 1

end PeriodLatticeRealization

end

section
open ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open Finset AckermannUniformBounds

section
variable {s n g k m m' : ℕ} {f : Fin (s + 1) → ℤ}

instance : DecidableEq (CertificatePoint g k) := inferInstance

instance : Fintype (CertificatePoint g k) := inferInstance

instance : DecidableEq (ExplicitConstantsForm2 n) := inferInstance

def MatchesUpToScalar (q d : ℕ) (o : Fin m → Reduction2 f) (v : Fin m → CertificatePoint g k → Reduction2 f)
    (v' : Fin m' → CertificatePoint g k → Reduction2 f) (S : Finset (CertificatePoint g k × CertificatePoint g k)) :
      Prop :=
  let importedIteratedJumpAckermannBound := fun (x : S × Fin m' × Fin m') (u : Fin m' × (Fin d → Fin m)) =>
    (∏ t, v (u.2 t) x.1.1.1) *
    ((if u.1 = x.2.1 then v' x.2.2 x.1.1.2 else 0) - if u.1 = x.2.2 then v' x.2.1 x.1.1.2 else 0)
  (∀ l, CompatibleOrder q (integerRepresentatives l) 0 → ∃ l', (l, l') ∈ S) ∧
    ∃ i, minorRank2 (fun z : Option _ => z.elim (fun u => if u.1 = i then ∏ t,
      o (u.2 t) else 0) importedIteratedJumpAckermannBound) ≠ minorRank2 importedIteratedJumpAckermannBound

instance (q d : ℕ) (o : Fin m → Reduction2 f) (v : Fin m → CertificatePoint g k → Reduction2 f)
    (v' : Fin m' → CertificatePoint g k → Reduction2 f) (S : Finset (CertificatePoint g k × CertificatePoint g k)) :
    Decidable (MatchesUpToScalar q d o v v' S) := @instDecidableAnd _ _ inferInstance inferInstance

def AffineCompatible (r : Reduction2 f) (v : Fin m → CertificatePoint g k → Reduction2 f) (l l' : CertificatePoint g k) :
    Prop :=
  ∀ i j, quadratic_packing_normal_form r (v i l) * v j l' = quadratic_packing_normal_form r (v j l) * v i l'

instance (r : Reduction2 f) (v : Fin m → CertificatePoint g k → Reduction2 f) (l l' : CertificatePoint g k) :
    Decidable (AffineCompatible r v l l') := by
  unfold AffineCompatible
  infer_instance

variable (f g k n) in
abbrev ConsistencyIndex : Type := Σ m, ((Fin m → Reduction2 f) × (Fin m → CertificatePoint g k → Reduction2 f)) × ExplicitConstantsForm2 n

instance : DecidableEq (ConsistencyIndex n g k f) := @Sigma.instDecidableEqSigma _ _ _ fun _ => inferInstance

variable (Z : Finset (Reduction2 f)) (κ : Fin n → Reduction2 f) (q d : ℕ)

def IsLinearizable (x y : ConsistencyIndex n g k f) : Prop := ∃ S : Finset (CertificatePoint g k × CertificatePoint g k),
  (∃ p ∈ S, integerRepresentatives p.1 = 0 ∧ integerRepresentatives p.2 = 0) ∧
    (∀ p ∈ S, ∃ p' ∈ S, CompatibleOrder (16 * k * certificateDenominator g k) (integerRepresentatives p'.1) (2 • integerRepresentatives p.1) ∧
      CompatibleOrder (16 * k * certificateDenominator g k) (integerRepresentatives p'.2) (2 • integerRepresentatives p.2)) ∧
    (∀ r ∈ Z, (∀ i, quadratic_packing_normal_form r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, AffineCompatible r x.2.1.2 p.1 p'.1 ∧ AffineCompatible r y.2.1.2 p.2 p'.2) ∧
    MatchesUpToScalar q d x.2.1.1 x.2.1.2 y.2.1.2 S ∧ MatchesUpToScalar q d y.2.1.1 y.2.1.2 x.2.1.2 (S.image Prod.swap)

instance (x y : ConsistencyIndex n g k f) : Decidable (IsLinearizable Z κ q d x y) := @Fintype.decidableExistsFintype _ _
  (fun _ => @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance))
    _

def ExplicitConstantsForm2.encodingCode (x : ExplicitConstantsForm2 n) : ℕ :=
  Encodable.encode (x.1.map List.ofFn, x.2.map (·.map (Prod.map List.ofFn id)))

def minimalRelatedEncodings (L : Finset (ConsistencyIndex n g k f)) : Finset (ExplicitConstantsForm2 n) :=
  {x ∈ L | ∀ y ∈ L, IsLinearizable Z κ q d x y → x.2.2.encodingCode ≤ y.2.2.encodingCode}.image (·.2.2)

variable (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def HasBoundedPeriodWitness (B : ℕ) (ζ : Reduction2 f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (relationDegree2 g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m →
      CertificatePoint g k → Reduction2 f) : Prop :=
  ∃ c : Finset _, (∀ a, CompatibleOrder q (integerRepresentatives a) 0 → a ∈ c) ∧ ∃ y ∈ Fintype.piFinset fun _ =>
    powerBasisCombinations f (FrameGramIdentities.boundedRationals3 B),
    VanishesOnIdeal k ζ y (degree_le_finrank_of_vanishing f B) κ (∑ i, δ i • κ i) c v (fun a => ∑ i, o a i • κ i) fun a μ => ∑ i,
      F a μ i • κ i

instance (B : ℕ) (ζ : Reduction2 f) (o : Fin m → Fin n → ℚ)
    (F : Fin m' → (Fin (relationDegree2 g (16 * k)) → Fin m) → Fin n → ℚ) (v : Fin m →
      CertificatePoint g k → Reduction2 f) :
    Decidable (HasBoundedPeriodWitness κ q δ B ζ o F v) :=
  @Fintype.decidableExistsFintype _ _ (fun _ => @instDecidableAnd _ _ inferInstance inferInstance) _

variable (g k) in
def combinedNodeTag (H B : ℕ) (ζ : Reduction2 f) : Finset (ConsistencyIndex n g k f) :=
  (range (H + 1) ×ˢ range (H + 1)).biUnion fun p =>
  {x ∈ ((Fintype.piFinset fun _ : Fin p.1 =>
    FrameGramIdentities.boundedRationalCoordinates T ((H + 1) ^ (3 * n))) ×ˢ Fintype.piFinset fun _ : Fin p.2 =>
    Fintype.piFinset fun _ : Fin (relationDegree2 g (16 * k)) → Fin p.1 =>
      FrameGramIdentities.boundedRationalCoordinates T ((H + 1) ^ (3 * n))) ×ˢ
      Fintype.piFinset fun _ : Fin p.1 => Fintype.piFinset fun _ : CertificatePoint g k =>
        powerBasisCombinations f (FrameGramIdentities.boundedRationals3 B) |
    HasBoundedPeriodWitness κ q δ B ζ x.1.1 x.1.2 x.2}.image fun x => ⟨p.1, (fun a => ∑ i, x.1.1 a i • κ i, x.2),
      encodeOriginAndForms x.1.1 x.1.2⟩

end

variable {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (δ : Fin n → ℚ)

def candidateEncodingSets (g k q d H B : ℕ) : Finset (Finset (ExplicitConstantsForm2 n)) := (range B).biUnion fun s =>
  (Fintype.piFinset fun _ : Fin (s + 1) => Icc (-B : ℤ) B).biUnion fun f =>
    {x ∈ (Fintype.piFinset fun _ : Fin n => powerBasisCombinations f (FrameGramIdentities.boundedRationals3 B)) ×ˢ powerBasisCombinations f
      (FrameGramIdentities.boundedRationals3 B) | IsSplitAlong T H B x.1 ∧
      x.2 ^ (2 * certificateDenominator g k ^ 2) = 1 ∧ ∀ j ∈ Ioo 0 (2 * certificateDenominator g k ^ 2),
        x.2 ^ j ≠ 1}.image fun x =>
        minimalRelatedEncodings (degree_le_finrank_of_vanishing f B) x.1 q d (combinedNodeTag g k x.1 q T δ H B x.2)

def initialSubset (S : Finset (Finset (ExplicitConstantsForm2 n))) : Finset (ExplicitConstantsForm2 n) :=
  {o ∈ S | ∀ o' ∈ S, ∑ x ∈ o, 2 ^ x.encodingCode ≤ ∑ x ∈ o', 2 ^ x.encodingCode}.biUnion id

def periodEnumerationHeightBound (b n S k : ℕ) : ℕ :=
  let B := AckermannUniformBounds.presentationInputBound b n S (presentationTorsionLevel b k)
  let D := expTower8 b n k B + n * B * (2 * presentationTorsionLevel b k ^ 2) + B
  let H := 3 ^ (D * D)
  (H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)

def enumerateEncodingsWithBound (E b : ℕ) : Finset (ExplicitConstantsForm2 n) :=
  let S := heightSupportEncodingBound (b + n) (arithmeticModulusBound T δ b) E
  let q := (dimensionAdjustedFactorialBound (b + n) S).factorial
  let d := 4 ^ adjustedEquivariantComparisonBound (b + n) S (q * q)
  (range (b + 1)).biUnion fun g =>
    let k := q * q * (densityDegreeBound g q d).factorial
    let H := periodEnumerationHeightBound (b + n) (arithmeticModulusBound T δ b) S k + 2 * certificateDenominator g k ^ 2
    initialSubset (candidateEncodingSets T δ g k q d H (certificateCodeSize T H))

def enumeratePeriodEncodings (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : Finset (ExplicitConstantsForm2 n) :=
  enumerateEncodingsWithBound T δ (uniformLevelHeightBound e C (b + n)) b

end PeriodLatticeRealization.PeriodEncodingEnumeration

end
