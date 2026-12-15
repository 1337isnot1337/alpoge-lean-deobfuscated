import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Computability.Partrec

/-!
# Families of embedded number fields

Reading edition of project 11, `P.M51584`, `P.M78240`, `P.M41859`, `P.M23269` and `P.M47634`.
These five modules contain only definitions. They fix what is counted, the five families in
the published statement and the implications that later files prove.

A field is a finite-dimensional subfield of one algebraic closure of `ℚ`, so conjugate fields
count separately. `AtMost S x` requires finiteness as well as a bound on cardinality. The
qualitative estimates allow any positive ε. The explicit ones use ε = 1 / (g + 1).
-/

noncomputable section

namespace ClassGroupsAndFieldsReading

open NumberField Module IsDedekindDomain

-- Project 11 · P.M51584 · lines 12–14
abbrev EmbeddedField : Type := {K : IntermediateField ℚ (AlgebraicClosure ℚ) // FiniteDimensional ℚ K}

instance (K : EmbeddedField) : NumberField K.1 := @NumberField.mk _ _ inferInstance K.2

-- Project 11 · P.M51584 · line 16
def AtMost (S : Set EmbeddedField) (x : ℝ) : Prop := S.Finite ∧ (S.ncard : ℝ) ≤ x

/-! ## The qualitative forms with an arbitrary `ε` -/

-- Project 11 · P.M51584 · lines 18–19
def UnramifiedOutsideConjecture : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ m : ℕ, 0 < m →
  AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} (C * (m : ℝ) ^ ε)

-- Project 11 · P.M51584 · lines 21–22
def DiscriminantMultiplicityConjecture : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ D : ℕ, 0 < D →
  AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} (C * (D : ℝ) ^ ε)

-- Project 11 · P.M51584 · lines 24–25
def NearlyLinearConjecture : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} (C * X ^ (1 + ε))

-- Project 11 · P.M51584 · lines 27–30
open Classical in
def index (K : EmbeddedField) (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K.1 →ₐ[ℚ] AlgebraicClosure ℚ)
    (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

-- Project 11 · P.M51584 · lines 32–34
def MalleUpperConjecture : Prop := ∀ d a : ℕ, 0 < a → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C * X ^ (1 / (a : ℝ) + ε))

-- Project 11 · P.M51584 · lines 36–38
def ClassGroupTorsionConjecture : Prop := ∀ d l : ℕ, 0 < l → ∀ ε > (0 : ℝ), ∃ C : ℝ,
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ C * |(discr K : ℝ)| ^ ε

-- Project 11 · P.M78240 · lines 8–10
def CutoffCountConjecture : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ m M : ℕ, 0 < m → m ≤ M →
  AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ M ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C * (M : ℝ) ^ ε)

/-! ## Facts about discriminants

`P.M41859` states these facts as propositions. Other modules prove them, and the reductions
take them as hypotheses.
-/

-- Project 11 · P.M41859 · lines 10–14
open Classical in
def embeddingIndex (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (σ : L ≃ₐ[ℚ] L) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K →ₐ[ℚ] L)
      (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

-- Project 11 · P.M41859 · lines 16–18
def IsInertial {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : 𝓞 L, w.valuation L (σ x - x) < 1

-- Project 11 · P.M41859 · lines 20–22
def HasPowerValuationsAwayFrom {K : Type} [Field K] [NumberField K] (m l : ℕ) (z : K) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), (m : 𝓞 K) ∉ w.asIdeal → ∃ y : K, w.valuation K z =
      w.valuation K y ^ l

-- Project 11 · P.M41859 · lines 24–25
def DiscrDvdPow : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 0 < m →
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → discr K ∣ (m : ℤ) ^ finrank ℚ K ^ 2

-- Project 11 · P.M41859 · lines 27–30
def RamifiedHasInertia : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ), Nonempty (K →ₐ[ℚ] L) → p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    (p : ℤ) ∣ discr K → ∃ σ, IsInertial w σ ∧ embeddingIndex K σ ≠ 0

-- Project 11 · P.M41859 · lines 32–35
def InertiaIndexPowerDvd : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (σ : L ≃ₐ[ℚ] L), p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    IsInertial w σ → (p : ℤ) ^ embeddingIndex K σ ∣ discr K

-- Project 11 · P.M41859 · lines 37–38
def RamifiedIndexPowerDvd : Prop := ∀ (K : EmbeddedField) (p : ℕ), p.Prime → (p : ℤ) ∣ discr K.1 →
  ∃ σ, index K σ ≠ 0 ∧ (p : ℤ) ^ index K σ ∣ discr K.1

-- Project 11 · P.M41859 · lines 40–44
def RootExtensionDiscrSupport : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M]
  (m l p : ℕ) (z : K) (θ : M), z ≠ 0 → θ ^ l = algebraMap K M z →
    IntermediateField.adjoin K {θ} = ⊤ → HasPowerValuationsAwayFrom m l z → p.Prime → (p : ℤ) ∣ discr M →
        p ∣ l * m ∨ (p : ℤ) ∣ discr K

-- Project 11 · P.M41859 · lines 46–49
def RadicalClassesPerExtension : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [Algebra K M]
    [FiniteDimensional K M]
  [Fintype ι] (l : ℕ) (θ : ι → M), 0 < l → (∀ i, θ i ≠ 0 ∧ θ i ^ l ∈ (algebraMap K M).range) →
    (∀ i j, θ i / θ j ∈ (algebraMap K M).range → i = j) → Fintype.card ι ≤ l ^ finrank K M

-- Project 11 · P.M41859 · line 51
def IndexPowerDvdOfInertia : Prop := RamifiedHasInertia → InertiaIndexPowerDvd → RamifiedIndexPowerDvd

/-! ## Counts with explicit constants and auxiliary bounds -/

-- Project 11 · P.M23269 · lines 11–13
def CutoffCount (C : ℕ → ℕ → ℕ) : Prop := ∀ d g m M : ℕ, 0 < m → m ≤ M →
  AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ M ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C d g * (M : ℝ) ^ (1 / (g + 1 : ℝ)))

-- Project 11 · P.M23269 · lines 15–17
def UnramifiedOutsideCount (C : ℕ → ℕ → ℕ) : Prop := ∀ d g m : ℕ, 0 < m →
  AtMost {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C d g * (m : ℝ) ^ (1 / (g + 1 : ℝ)))

-- Project 11 · P.M23269 · lines 19–20
def DiscriminantMultiplicityCount (C : ℕ → ℕ → ℕ) : Prop := ∀ d g D : ℕ, 0 < D →
  AtMost {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} (C d g * (D : ℝ) ^ (1 / (g + 1 : ℝ)))

-- Project 11 · P.M23269 · lines 22–23
def NearlyLinearCount (C : ℕ → ℕ → ℕ) : Prop := ∀ (d g : ℕ) (X : ℝ), 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} (C d g * X ^ (1 + 1 / (g + 1 : ℝ)))

-- Project 11 · P.M23269 · lines 25–27
def MalleUpperCount (C : ℕ → ℕ → ℕ) : Prop := ∀ d a g : ℕ, 0 < a → ∀ X : ℝ, 1 ≤ X →
  AtMost {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C d g * X ^ (1 / (a : ℝ) + 1 / (g + 1 : ℝ)))

-- Project 11 · P.M23269 · lines 29–32
def PowerClassCount (C : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ d l g : ℕ, 0 < l → ∀ (K ι : Type) [Field K] [NumberField K]
  [Fintype ι] (m : ℕ) (z : ι → K), finrank ℚ K = d → 0 < m → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) →
    (∀ i, z i ≠ 0 ∧ HasPowerValuationsAwayFrom m l (z i)) → (∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j) →
    (Fintype.card ι : ℝ) ≤ C d l g * (m : ℝ) ^ (1 / (g + 1 : ℝ))

-- Project 11 · P.M23269 · lines 34–36
def ClassGroupTorsionCount (C : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ d l g : ℕ, 0 < l →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ C d l g * |(discr K : ℝ)| ^ (1 / (g + 1 : ℝ))

-- Project 11 · P.M23269 · line 38
def cutoffConstant (C : ℕ → ℕ → ℕ) (d g : ℕ) : ℕ := C d ((d ^ 2 + 1) * (g + 1) - 1)

-- Project 11 · P.M23269 · line 40
def powerClassConstant (C : ℕ → ℕ → ℕ) (d l g : ℕ) : ℕ := l ^ l * l * ∑ j ∈ Finset.range (l + 1), C (d * j) g

-- Project 11 · P.M23269 · lines 42–43
def CutoffConstantComputable : Prop :=
  ∀ C : ℕ → ℕ → ℕ, Computable₂ C → Computable₂ (cutoffConstant C)

-- Project 11 · P.M23269 · lines 45–46
def PowerClassConstantComputable : Prop := ∀ C : ℕ → ℕ → ℕ, Computable₂ C →
  Computable fun p : ℕ × ℕ × ℕ => powerClassConstant C p.1 p.2.1 p.2.2

/-! ## The reductions between the counts

Each proposition in `P.M47634` is one arrow. Later files prove them.
-/

-- Project 11 · P.M47634 · lines 9–11
def UnramifiedOutsideOfCutoff : Prop :=
  ∀ C : ℕ → ℕ → ℕ, DiscrDvdPow → CutoffCount C → UnramifiedOutsideCount (cutoffConstant C)

-- Project 11 · P.M47634 · lines 13–14
def MultiplicityOfUnramifiedOutside : Prop :=
  ∀ C : ℕ → ℕ → ℕ, UnramifiedOutsideCount C → DiscriminantMultiplicityCount C

-- Project 11 · P.M47634 · lines 16–17
def NearlyLinearOfMultiplicity : Prop :=
  ∀ C : ℕ → ℕ → ℕ, DiscriminantMultiplicityCount C → NearlyLinearCount C

-- Project 11 · P.M47634 · lines 19–21
def MalleUpperOfUnramifiedOutside : Prop :=
  ∀ C : ℕ → ℕ → ℕ, RamifiedIndexPowerDvd → UnramifiedOutsideCount C → MalleUpperCount C

-- Project 11 · P.M47634 · lines 23–25
def PowerClassOfUnramifiedOutside : Prop := ∀ C : ℕ → ℕ → ℕ, RootExtensionDiscrSupport →
    RadicalClassesPerExtension → UnramifiedOutsideCount C → PowerClassCount (powerClassConstant C)

-- Project 11 · P.M47634 · lines 27–28
def ClassGroupTorsionOfPowerClass : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ, PowerClassCount C → ClassGroupTorsionCount C

end ClassGroupsAndFieldsReading
