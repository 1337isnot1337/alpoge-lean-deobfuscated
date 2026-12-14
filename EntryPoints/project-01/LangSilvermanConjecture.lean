import Statements.LangSilvermanConjecture
import P.M21797

/-!
The argument converts abelian varieties, differential form models, smooth models and
embeddings between the public and imported definitions. It transports the corresponding
height bounds in both directions and combines the imported Lang–Silverman, ground field
and height gap theorems.

Source · project-01 · Statements.LangSilvermanConjectureProved · lines 1–140
-/

namespace ReadingEdition.LangSilvermanConjectureAdapter

open w439130.w611278 renaming
  w316878 → importedPlaceOrder,
  w886516 → importedIsAbovePlace,
  w823236 → importedNormalizedLogAbs,
  w052957 → importedInLogLattice,
  w765773 → importedIsCompositum,
  w864268 → ImportedAbelianVariety,
  w219925 → ImportedTopFormModel
open w439130.w611278.w864268 renaming
  w189154 → importedSpecOver,
  w331436 → importedSectionValue,
  w432164 → importedIsInertiaAt
open w439130.w611278.w681870 renaming
  w620455 → importedRegularOn,
  w605109 → importedIsSmoothPlace,
  w170831 → importedSmoothMultipliers,
  v133500 → importedEventually,
  w611878 → ImportedSmoothModel
open w249175 renaming
  w186652 → ImportedGround,
  v106995 → ImportedEmbedding,
  w098372 → ImportedBelow
open w249175.Poly renaming
  Over → ImportedOver,
  w662277 → ImportedLangSilverman,
  w674139 → ImportedOverGround,
  w551207 → ImportedHeightGap
open w310353 renaming
  w794066 → importedLangSilvermanProof,
  w013952 → importedOverGroundProof,
  w938749 → importedHeightGapProof

noncomputable section
namespace LangSilvermanTransfer

open NumberField

-- Definitional equality identifies the arithmetic and local geometric predicates used
-- in both formulations.
theorem arithmeticDefinitionsAgree :
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.placeOrder = @importedPlaceOrder ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.IsAbovePlace = @importedIsAbovePlace ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.normalizedLogAbs = @importedNormalizedLogAbs ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.InLogLattice = @importedInLogLattice ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.specOver = @importedSpecOver ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.sectionValue = @importedSectionValue ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt = @importedIsInertiaAt ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.IsCompositum = @importedIsCompositum ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.RegularOn = @importedRegularOn ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.IsSmoothPlace = @importedIsSmoothPlace ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers = @importedSmoothMultipliers ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.Eventually = @importedEventually ∧
    @LangSilvermanConjecture.CanonicalHeights.Ground = @ImportedGround :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- Copying the underlying scheme and its structure preserves the geometric data of the
-- abelian variety.
def toA {F : Type} [Field F] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F) : ImportedAbelianVariety F where
  toOver := A.toOver
  grp := A.grp
  proper := A.proper
  integral := A.integral

def ofA {F : Type} [Field F] (A : ImportedAbelianVariety F) : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F where
  toOver := A.toOver
  grp := A.grp
  proper := A.proper
  integral := A.integral

-- Both conversions recover the original variety by definitional equality.
theorem inverse {F : Type} [Field F] :
    (∀ A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F, ofA (toA A) = A) ∧ ∀ A : ImportedAbelianVariety F, toA (ofA A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

variable {K : ImportedGround} {A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K} {m : ℕ}

-- The top form conversions preserve the coordinate ring, transcendence basis and
-- nonzero coefficient.
def toM (ω : LangSilvermanConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim) :
    ImportedTopFormModel K (toA A).v777681 (toA A).dim where
  ring := ω.ring
  w045900 := ω.ring_fg
  isFractionRing := ω.isFractionRing
  coord := ω.coord
  isTranscendenceBasis := ω.isTranscendenceBasis
  coeff := ω.coeff
  coeff_ne_zero := ω.coeff_ne_zero

def ofM (ω : ImportedTopFormModel K (toA A).v777681 (toA A).dim) :
    LangSilvermanConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim where
  ring := ω.ring
  ring_fg := ω.w045900
  isFractionRing := ω.isFractionRing
  coord := ω.coord
  isTranscendenceBasis := ω.isTranscendenceBasis
  coeff := ω.coeff
  coeff_ne_zero := ω.coeff_ne_zero

-- The smooth model conversions retain the structural morphism and its generic fibre
-- pullback.
def toN (𝒩 : LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A (𝓞 K)) : ImportedSmoothModel (toA A) (𝓞 K) where
  left := 𝒩.left
  hom := 𝒩.hom
  smooth := 𝒩.smooth
  separated := 𝒩.separated
  w004176 := 𝒩.quasiCompact
  w630204 := 𝒩.generic
  isPullback := 𝒩.isPullback

def ofN (𝒩 : ImportedSmoothModel (toA A) (𝓞 K)) : LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A (𝓞 K) where
  left := 𝒩.left
  hom := 𝒩.hom
  smooth := 𝒩.smooth
  separated := 𝒩.separated
  quasiCompact := 𝒩.w004176
  generic := 𝒩.w630204
  isPullback := 𝒩.isPullback

-- The embedding conversions preserve the sections that determine the height.
def toE (c : LangSilvermanConjecture.CanonicalHeights.Embedding A m) : ImportedEmbedding (toA A) m where
  U := c.U
  s := c.s
  cover := c.cover
  self := c.self
  inf := c.inf
  mul := c.mul
  inj := c.inj

def ofE (c : ImportedEmbedding (toA A) m) : LangSilvermanConjecture.CanonicalHeights.Embedding A m where
  U := c.U
  s := c.s
  cover := c.cover
  self := c.self
  inf := c.inf
  mul := c.mul
  inj := c.inj

-- Transporting the quantified top forms and smooth models identifies every clause of
-- the height bound.
set_option maxHeartbeats 1000000 in
theorem belowIffImported [NumberField K] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K) (H : ℝ) : LangSilvermanConjecture.CanonicalHeights.Below A H ↔ ImportedBelow (toA A) H :=
  ⟨fun h => ⟨h.1, h.2.1, fun ω hω => ⟨(h.2.2 (ofM ω) hω).1, (h.2.2 (ofM ω) hω).2.1,
      fun 𝒩 => (h.2.2 (ofM ω) hω).2.2 (ofN 𝒩)⟩⟩,
    fun h => ⟨h.1, h.2.1, fun ω hω => ⟨(h.2.2 (toM ω) hω).1, (h.2.2 (toM ω) hω).2.1,
      fun 𝒩 => (h.2.2 (toM ω) hω).2.2 (toN 𝒩)⟩⟩⟩

-- The ground field bound requires the same conversions for regular forms and their
-- smooth models.
set_option maxHeartbeats 1000000 in
theorem overIffImported [NumberField K] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K) (H : ℝ) :
    LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.Over A H ↔ ImportedOver (toA A) H :=
  ⟨fun h => ⟨h.1, fun ω hω => ⟨(h.2 (ofM ω) hω).1, fun 𝒩 => (h.2 (ofM ω) hω).2 (ofN 𝒩)⟩⟩,
    fun h => ⟨h.1, fun ω hω => ⟨(h.2 (toM ω) hω).1, fun 𝒩 => (h.2 (toM ω) hω).2 (toN 𝒩)⟩⟩⟩

-- Converting the embedding allows the pointwise canonical height bound to pass through
-- the equivalence for Below.
set_option maxHeartbeats 1000000 in
theorem langSilvermanIffImported : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.LangSilverman ↔ ImportedLangSilverman :=
  ⟨fun h K _ A m c hd P hP => (belowIffImported (ofA A) _).1 (h K (ofA A) m (ofE (A := ofA A) c) hd P hP),
    fun h K _ A m c hd P hP => (belowIffImported A _).2 (h K (toA A) m (toE c) hd P hP)⟩

-- Apply the equivalence for Over separately to the generating point, height threshold
-- and regulator bounds.
set_option maxHeartbeats 1000000 in
theorem overGroundIffImported : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.OverGround ↔ ImportedOverGround :=
  ⟨fun h K _ A m c hd =>
      ⟨fun P hP => (overIffImported (ofA A) _).1 ((h K (ofA A) m (ofE (A := ofA A) c) hd).1 P hP),
        fun t ht => (overIffImported (ofA A) _).1 ((h K (ofA A) m (ofE (A := ofA A) c) hd).2.1 t ht),
        fun r P hl hP => (overIffImported (ofA A) _).1 ((h K (ofA A) m (ofE (A := ofA A) c) hd).2.2 r P hl hP)⟩,
    fun h K _ A m c hd =>
      ⟨fun P hP => (overIffImported A _).2 ((h K (toA A) m (toE c) hd).1 P hP),
        fun t ht => (overIffImported A _).2 ((h K (toA A) m (toE c) hd).2.1 t ht),
        fun r P hl hP => (overIffImported A _).2 ((h K (toA A) m (toE c) hd).2.2 r P hl hP)⟩⟩

-- The height gap and counting inequalities agree directly after converting the variety
-- and embedding.
set_option maxHeartbeats 1000000 in
theorem heightGapIffImported : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.HeightGap ↔ ImportedHeightGap :=
  ⟨fun h K _ A m c => h K (ofA A) m (ofE (A := ofA A) c), fun h K _ A m c => h K (toA A) m (toE c)⟩

-- Combining the three equivalences identifies the public statement with the conjunction
-- of the imported theorem types.
theorem iff : LangSilvermanConjecture.Statement ↔
    ((type_of% @importedLangSilvermanProof) ∧ (type_of% @importedOverGroundProof) ∧ (type_of% @importedHeightGapProof)) :=
  and_congr langSilvermanIffImported (and_congr overGroundIffImported heightGapIffImported)

-- The reverse implication transports the three imported proofs to the public statement.
theorem langSilvermanConjectureProved : LangSilvermanConjecture.Statement :=
  iff.2 ⟨importedLangSilvermanProof, importedOverGroundProof, importedHeightGapProof⟩

end LangSilvermanTransfer
end

end ReadingEdition.LangSilvermanConjectureAdapter
