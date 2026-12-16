/- Reading edition
The argument converts abelian varieties, differential form models, smooth models and
embeddings between the public and imported definitions. It transports the corresponding
height bounds in both directions and combines the imported Lang–Silverman, ground field
and height gap theorems.
-/

import Statements.LangSilvermanConjecture
import P.AdditionalResults.P.PolynomialHeightResultExports

noncomputable section
namespace LangSilvermanProof

open NumberField

theorem definitions_eq :
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.placeOrder = @_root_.ArithmeticCore.AbelianHeights2.placeOrder2 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.IsAbovePlace = @_root_.ArithmeticCore.AbelianHeights2.IsAbovePlace2 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.normalizedLogAbs = @_root_.ArithmeticCore.AbelianHeights2.normalizedLogAbs2 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.InLogLattice = @_root_.ArithmeticCore.AbelianHeights2.InLogLattice2 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.specOver = @_root_.ArithmeticCore.AbelianHeights2.AbelianVariety2.specOver2 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.sectionValue = @_root_.ArithmeticCore.AbelianHeights2.AbelianVariety2.sectionValue2 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt = @_root_.ArithmeticCore.AbelianHeights2.AbelianVariety2.IsInertiaAt2 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.IsCompositum = @_root_.ArithmeticCore.AbelianHeights2.IsCompositum2 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.RegularOn = @_root_.ArithmeticCore.AbelianHeights2.Neron2.RegularOn2 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.IsSmoothPlace = @_root_.ArithmeticCore.AbelianHeights2.Neron2.IsSmoothPlace2 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers = @_root_.ArithmeticCore.AbelianHeights2.Neron2.smoothMultipliers2 ∧
    @LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.Eventually = @_root_.ArithmeticCore.AbelianHeights2.Neron2.Eventually2 ∧
    @LangSilvermanConjecture.CanonicalHeights.Ground = @_root_.CanonicalHeights2.Ground2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def toA {F : Type} [Field F] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F) : _root_.ArithmeticCore.AbelianHeights2.AbelianVariety2 F where
  toOver := A.toOver
  grp := A.grp
  proper := A.proper
  integral := A.integral

def ofA {F : Type} [Field F] (A : _root_.ArithmeticCore.AbelianHeights2.AbelianVariety2 F) : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F where
  toOver := A.toOver
  grp := A.grp
  proper := A.proper
  integral := A.integral

theorem inverse {F : Type} [Field F] :
    (∀ A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety F, ofA (toA A) = A) ∧ ∀ A : _root_.ArithmeticCore.AbelianHeights2.AbelianVariety2 F, toA (ofA A) = A :=
  ⟨fun _ => rfl, fun _ => rfl⟩

variable {K : _root_.CanonicalHeights2.Ground2} {A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K} {m : ℕ}

def toM (ω : LangSilvermanConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim) :
    _root_.ArithmeticCore.AbelianHeights2.ImportedTopFormModel K (toA A).functionField2 (toA A).dim where
  ring := ω.ring
  ringFinitelyGenerated := ω.ring_fg
  isFractionRing := ω.isFractionRing
  coord := ω.coord
  isTranscendenceBasis := ω.isTranscendenceBasis
  coeff := ω.coeff
  coeff_ne_zero := ω.coeff_ne_zero

def ofM (ω : _root_.ArithmeticCore.AbelianHeights2.ImportedTopFormModel K (toA A).functionField2 (toA A).dim) :
    LangSilvermanConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim where
  ring := ω.ring
  ring_fg := ω.ringFinitelyGenerated
  isFractionRing := ω.isFractionRing
  coord := ω.coord
  isTranscendenceBasis := ω.isTranscendenceBasis
  coeff := ω.coeff
  coeff_ne_zero := ω.coeff_ne_zero

def toN (𝒩 : LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A (𝓞 K)) : _root_.ArithmeticCore.AbelianHeights2.Neron2.ImportedSmoothModel (toA A) (𝓞 K) where
  left := 𝒩.left
  hom := 𝒩.hom
  smooth := 𝒩.smooth
  separated := 𝒩.separated
  homQuasiCompact := 𝒩.quasiCompact
  generic2 := 𝒩.generic
  isPullback := 𝒩.isPullback

def ofN (𝒩 : _root_.ArithmeticCore.AbelianHeights2.Neron2.ImportedSmoothModel (toA A) (𝓞 K)) : LangSilvermanConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A (𝓞 K) where
  left := 𝒩.left
  hom := 𝒩.hom
  smooth := 𝒩.smooth
  separated := 𝒩.separated
  quasiCompact := 𝒩.homQuasiCompact
  generic := 𝒩.generic2
  isPullback := 𝒩.isPullback

def toE (c : LangSilvermanConjecture.CanonicalHeights.Embedding A m) : _root_.CanonicalHeights2.ImportedEmbedding (toA A) m where
  U := c.U
  s := c.s
  cover := c.cover
  self := c.self
  inf := c.inf
  mul := c.mul
  inj := c.inj

def ofE (c : _root_.CanonicalHeights2.ImportedEmbedding (toA A) m) : LangSilvermanConjecture.CanonicalHeights.Embedding A m where
  U := c.U
  s := c.s
  cover := c.cover
  self := c.self
  inf := c.inf
  mul := c.mul
  inj := c.inj

set_option maxHeartbeats 1000000 in
theorem belowIffImported [NumberField K] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K) (H : ℝ) : LangSilvermanConjecture.CanonicalHeights.Below A H ↔ _root_.CanonicalHeights2.ImportedBelow (toA A) H :=
  ⟨fun h => ⟨h.1, h.2.1, fun ω hω => ⟨(h.2.2 (ofM ω) hω).1, (h.2.2 (ofM ω) hω).2.1,
      fun 𝒩 => (h.2.2 (ofM ω) hω).2.2 (ofN 𝒩)⟩⟩,
    fun h => ⟨h.1, h.2.1, fun ω hω => ⟨(h.2.2 (toM ω) hω).1, (h.2.2 (toM ω) hω).2.1,
      fun 𝒩 => (h.2.2 (toM ω) hω).2.2 (toN 𝒩)⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem overIffImported [NumberField K] (A : LangSilvermanConjecture.Arithmetic.AbelianHeights.AbelianVariety K) (H : ℝ) :
    LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.Over A H ↔ _root_.CanonicalHeights2.Poly.Over (toA A) H :=
  ⟨fun h => ⟨h.1, fun ω hω => ⟨(h.2 (ofM ω) hω).1, fun 𝒩 => (h.2 (ofM ω) hω).2 (ofN 𝒩)⟩⟩,
    fun h => ⟨h.1, fun ω hω => ⟨(h.2 (toM ω) hω).1, fun 𝒩 => (h.2 (toM ω) hω).2 (toN 𝒩)⟩⟩⟩

set_option maxHeartbeats 1000000 in
theorem langSilvermanIffImported : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.LangSilverman ↔ _root_.CanonicalHeights2.Poly.ImportedLangSilverman :=
  ⟨fun h K _ A m c hd P hP => (belowIffImported (ofA A) _).1 (h K (ofA A) m (ofE (A := ofA A) c) hd P hP),
    fun h K _ A m c hd P hP => (belowIffImported A _).2 (h K (toA A) m (toE c) hd P hP)⟩

set_option maxHeartbeats 1000000 in
theorem overGroundIffImported : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.OverGround ↔ _root_.CanonicalHeights2.Poly.ImportedOverGround :=
  ⟨fun h K _ A m c hd =>
      ⟨fun P hP => (overIffImported (ofA A) _).1 ((h K (ofA A) m (ofE (A := ofA A) c) hd).1 P hP),
        fun t ht => (overIffImported (ofA A) _).1 ((h K (ofA A) m (ofE (A := ofA A) c) hd).2.1 t ht),
        fun r P hl hP => (overIffImported (ofA A) _).1 ((h K (ofA A) m (ofE (A := ofA A) c) hd).2.2 r P hl hP)⟩,
    fun h K _ A m c hd =>
      ⟨fun P hP => (overIffImported A _).2 ((h K (toA A) m (toE c) hd).1 P hP),
        fun t ht => (overIffImported A _).2 ((h K (toA A) m (toE c) hd).2.1 t ht),
        fun r P hl hP => (overIffImported A _).2 ((h K (toA A) m (toE c) hd).2.2 r P hl hP)⟩⟩

set_option maxHeartbeats 1000000 in
theorem heightGapIffImported : LangSilvermanConjecture.CanonicalHeights.PolynomialBounds.HeightGap ↔ _root_.CanonicalHeights2.Poly.HeightGapAndSubgroupCount :=
  ⟨fun h K _ A m c => h K (ofA A) m (ofE (A := ofA A) c), fun h K _ A m c => h K (toA A) m (toE c)⟩

theorem iff : LangSilvermanConjecture.Statement ↔
    ((type_of% @PolynomialHeightResults.importedLangSilvermanProof) ∧ (type_of% @PolynomialHeightResults.importedOverGroundProof) ∧ (type_of% @PolynomialHeightResults.importedHeightGapProof)) :=
  and_congr langSilvermanIffImported (and_congr overGroundIffImported heightGapIffImported)

theorem published_result : LangSilvermanConjecture.Statement :=
  iff.2 ⟨PolynomialHeightResults.importedLangSilvermanProof, PolynomialHeightResults.importedOverGroundProof, PolynomialHeightResults.importedHeightGapProof⟩

end LangSilvermanProof
end
