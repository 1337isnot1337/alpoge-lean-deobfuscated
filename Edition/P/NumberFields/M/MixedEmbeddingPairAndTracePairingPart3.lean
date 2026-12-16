/- Reading edition
Defines an additive map from pairs of number field elements into a scaled Euclidean
product and a real trace pairing on mixed coordinates.
-/

import P.NumberFields.A.ArithmeticModelStatementsPart3

noncomputable section
namespace ArithmeticCore.NumberFields
open NumberField NumberField.mixedEmbedding Module
open scoped Classical

variable (F : Type) [Field F] [NumberField F]

abbrev EuclideanMixedPair := WithLp 2 (euclidean.mixedSpace F × euclidean.mixedSpace F)

def shearedMixedEmbedding (x : mixedSpace F) (ε : ℝ) : F × F →+ EuclideanMixedPair F where
  toFun p := WithLp.toLp 2 ((euclidean.toMixed F).symm (ε • mixedEmbedding F p.1),
    (euclidean.toMixed F).symm (ε⁻¹ • (mixedEmbedding F p.2 + x * mixedEmbedding F p.1)))
  map_zero' := by simp
  map_add' p q := by
    rw [← WithLp.toLp_add]
    congr 1
    ext1
    · simp [smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, map_add, mul_add, smul_add, Prod.snd_add]
      abel

def mixedTracePairing (u v : mixedSpace F) : ℝ :=
  ∑ w : {w : InfinitePlace F // w.IsReal}, u.1 w * v.1 w + ∑ w : {w : InfinitePlace F // w.IsComplex}, 2 * (u.2 w * v.2 w).re

end ArithmeticCore.NumberFields
