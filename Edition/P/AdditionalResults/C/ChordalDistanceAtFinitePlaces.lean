/- Reading edition
Defines the wedge of two plane vectors, their max norm at a finite place, the normalized
chordal distance between them, and a truncated logarithmic distance scaled by a degree D
and a prime p.
-/

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

open Polynomial NumberField

variable {L : Type} [Field L] [NumberField L]

def det2 (u u' : Fin 2 → L) : L := u 0 * u' 1 - u 1 * u' 0

noncomputable def pairMaxNorm (w : FinitePlace L) (u : Fin 2 → L) : ℝ := max (w (u 0)) (w (u 1))

noncomputable def projectiveDistance (w : FinitePlace L) (u u' : Fin 2 → L) : ℝ :=
  w (det2 u u') / (pairMaxNorm w u * pairMaxNorm w u')

noncomputable def logChordalDist (D : ℕ) (w : FinitePlace L) (p : ℕ) (u u' : Fin 2 → L) : ℝ :=
  Real.log (max 1 (projectiveDistance w u u' ^ D / w (p : L)))

end TwoEmbeddingInterpolation
