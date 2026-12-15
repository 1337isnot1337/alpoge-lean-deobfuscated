import RationalAbc.LocalEstimate.GeometryModel
import RationalAbc.PairApproximation
import RationalAbc.LocalEstimate.QuotientTransfer

/-!
# A finite output step in ambient coordinates

A subspace modulo O is represented by its preimage, which contains
the corresponding power of O. All our K-matrices preserve these
powers by Sub.map_pow_le. Thus preimages and intersections need no
correction. Matrix images must be enlarged by the target power.
Taking O = ⊥ gives the original calculation.

The level estimate below uses just monotonicity of these operations.
Identifying the resulting coefficient spaces with the steps of an
interpolating filtration is a separate assertion.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps

variable {K : Type} [Field K]

-- Project 11 · P.M75980 · lines 28–32, 39–40
def nodeMatrix (s : OnePoint K) : Matrix (Fin 2) (Fin 2) K :=
  s.elim !![0, 1; -1, 0] fun a => !![1, -a; 0, 1]

def representative (s : OnePoint K) : K × K := s.elim (1, 0) fun a => (a, 1)

def linearForm {K : Type} [CommRing K] (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : K[X] :=
  C (g i 0) * X + C (g i 1)

/-- Change the two homogeneous coordinates on forms of degree e − 1. -/
def changeMatrix {K : Type} [CommRing K] (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) : Matrix (Fin e) (Fin e) K :=
  fun i j => (linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (e - 1 - j)).coeff i

def evaluation {K : Type} [CommRing K] (p : K × K) (e : ℕ) : Matrix Unit (Fin e) K :=
  fun _ i => p.1 ^ (i : ℕ) * p.2 ^ (e - 1 - i)

def multiply {K : Type} [CommRing K] (q : K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K :=
  fun r i => (q * X ^ (i : ℕ)).coeff r

variable {M : ValuedSpace.{0} K}

-- Project 11 · P.M75980 · lines 19–21
/-- Select coefficient j and require it to lie in the j-th subspace. -/
def productSpace {e : ℕ} (A : Fin e → M.Sub Unit) : M.Sub (Fin e) :=
  ⨅ j, (A j).comap2 fun (_ : Unit) i => if i = j then 1 else 0

-- Project 11 · P.M91655 · lines 25–35
-- The common radius R is the one used in P.M67832 lines 24–38.
-- Here we test every j < e. P.M49581 lines 28–30 derive a second
-- description using truncation for integral data. See clipRound_tail.
variable (N : Finset (OnePoint K)) (σ : OnePoint K → OnePoint K) (R : ℕ)
  (O : M.Sub Unit) (z : OnePoint K → ℝ → M.Sub Unit)

def constraints (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v : ↥N, (productSpace (M := M) fun j : Fin e => z v (R - j : ℝ)).map
    (changeMatrix (nodeMatrix (σ v)) e) ⊔ O.pow (Fin e)

/-- Extend by the permitted monomial shifts. -/
def span (e e' : ℕ) : M.Sub (Fin e') :=
  (⨆ i : Fin (e' - e + 1), (constraints N σ R O z e).map
    (multiply (X ^ (i : ℕ)) e e')) ⊔ O.pow (Fin e')

def denominator : K[X] := ∏ v ∈ N, linearForm (nodeMatrix (σ v)) 0 ^ (2 * R)

def coefficients (e : ℕ) : M.Sub (Fin e) :=
  let d := N.card * R
  (span N σ R O z (min e (2 * d + 1)) (e + 2 * d)).comap2
    (multiply (denominator N σ R) e (e + 2 * d))

-- Project 11 · P.M07097 · line 30
-- Project 11 · P.M49581 · line 285
-- We use the unguarded evaluation of P.M67832 line 38, even at nodes.
-- P.M49581 line 128 defines a separate version guarded at the nodes.
/-- Evaluate f at the query, with f ranging over columns for which D·f
belongs to the shifted span. The level sets the column length e. -/
def output (s : OnePoint K) (a : ℝ) : M.Sub Unit :=
  let e := (((N.card * R : ℕ) : ℤ) - ⌈a⌉ + 1).toNat
  (coefficients N σ R O z e).map (evaluation (representative (σ s)) e) ⊔ O

-- Project 11 · P.M66984 · lines 31–46, 52–61
-- For equal radii we can use the same matrices on both sides. Presenting
-- both spaces in ambient coordinates avoids a separate morphism record.
theorem output_mono {O O' : M.Sub Unit} {z z' : OnePoint K → ℝ → M.Sub Unit}
    (hO : O ≤ O') (hz : ∀ v ∈ N, ∀ b, z v b ≤ z' v b) (s : OnePoint K) (a : ℝ) :
    output N σ R O z s a ≤ output N σ R O' z' s a := by
  have jets (e : ℕ) : constraints N σ R O z e ≤ constraints N σ R O' z' e := by
    refine iInf_mono fun v => sup_le_sup (Sub.map_mono2 _ ?_) (Sub.pow_mono hO)
    exact iInf_mono fun j => Sub.comap_mono2 _ (hz v v.property _)
  have shifts (e e' : ℕ) : span N σ R O z e e' ≤ span N σ R O' z' e e' :=
    sup_le_sup (iSup_mono fun _ => Sub.map_mono2 _ (jets e)) (Sub.pow_mono hO)
  exact sup_le_sup (Sub.map_mono2 _ (Sub.comap_mono2 _ (shifts _ _))) hO

-- Project 11 · P.M86677 · lines 43–44
/-- The chosen query vector meets the nonvanishing test in P.M49581 line 285. -/
theorem representative_ne_zero (s : OnePoint K) : representative s ≠ 0 := by
  cases s <;> simp [representative]

-- Consequence of integral_clipRound and P.M49581 lines 20–21.
/-- For j ≥ 2R the real level R − j is at most −R, so this test is vacuous. -/
theorem clipRound_tail {A : Type} [CompleteValuedLattice A]
    (x : LatticeFiltration A) {R j : ℕ} (h : 2 * R ≤ j) :
    (clipRound R x).step (R - j : ℝ) = ⊤ := by
  have bound : (2 : ℝ) * R ≤ j := by exact_mod_cast h
  apply top_unique
  rw [← (integral_clipRound R x).2.1]
  exact (clipRound R x).anti (by linarith)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.JetSteps
