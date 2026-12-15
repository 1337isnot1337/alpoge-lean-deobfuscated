import Mathlib.Algebra.MvPolynomial.Rename
import RationalAbc.Weights.Frame

/-!
# Witt addition and coefficient derivatives

Treat the two summands as separate families of variables x and η.
The coefficient of ηᴵ in Q(x + η), with Witt addition in every slot,
is the polynomial called the I-th derivative here. This definition
uses no division by factorials and works in characteristic p.

Only the coefficients below the depth of a slot can affect evaluation.
The truncation lemmas let us use that observation even when an identity
would fail for infinite Witt vectors.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Auxiliary

section Expansion
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} (K : Type) [CommRing K]

-- Project 11 · P.M36453 · lines 65–66
def mapFamily {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (z : WittFamily p ι S) : WittFamily p ι S' :=
  fun l => WittVector.map f (z l)

-- Project 11 · P.M36453 · lines 72–78
-- The inner variables represent x and the outer variables represent η.
variable (p dep) in

def expandAtSum : WittCoordinatePolynomial K dep →ₐ[K]
    WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep :=
  evalWitt K dep
    (mapFamily (C : WittCoordinatePolynomial K dep →+*
        WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep)
      (wittVariables p dep K) +
      wittVariables p dep (WittCoordinatePolynomial K dep))

-- Extract the coefficient indexed by I in the outer variables.
variable (p) in

def wittDerivative (I : WittMultiIndex dep) : Module.End K (WittCoordinatePolynomial K dep) :=
  ((lcoeff (WittCoordinatePolynomial K dep) I).restrictScalars K).comp (expandAtSum p dep K).toLinearMap

end Expansion

section Coordinates

-- Project 11 · P.M14500 · lines 10–10
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

-- Project 11 · P.M14500 · lines 24–41
variable [Fact p.Prime]

theorem expand_X (v : WittCoordIdx dep) :
    expandAtSum p dep K (X v) =
      (WittVector.map (C : WittCoordinatePolynomial K dep →+*
          WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep)
        (wittVariables p dep K v.1.1) +
        wittVariables p dep (WittCoordinatePolynomial K dep) v.1.1).coeff v.1.2 :=
  aeval_X _ _

-- The cutoff is strict here, so this also handles a slot of depth zero.
theorem truncate_eq_iff_lt {S : Type} [CommRing S] {n : ℕ} {a b : WittVector p S} :
    WittVector.truncate n a = WittVector.truncate n b ↔ ∀ j < n, a.coeff j = b.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) h
    rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  · intro h
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact h i i.2

end Coordinates

section Evaluation

-- Project 11 · P.M44118 · lines 12–35
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

omit [Fact p.Prime] in
theorem evalWitt_X (z : WittFamily p ι S) (v : WittCoordIdx dep) :
    evalWitt K dep z (X v) = (z v.1.1).coeff v.1.2 := aeval_X _ _

-- The polynomial sees only the truncation in each slot.
theorem evalWitt_congr {z z' : WittFamily p ι S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    evalWitt K dep z = evalWitt K dep z' := by
  refine algHom_ext fun v => ?_
  rw [evalWitt_X, evalWitt_X]
  exact truncate_eq_iff_lt.1 (h v.1.1) v.1.2 v.2

-- Evaluation commutes with extending the coefficient algebra.
theorem map_evalWitt (φ : S →ₐ[K] S') (z : WittFamily p ι S) (Q : WittCoordinatePolynomial K dep) :
    φ (evalWitt K dep z Q) = evalWitt K dep (mapFamily (φ : S →+* S') z) Q := by
  have : φ.comp (evalWitt K dep z) = evalWitt K dep (mapFamily (φ : S →+* S') z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, evalWitt_X, evalWitt_X, mapFamily, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem mapFamily_add (f : S →+* S') (x y : WittFamily p ι S) :
    mapFamily f (x + y) = mapFamily f x + mapFamily f y := by
  funext l
  exact _root_.map_add (WittVector.map f) (x l) (y l)

-- Project 11 · P.M44118 · lines 41–53
theorem truncate_eval_variables (z : WittFamily p ι S) (l : ι) :
    WittVector.truncate (dep l)
      (mapFamily (evalWitt K dep z : WittCoordinatePolynomial K dep →+* S) (wittVariables p dep K) l) =
      WittVector.truncate (dep l) (z l) := by
  refine truncate_eq_iff_lt.2 fun j hj => ?_
  rw [mapFamily, WittVector.map_coeff, Coord.coeff_lt_depth hj]
  exact evalWitt_X z _

theorem evalWitt_variables {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    (Q : WittCoordinatePolynomial K dep) : evalWitt K dep (wittVariables p dep K) Q = Q := by
  have : evalWitt K dep (wittVariables p dep K) = AlgHom.id K _ := by
    refine algHom_ext fun v => ?_
    rw [evalWitt_X, Coord.coeff_index]
    rfl
  exact DFunLike.congr_fun this Q

-- Project 11 · P.M44118 · lines 78–84
theorem wittDerivative_eq_coeff (I : WittMultiIndex dep) (Q : WittCoordinatePolynomial K dep) :
    wittDerivative p K I Q = (expandAtSum p dep K Q).coeff I := rfl

theorem mapFamily_comp {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f : A →+* B)
    (z : WittFamily p ι A) : mapFamily g (mapFamily f z) = mapFamily (g.comp f) z := by
  funext l
  ext j
  simp only [mapFamily, WittVector.map_coeff, RingHom.comp_apply]

-- Project 11 · P.M44118 · lines 108–140
-- Evaluate both groups of variables in the same algebra.
variable (K dep) in

private def evalAtPair (x η : WittFamily p ι S) :
    WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep →ₐ[K] S :=
  aevalTower (evalWitt K dep x) fun v => (η v.1.1).coeff v.1.2

-- Evaluating the two families separately agrees with evaluation at their sum.
private theorem evalAtPair_expand (x η : WittFamily p ι S) (Q : WittCoordinatePolynomial K dep) :
    evalAtPair dep K x η (expandAtSum p dep K Q) = evalWitt K dep (x + η) Q := by
  rw [expandAtSum, map_evalWitt, mapFamily_add, mapFamily_comp]
  refine DFunLike.congr_fun (evalWitt_congr fun l => ?_) Q
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, evalAtPair, aevalTower_comp_C, truncate_eval_variables]
  congr 1
  refine truncate_eq_iff_lt.2 fun j hj => ?_
  rw [mapFamily, WittVector.map_coeff, Coord.coeff_lt_depth hj]
  exact aevalTower_X _ _ _

omit [Fact p.Prime] in
private theorem evalAtPair_monomial (x η : WittFamily p ι S) (I : WittMultiIndex dep)
    (R : WittCoordinatePolynomial K dep) :
    evalAtPair dep K x η (monomial I R) = evalWitt K dep x R * evalWitt K dep η (monomial I 1) := by
  rw [monomial_eq, monomial_eq, C_1, one_mul, map_mul, map_finsuppProd, map_finsuppProd, evalAtPair, aevalTower_C]
  simp only [map_pow, aevalTower_X, evalWitt_X]

-- We may include extra zero coefficients by summing over a larger finite set.
omit [Fact p.Prime] in
private theorem evalAtPair_sum (x η : WittFamily p ι S)
    {G : WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep}
    {s : Finset (WittMultiIndex dep)} (hs : G.support ⊆ s) :
    evalAtPair dep K x η G = ∑ I ∈ s, evalWitt K dep x (G.coeff I) * evalWitt K dep η (monomial I 1) := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum, ← Finset.sum_subset hs]
  · exact Finset.sum_congr rfl fun I _ => evalAtPair_monomial x η I _
  · intro I _ hI
    rw [notMem_support_iff.1 hI, map_zero, zero_mul]

-- This finite Taylor expansion is the coefficient identity used in P.M68349.
theorem evalWitt_add (x η : WittFamily p ι S) (Q : WittCoordinatePolynomial K dep)
    {s : Finset (WittMultiIndex dep)} (hs : (expandAtSum p dep K Q).support ⊆ s) :
    evalWitt K dep (x + η) Q =
      ∑ I ∈ s, evalWitt K dep x (wittDerivative p K I Q) * evalWitt K dep η (monomial I 1) := by
  rw [← evalAtPair_expand, evalAtPair_sum x η hs]
  rfl

-- Project 11 · P.M44118 · lines 157–166
-- The coefficient of the zero increment is the original polynomial.
theorem derivative_zero : wittDerivative p K (0 : WittMultiIndex dep) = 1 := by
  refine LinearMap.ext fun Q => ?_
  have h : (evalAtPair dep K (wittVariables p dep K) 0 :
      WittCoordinatePolynomial (WittCoordinatePolynomial K dep) dep →+*
        WittCoordinatePolynomial K dep) = constantCoeff := by
    refine ringHom_ext (fun R => ?_) fun v => ?_
    · rw [RingHom.coe_coe, evalAtPair, aevalTower_C, evalWitt_variables, constantCoeff_C]
    · rw [RingHom.coe_coe, evalAtPair, aevalTower_X, constantCoeff_X]
      exact WittVector.zero_coeff _ _ _
  have h' := evalAtPair_expand (wittVariables p dep K) 0 Q
  rw [add_zero, evalWitt_variables, ← RingHom.coe_coe, h] at h'
  exact h'

end Evaluation

end RationalAbcReading.Auxiliary
