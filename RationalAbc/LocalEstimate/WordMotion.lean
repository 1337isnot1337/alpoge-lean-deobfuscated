import RationalAbc.LocalEstimate.SymbolMotion
import Mathlib.Tactic.Group

/-!
# Finite words for the Witt-symbol calculation

Archive P.M30984:16–26, P.M61821:16–35,70–118 and P.M90351:20–25,49–131.
A letter pairs a vector in the block module with a field-valued function
on the index set. For each argument, conjugate a shear by the torus value
of this function, taking the identity where it vanishes. Multiply letters in
list order, so the head acts last. Consecutive (u,t), (v,t) act exactly
like (u+v,t). Reordering letters uses the uniform estimate below.

We assume additive shears, their action on the upper base filtration,
and sign conjugacy. We also assume bounds for permutations of words and
products of m+1 defects. They give the five symbol laws, hence a uniform
defect bound and a separate bound for each integer.
-/

noncomputable section
open Filter RationalAbcReading.Lifts
open MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open Sampling ValuedSpace SlotTransport BlockSubmodule

namespace BlockLaws
variable {p m : ℕ} [Fact p.Prime] {κ : ℝ}
  {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {Z : BlockSubmodule p m → Ω.UnitFiltration}
  (X : BlockLaws m κ Z) {ι : Type}

/-- P.M30984:18 and P.M61821:16. A word is a list of labelled vectors.
Its total records the sum of the vectors at each label. -/
abbrev BlockWord (p m : ℕ) [Fact p.Prime] (ι : Type) :=
  List (BlockVector p m × (ι → PrimeFieldClosure p))
abbrev WordTotal (p m : ℕ) [Fact p.Prime] (ι : Type) :=
  (ι → PrimeFieldClosure p) →₀ BlockVector p m

def total (w : BlockWord p m ι) : WordTotal p m ι :=
  (w.map fun l => Finsupp.single l.2 l.1).sum
def canonicalWord (x : WordTotal p m ι) : BlockWord p m ι :=
  x.support.toList.map fun t => (x t, t)
def along (χ : SymbolRing (ι → PrimeFieldClosure p)) (v : BlockVector p m) : WordTotal p m ι :=
  χ.coeff.mapRange (· • v) (zero_smul _ _)

theorem total_canonical (x : WordTotal p m ι) : total (canonicalWord x) = x := by
  rw [total, canonicalWord, List.map_map]
  exact (Finset.sum_map_toList _ _).trans (Finsupp.sum_single x)
theorem total_append (w w' : BlockWord p m ι) : total (w ++ w') = total w + total w' := by
  simp [total]
theorem total_cons (l : BlockVector p m × (ι → PrimeFieldClosure p)) (w : BlockWord p m ι) :
    total (l :: w) = Finsupp.single l.2 l.1 + total w := by simp [total]
theorem along_add (χ ψ : SymbolRing (ι → PrimeFieldClosure p)) (v : BlockVector p m) :
    along (χ + ψ) v = along χ v + along ψ v := by
  ext1 t
  simp [along, add_smul]
theorem along_zero (v : BlockVector p m) : along (0 : SymbolRing (ι → PrimeFieldClosure p)) v = 0 := by
  simp [along]
theorem along_symbol (z : ℤ) (t : ι → PrimeFieldClosure p) (v : BlockVector p m) :
    along (z • symbolOf t) v = Finsupp.single t (z • v) := by
  simp [along, symbolOf]

/-- Archive P.M90351:49–52. Keep both signs of each coefficient, in order. -/
def signedPair (m : ℕ) (c : ℤ) (t : ι → PrimeFieldClosure p) : BlockWord p m ι :=
  [(c • basisVector 1, t), (-(c • basisVector 1), -t)]

def wittWord (m : ℕ) (h : ℤ) (ξ : WittVector p (ι → PrimeFieldClosure p)) : BlockWord p m ι :=
  (List.ofFn fun j : Fin (m + 1) =>
    signedPair m ((p : ℤ) ^ (j : ℕ) * h) (ξ.coeff j ^ p ^ (m + 1 - 1 - j))).flatten

private theorem total_signedPair (c : ℤ) (t : ι → PrimeFieldClosure p) :
    total (signedPair m c t) = along (c • (symbolOf t - symbolOf (-t))) (basisVector 1) := by
  rw [smul_sub, sub_eq_add_neg, ← neg_smul, along_add, along_symbol, along_symbol, neg_smul]
  simp [total, signedPair]

private theorem total_flatten (l : List (BlockWord p m ι)) : total l.flatten = (l.map total).sum := by
  induction l with
  | nil => simp [total]
  | cons w l ih => rw [List.flatten_cons, total_append, ih, List.map_cons, List.sum_cons]

private theorem along_sum {J : Type} (s : Finset J) (χ : J → SymbolRing (ι → PrimeFieldClosure p))
    (v : BlockVector p m) : along (∑ j ∈ s, χ j) v = ∑ j ∈ s, along (χ j) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using along_zero (ι := ι) v
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, along_add, ih]

theorem total_wittWord (h : ℤ) (ξ : WittVector p (ι → PrimeFieldClosure p)) :
    total (wittWord m h ξ) = along (wittSymbol (m + 1) h ξ) (basisVector 1) := by
  rw [wittWord, total_flatten, List.map_ofFn, List.sum_ofFn, wittSymbol, along_sum]
  exact Finset.sum_congr rfl fun j _ => total_signedPair _ _

/-- Abstract additive shears, realized at coordinate 0 in FrameShears.
The sign conjugacy below is P.M90351:78–83 on multiples of e₁ at t = −1.
The line identity is the action used at P.M61821:110–118. -/
structure BlockShears where
  shear : BlockVector p m → valuePreservingAutos (Ω.Sub Unit)
  add : ∀ u v, shear (u + v) = shear u * shear v
  line : ∀ z : ZMod (p ^ (m + 1)),
    shear (z • basisVector 1) • (X.twistedPair 0).up = (X.twistedPair z).up
  sign : ∀ (D : ℕ) (z : ZMod (p ^ (m + 1))),
    shear (z • basisVector 1) *
      unitAction ((spectralCharacters Ω).torus (X.twistedPair 0) p D (-1)) *
      shear (-(z • basisVector 1)) =
      unitAction ((spectralCharacters Ω).torus (X.twistedPair z) p D (-1))

namespace BlockShears
variable {X} (S : X.BlockShears)

-- Archive P.M39982:16–33, at coordinate 0.
open Classical in
def letter (v : BlockVector p m) (D : ℕ) (t : PrimeFieldClosure p) :
    valuePreservingAutos (Ω.Sub Unit) :=
  if h : t = 0 then 1 else
    unitAction ((spectralCharacters Ω).torus (X.twistedPair 0) p D (Units.mk0 t h))⁻¹ *
      S.shear v * unitAction ((spectralCharacters Ω).torus (X.twistedPair 0) p D (Units.mk0 t h))

theorem letter_zero (D : ℕ) (t : PrimeFieldClosure p) : S.letter 0 D t = 1 := by
  have zero : S.shear 0 = 1 := mul_left_cancel (a := S.shear 0)
    (by rw [← S.add, zero_add, mul_one])
  by_cases h : t = 0
  · simp [letter, h]
  · simp [letter, h, zero]

theorem letter_add (u v : BlockVector p m) (D : ℕ) (t : PrimeFieldClosure p) :
    S.letter (u + v) D t = S.letter u D t * S.letter v D t := by
  by_cases h : t = 0
  · simp [letter, h]
  · simp only [letter, dite_eq_right h, S.add, map_inv]
    group

def action (w : BlockWord p m ι) (D : ℕ) (i : ι) : valuePreservingAutos (Ω.Sub Unit) :=
  (w.map fun l => S.letter l.1 D (l.2 i)).prod
def orbit (w : BlockWord p m ι) (D : ℕ) (i : ι) : Ω.UnitFiltration :=
  S.action w D i • (X.twistedPair 0).up

theorem orbit_cons (l : BlockVector p m × (ι → PrimeFieldClosure p)) (w : BlockWord p m ι)
    (D : ℕ) (i : ι) :
    S.orbit (l :: w) D i = S.letter l.1 D (l.2 i) • S.orbit w D i := by
  simp [orbit, action, mul_smul]
theorem orbit_append (w w' : BlockWord p m ι) (D : ℕ) (i : ι) :
    S.orbit (w ++ w') D i = S.action w D i • S.orbit w' D i := by
  simp [orbit, action, mul_smul]
theorem orbit_nil (D : ℕ) (i : ι) : S.orbit [] D i = (X.twistedPair 0).up := one_smul _ _

/-- P.M99968:136. Only reordering the word at the base filtration
is required. For each pair of words the constant is uniform in D and i. -/
def PermutationLaw (ι : Type) : Prop :=
  ∀ {w w' : BlockWord p m ι}, w.Perm w' → UniformStepError p (S.orbit w) (S.orbit w')

def eval (χ : SymbolRing (ι → PrimeFieldClosure p)) : ℕ → ι → Ω.UnitFiltration :=
  S.orbit (canonicalWord (along χ (basisVector 1)))

/-- P.M62968:210–215 after removing the zero bottom summand. -/
def ProductLaw (ι : Type) : Prop :=
  ∀ s t : Fin (m + 1) → ι → PrimeFieldClosure p, (∀ j i, s j i + t j i ≠ 0) →
    UniformStepError p (S.eval (∏ j, additionDefect (s j) (t j))) (S.eval 0)

section Normalize
variable (perm : S.PermutationLaw ι)
include perm

-- P.M61821:70–83. Extract a chosen label, inserting the zero letter
-- when it was absent.
private theorem extract (x : WordTotal p m ι) (t : ι → PrimeFieldClosure p) :
    UniformStepError p (S.orbit (canonicalWord x))
      (S.orbit ((x t, t) :: canonicalWord (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · refine UniformStepError.of_eq fun D i => ?_
    rw [S.orbit_cons, ht, S.letter_zero, one_smul, Finsupp.erase_of_notMem_support (by simpa using ht)]
  · have h : canonicalWord (x.erase t) = (x.support.erase t).toList.map fun s => (x s, s) := by
      rw [canonicalWord, Finsupp.support_erase]
      refine List.map_congr_left fun s hs => ?_
      rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hs))]
    rw [h, canonicalWord]
    refine perm (List.Perm.map (fun s => (x s, s)) (l₂ := t :: (x.support.erase t).toList) ?_)
    have h' := Finset.toList_insert (Finset.notMem_erase t x.support)
    rwa [Finset.insert_erase (Finsupp.mem_support_iff.2 ht)] at h'

/-- P.M61821:84–92. Merge the first letter with the matching label
of the normalized tail, using exact additivity at a fixed label. -/
theorem normalize (w : BlockWord p m ι) :
    UniformStepError p (S.orbit w) (S.orbit (canonicalWord (total w))) := by
  induction w with
  | nil => exact UniformStepError.of_eq fun D i => by simp [total, canonicalWord]
  | cons l w ih =>
    have h := (ih.trans (S.extract perm (total w) l.2)).smul fun D i => S.letter l.1 D (l.2 i)
    refine ((UniformStepError.of_eq fun D i => S.orbit_cons l w D i).trans h).trans
      ((UniformStepError.of_eq fun D i => ?_).trans (S.extract perm (total (l :: w)) l.2).symm)
    rw [total_cons, S.orbit_cons, S.orbit_cons, Finsupp.erase_add, Finsupp.erase_single, zero_add,
        Finsupp.add_apply, Finsupp.single_eq_same, S.letter_add, mul_smul]

private theorem translate (w : BlockWord p m ι) (χ ψ : SymbolRing (ι → PrimeFieldClosure p))
    (hw : total w = along χ (basisVector 1)) :
    UniformStepError p (fun D i => S.action w D i • S.eval ψ D i) (S.eval (χ + ψ)) := by
  refine (UniformStepError.of_eq fun D i => (S.orbit_append w
    (canonicalWord (along ψ (basisVector 1))) D i).symm).trans ?_
  have hn := S.normalize perm (w ++ canonicalWord (along ψ (basisVector 1)))
  rw [total_append w _, total_canonical, hw, ← along_add] at hn
  exact hn

private theorem integer (z : ℤ) :
    UniformStepError p (S.eval (z • symbolOf (1 : ι → PrimeFieldClosure p)))
      (fun _ _ => (X.twistedPair z).up) := by
  let w : BlockWord p m ι := [(z • basisVector 1, 1)]
  have hw : total w = along (z • symbolOf (1 : ι → PrimeFieldClosure p)) (basisVector 1) := by
    rw [along_symbol]
    simp [w, total]
  refine (show UniformStepError p (S.eval (z • symbolOf (1 : ι → PrimeFieldClosure p)))
      (S.orbit w) from by simpa only [eval, hw] using (S.normalize perm w).symm).trans ?_
  refine UniformStepError.of_eq fun D i => ?_
  have h1 : Units.mk0 (1 : PrimeFieldClosure p) one_ne_zero = 1 := Units.ext rfl
  rw [show w = [(z • basisVector 1, 1)] from rfl, S.orbit_cons, S.orbit_nil]
  change S.letter (z • basisVector 1) D 1 • (X.twistedPair 0).up = _
  rw [letter, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one]
  rw [← Int.cast_smul_eq_zsmul (ZMod (p ^ (m + 1))), S.line]

end Normalize

-- P.M90351:85–102. A single slot digit factors into the two letters
-- carrying opposite labels and opposite vectors.
theorem digit (D : ℕ) (w : ZMod (p ^ (m + 1))) (τ : PrimeFieldClosure p) :
    unitAction ((spectralCharacters Ω).digitAction X.twistedPair D w τ) =
      S.letter ((w * 2⁻¹) • basisVector 1) D τ *
      S.letter (-((w * 2⁻¹) • basisVector 1)) D (-τ) := by
  by_cases h : τ = 0
  · simp [CharacterLaws.digitAction, h, letter]
  have h' : -τ ≠ 0 := neg_ne_zero.2 h
  have neg : Units.mk0 (-τ) h' = -1 * Units.mk0 τ h := by ext; simp
  let T := (spectralCharacters Ω).torus (X.twistedPair 0) p D
  have quot : unitAction (T (Units.mk0 τ h)) * unitAction (T (Units.mk0 (-τ) h'))⁻¹ =
      unitAction (T (-1)) := by
    rw [← map_mul, ← map_inv, ← map_mul]
    congr 2
    ext
    simp [h]
  have prod : unitAction (T (Units.mk0 (-τ) h')) =
      unitAction (T (-1)) * unitAction (T (Units.mk0 τ h)) := by
    rw [neg, map_mul, map_mul]
  rw [CharacterLaws.digitAction, dite_eq_right h, CharacterLaws.signProduct, letter, letter,
      dite_eq_right h, dite_eq_right h', prod, map_mul, map_mul, map_mul, ← S.sign]
  simp only [mul_assoc]
  rw [← mul_assoc (unitAction (T (Units.mk0 τ h))), quot]

omit [Fact p.Prime] in
private theorem half {n : ℕ} {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n]) :
    (2⁻¹ : ZMod (p ^ n)) = (h : ZMod (p ^ n)) := by
  have e : ((2 * h : ℤ) : ZMod (p ^ n)) = ((1 : ℤ) : ZMod (p ^ n)) :=
    (ZMod.intCast_eq_intCast_iff _ _ _).2 (by exact_mod_cast hh)
  exact ZMod.inv_eq_of_mul_eq_one _ _ _ (by exact_mod_cast e)

private theorem action_signedPair {c : ℤ} {w : ZMod (p ^ (m + 1))}
    (hc : w * 2⁻¹ = c) (τ : ι → PrimeFieldClosure p) (D : ℕ) (i : ι) :
    S.action (signedPair m c τ) D i =
      unitAction ((spectralCharacters Ω).digitAction X.twistedPair D w (τ i)) := by
  rw [S.digit, hc, Int.cast_smul_eq_zsmul]
  simp [action, signedPair]

private theorem action_flatten (l : List (BlockWord p m ι)) (D : ℕ) (i : ι) :
    S.action l.flatten D i = (l.map fun w => S.action w D i).prod := by
  induction l with
  | nil => simp [action]
  | cons w l ih =>
    rw [List.flatten_cons, List.map_cons, List.prod_cons, ← ih]
    simp [action]

theorem action_wittWord {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])
    (ξ : WittVector p (ι → PrimeFieldClosure p)) (D : ℕ) (i : ι) :
    S.action (wittWord m h ξ) D i =
      unitAction ((spectralCharacters Ω).slotAction X.twistedPair D (wittAt ξ i)) := by
  rw [wittWord, S.action_flatten, CharacterLaws.slotAction, map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg (fun f => (List.ofFn f).prod) (funext fun j => ?_)
  exact S.action_signedPair (w := (p : ZMod (p ^ (m + 1))) ^ (j : ℕ))
    (by rw [half hh]; push_cast; rfl) _ D i

/-- Normalization using perm and the signed digit calculation give the
base, integer, shift and slot laws. The product law is supplied by prod. -/
def toSymbolAction (perm : S.PermutationLaw ι) (prod : S.ProductLaw ι) : X.SymbolAction ι where
  eval := S.eval
  base D i := by simp [eval, along_zero, canonicalWord, S.orbit_nil]
  integer := S.integer perm
  shift ψ := ⟨S.action (canonicalWord (along ψ (basisVector 1))),
    fun χ => S.translate perm _ ψ χ (total_canonical _)⟩
  product := prod
  slot := by
    intro h hh ξ χ
    simpa only [S.action_wittWord hh] using
      S.translate perm (wittWord m h ξ) (wittSymbol (m + 1) h ξ) χ (total_wittWord _ _)

theorem motionBounds
    (perm : S.PermutationLaw (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p)))
    (prod : S.ProductLaw (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p)))
    (permUnit : S.PermutationLaw Unit) (prodUnit : S.ProductLaw Unit) : X.MotionBounds :=
  X.motionBoundsOfSymbols (S.toSymbolAction perm prod) (S.toSymbolAction permUnit prodUnit)

end BlockShears
end BlockLaws
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
