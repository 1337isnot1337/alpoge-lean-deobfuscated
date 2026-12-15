/- Reading edition
Defines grid-coset encoding, exact division, and quotient recovery for integral-basis
lifts modulo an ideal, proving coordinate bounds and exact reconstruction of reduced
elements from cell labels and quotients.
-/

module
public import P.ZeroEstimates.G.GridCosetLabelDecodingBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace ZeroEstimates.Field
namespace GridCosetCoding

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D]

def residueAndCellCode (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q : ℕ} (x : ResidueVector D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (lift2 b x), coordinateQuotient2 Ω x)

def exactDiv (π u : 𝓞 L) : 𝓞 L := if h : ∃ w, u = π * w then h.choose else 0

def scaledGridPoint (b : Module.Basis D ℤ (𝓞 L)) (Ω : ℕ) (u : D → ℕ) : 𝓞 L :=
  b.equivFun.symm fun j => ((Ω * u j : ℕ) : ℤ)

def gridCorner (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ)
    (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : 𝓞 L :=
  scaledGridPoint b Ω r.2 + rep (r.1 - Ideal.Quotient.mk 𝔫 (scaledGridPoint b Ω r.2))

def toNatGridPair {𝔫 : Ideal (𝓞 L)} (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (l.2, fun j => (l.1 j).toNat)

def toIntGridPair {𝔫 : Ideal (𝓞 L)} (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j => (r.2 j : ℤ), r.1)

def recoverQuotient (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (rep : 𝓞 L ⧸ 𝔫 → 𝓞 L) (Ω : ℕ) (π : 𝓞 L) {q : ℕ}
    (x : ResidueVector D q) : 𝓞 L :=
  exactDiv π (lift2 b x - gridCorner b 𝔫 rep Ω (residueAndCellCode b 𝔫 Ω x))

namespace QuotientRecovery

theorem exactDiv_mul_left {π : 𝓞 L} (hπ : π ≠ 0) (w : 𝓞 L) : exactDiv π (π * w) = w := by
  have h : ∃ w', π * w = π * w' := ⟨w, rfl⟩
  unfold exactDiv
  rw [dif_pos h]
  exact (mul_left_cancel₀ hπ h.choose_spec).symm

theorem basis_repr_equivFun_symm (b : Module.Basis D ℤ (𝓞 L)) (f : D → ℤ) (j : D) :
    b.repr (b.equivFun.symm f) j = f j := by
  have h := congrFun (b.equivFun.apply_symm_apply f) j
  rwa [Module.Basis.equivFun_apply] at h

theorem integerLift_coordReduce_of_bounds {modulus8 : ℕ} [NeZero modulus8] (b : Module.Basis D ℤ (𝓞 L)) (v : 𝓞 L)
    (hWitness : ∀ j, 0 ≤ b.repr v j ∧ b.repr v j < modulus8) : lift2 b (coordReduce b modulus8 v) = v := by
  apply b.ext_elem
  intro j
  rw [repr_integerLift]
  show (((b.repr v j : ℤ) : ZMod modulus8).val : ℤ) = b.repr v j
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (hWitness j).1 (hWitness j).2

theorem gridCorner_repr_bounds (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} {t : ℕ}
    (hRepBound : ∀ r, maxCoordAbs b (rep r) ≤ t) (Ω : ℕ) (r : (𝓞 L ⧸ 𝔫) × (D → ℕ)) (j : D) :
    (Ω : ℤ) * r.2 j - t ≤ b.repr (gridCorner b 𝔫 rep Ω r) j ∧
      b.repr (gridCorner b 𝔫 rep Ω r) j ≤ (Ω : ℤ) * r.2 j + t := by
  have hc : b.repr (gridCorner b 𝔫 rep Ω r) j = (Ω : ℤ) * r.2 j +
      b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (scaledGridPoint b Ω r.2))) j := by
    unfold gridCorner
    simp only [map_add, Finsupp.add_apply]
    congr 1
    unfold scaledGridPoint
    rw [basis_repr_equivFun_symm]
    exact Nat.cast_mul _ _
  have hn : (b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (scaledGridPoint b Ω r.2))) j).natAbs ≤ t :=
    (Finset.le_sup (f := fun i => (b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (scaledGridPoint b Ω r.2))) i).natAbs)
      (Finset.mem_univ j)).trans (hRepBound _)
  have ha := abs_le.mp (show |b.repr (rep (r.1 - Ideal.Quotient.mk 𝔫 (scaledGridPoint b Ω r.2))) j| ≤ (t : ℤ) by
    rw [Int.abs_eq_natAbs]; exact_mod_cast hn)
  rw [hc]
  constructor <;> linarith [ha.1, ha.2]

end QuotientRecovery

theorem grid_coset_encoding_recovery (b : Module.Basis D ℤ (𝓞 L)) {π : 𝓞 L} (hπ : π ≠ 0) {𝔫 : Ideal (𝓞 L)}
    (hCongruence : 𝔫 ≤ Ideal.span {π}) {rep : 𝓞 L ⧸ 𝔫 → 𝓞 L} (hrep : ∀ r, Ideal.Quotient.mk 𝔫 (rep r) = r) {t : ℕ}
    (hRepBound : ∀ r, maxCoordAbs b (rep r) ≤ t) {Ω : ℕ} (hPos22 : 1 ≤ Ω) {q modulus8 : ℕ} [NeZero q] [NeZero modulus8]
    (x : ResidueVector D q) (y : ResidueVector D modulus8) (hw : lift2 b (x - coordReduce b q (π * lift2 b y)) = liftDiff b π x y) :
    toIntGridPair (residueAndCellCode b 𝔫 Ω (x - coordReduce b q (π * lift2 b y))) = cellAndResidue b π 𝔫 Ω x y ∧
      toNatGridPair (cellAndResidue b π 𝔫 Ω x y) = residueAndCellCode b 𝔫 Ω (x - coordReduce b q (π * lift2 b y)) ∧
      y + coordReduce b modulus8 (recoverQuotient b 𝔫 rep Ω π (x - coordReduce b q (π * lift2 b y))) =
        coordReduce b modulus8 (exactDiv π (lift2 b x - gridCorner b 𝔫 rep Ω (toNatGridPair (cellAndResidue b π 𝔫 Ω x y)))) ∧
      (IsDecodableLabel b π 𝔫 Ω modulus8 t x (cellAndResidue b π 𝔫 Ω x y) →
        coordReduce b q (gridCorner b 𝔫 rep Ω (toNatGridPair (cellAndResidue b π 𝔫 Ω x y)) +
          π * lift2 b (coordReduce b modulus8 (exactDiv π (lift2 b x - gridCorner b 𝔫 rep Ω (toNatGridPair (cellAndResidue b π 𝔫 Ω x y)))))) = x) := by
  set X := x - coordReduce b q (π * lift2 b y)
  have hLiftEq : lift2 b X = liftDiff b π x y := hw
  have hReprCoords : ∀ j, b.repr (liftDiff b π x y) j = ((X j).val : ℤ) := fun j => by rw [← hLiftEq, repr_integerLift]
  have h1 : toIntGridPair (residueAndCellCode b 𝔫 Ω X) = cellAndResidue b π 𝔫 Ω x y := by
    refine Prod.ext ?_ ?_
    · funext j
      show (((X j).val / Ω : ℕ) : ℤ) = b.repr (liftDiff b π x y) j / Ω
      rw [hReprCoords j]
      norm_cast
    · show Ideal.Quotient.mk 𝔫 (lift2 b X) = Ideal.Quotient.mk 𝔫 (liftDiff b π x y)
      rw [hLiftEq]
  have h2 : toNatGridPair (cellAndResidue b π 𝔫 Ω x y) = residueAndCellCode b 𝔫 Ω X := by
    rw [← h1]
    exact Prod.ext rfl (funext fun j => Int.toNat_natCast _)
  have hQuotEq : Ideal.Quotient.mk 𝔫 (gridCorner b 𝔫 rep Ω (residueAndCellCode b 𝔫 Ω X)) = Ideal.Quotient.mk 𝔫 (lift2 b X) := by
    simp only [gridCorner, residueAndCellCode, map_add, hrep]
    abel
  have hdvd : lift2 b X - gridCorner b 𝔫 rep Ω (residueAndCellCode b 𝔫 Ω X) ∈ Ideal.span {π} :=
    hCongruence (Ideal.Quotient.eq.mp hQuotEq.symm)
  obtain ⟨w, hw'⟩ := Ideal.mem_span_singleton.mp hdvd
  have hT : recoverQuotient b 𝔫 rep Ω π X = w := by
    show exactDiv π (lift2 b X - gridCorner b 𝔫 rep Ω (residueAndCellCode b 𝔫 Ω X)) = w
    rw [hw', QuotientRecovery.exactDiv_mul_left hπ]
  have hx : lift2 b x - gridCorner b 𝔫 rep Ω (residueAndCellCode b 𝔫 Ω X) = π * (w + lift2 b y) := by
    rw [mul_add, ← hw', hLiftEq]
    simp only [liftDiff]
    ring
  have hx' : gridCorner b 𝔫 rep Ω (residueAndCellCode b 𝔫 Ω X) + π * (w + lift2 b y) = lift2 b x := by
    rw [← hx]
    ring
  have hD : exactDiv π (lift2 b x - gridCorner b 𝔫 rep Ω (residueAndCellCode b 𝔫 Ω X)) = w + lift2 b y := by
    rw [hx, QuotientRecovery.exactDiv_mul_left hπ]
  have hcell : ∀ j, (Ω : ℤ) * (cellAndResidue b π 𝔫 Ω x y).1 j - t ≤ b.repr (gridCorner b 𝔫 rep Ω (residueAndCellCode b 𝔫 Ω X)) j ∧
      b.repr (gridCorner b 𝔫 rep Ω (residueAndCellCode b 𝔫 Ω X)) j < (Ω : ℤ) * (cellAndResidue b π 𝔫 Ω x y).1 j + Ω + t := by
    intro j
    have hl : (cellAndResidue b π 𝔫 Ω x y).1 j = (((residueAndCellCode b 𝔫 Ω X).2 j : ℕ) : ℤ) := by
      show b.repr (liftDiff b π x y) j / Ω = (((X j).val / Ω : ℕ) : ℤ)
      rw [hReprCoords j]
      norm_cast
    have hn := QuotientRecovery.gridCorner_repr_bounds b 𝔫 hRepBound Ω (residueAndCellCode b 𝔫 Ω X) j
    have hOneLeOmega : (1 : ℤ) ≤ Ω := by exact_mod_cast hPos22
    rw [hl]
    constructor <;> linarith [hn.1, hn.2]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h2, hT, hD, coordReduce_add, coordReduce_integerLift, add_comm]
  · intro hg
    have hmem := hg.2 _ _ hcell hx
    rw [h2, hD, QuotientRecovery.integerLift_coordReduce_of_bounds b _ hmem, hx', coordReduce_integerLift]

end GridCosetCoding
end ZeroEstimates.Field
