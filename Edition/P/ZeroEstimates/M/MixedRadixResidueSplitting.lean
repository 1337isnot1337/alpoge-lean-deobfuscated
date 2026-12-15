/- Reading edition
Decomposes coordinatewise modular tuples along mixed-radix factorizations into low,
middle, outer, and high digits, establishing bijections, kernel equalities, integer-lift
reconstruction formulas, and nondegeneracy preservation for single and indexed families.
-/

module
public import P.ZeroEstimates.C.CoordinateReductionMod
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.ZeroEstimates.M.MixedRadixArithmeticHelpers

@[expose] public section

noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory PrimeCoordinates

section Digits
variable {D : Type} [Fintype D]

def reduceCoords (targetModulus : ℕ) {q : ℕ} (x : ResidueVector D q) : ResidueVector D targetModulus := fun j => (((x j).val : ℕ) : ZMod targetModulus)

def highResidues (targetModulus v' : ℕ) {q : ℕ} (x : ResidueVector D q) : D → ZMod v' := fun j => (((x j).val / targetModulus : ℕ) : ZMod v')

def midResidues (m0 M : ℕ) {q : ℕ} (x : ResidueVector D q) : ResidueVector D M :=
  fun j => ((((x j).val % (m0 * M)) / m0 : ℕ) : ZMod M)

def outerResidues (m0 M v : ℕ) {q : ℕ} (x : ResidueVector D q) : (D → ZMod v) × ResidueVector D m0 :=
  (fun j => (((x j).val / (m0 * M) : ℕ) : ZMod v), fun j => (((x j).val : ℕ) : ZMod m0))

def lowOuterResidues (m0 M v₁ targetModulus : ℕ) {q : ℕ} (x : ResidueVector D q) : (D → ZMod v₁) × ResidueVector D m0 :=
  (fun j => ((((reduceCoords targetModulus x) j).val / (m0 * M) : ℕ) : ZMod v₁), fun j => (((x j).val : ℕ) : ZMod m0))

end Digits

section Shift
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def liftResiduePair (b : Module.Basis D ℤ O) (m0 M : ℕ) {v : ℕ} (r : (D → ZMod v) × ResidueVector D m0) : O :=
  ∑ j, ((((r.1 j).val * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

def truncRemainderOperator (b : Module.Basis D ℤ O) (m0 M v₁ : ℕ) {v : ℕ} (r : (D → ZMod v) × ResidueVector D m0) : O :=
  ∑ j, (((((r.1 j).val % v₁) * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

end Shift

namespace MixedRadixSplit

theorem bijective_low_high_split (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (targetModulus v' : ℕ) [NeZero q] [NeZero targetModulus] [NeZero v']
    (hq : q = targetModulus * v') : Function.Bijective (fun x : ResidueVector D q => (reduceCoords targetModulus x, highResidues targetModulus v' x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have hPos27 : 0 < targetModulus := Nat.pos_of_ne_zero (NeZero.ne targetModulus)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val : ℕ) : ZMod targetModulus) = (((y j).val : ℕ) : ZMod targetModulus) := congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / targetModulus : ℕ) : ZMod v') = (((y j).val / targetModulus : ℕ) : ZMod v') :=
      congrFun (congrArg Prod.snd h) j
    have e1 := mod_eq_of_zmod_natCast_eq h1
    have e2 := mod_eq_of_zmod_natCast_eq h2
    have hl : ∀ z : ZMod q, z.val < targetModulus * v' := fun z => hq ▸ ZMod.val_lt z
    rw [Nat.mod_eq_of_lt (nat_div_lt_of_lt_mul hPos27 (hl (x j))),
      Nat.mod_eq_of_lt (nat_div_lt_of_lt_mul hPos27 (hl (y j)))] at e2
    exact eq_of_mod_eq_and_div_eq e1 e2
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]

theorem bijective_mid_outer_split (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0] [NeZero M]
    [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : ResidueVector D q => (midResidues m0 M x, outerResidues m0 M v x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have hPos22 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => nat_div_lt_of_lt_mul hm0 (Nat.mod_lt a hPos22)
  have hc : ∀ z : ZMod q, z.val / (m0 * M) < v := fun z => nat_div_lt_of_lt_mul hPos22 (hq ▸ ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / (m0 * M) : ℕ) : ZMod v) = (((y j).val / (m0 * M) : ℕ) : ZMod v) :=
      congrFun (congrArg (fun p => p.2.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := mod_eq_of_zmod_natCast_eq h1
    have e2 := mod_eq_of_zmod_natCast_eq h2
    have hExpEqPow2 := mod_eq_of_zmod_natCast_eq h3
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    refine eq_of_mod_eq_and_div_eq (k := m0 * M) (eq_of_mod_eq_and_div_eq (k := m0) ?_ e1) e2
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)]
    exact hExpEqPow2
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]
    ring

theorem bijective_three_way_split (D : Type) [Fintype D] [DecidableEq D] {q targetModulus : ℕ} (m0 M v₁ v' : ℕ) [NeZero q] [NeZero targetModulus]
    [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] (hA : targetModulus = m0 * M * v₁) (hq : q = targetModulus * v') :
    Function.Bijective (fun x : ResidueVector D q => (midResidues m0 M x, lowOuterResidues m0 M v₁ targetModulus x, highResidues targetModulus v' x)) := by
  subst hA hq
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have hPos22 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hPos27 : 0 < m0 * M * v₁ := Nat.mul_pos hPos22 (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => nat_div_lt_of_lt_mul hm0 (Nat.mod_lt a hPos22)
  have hc : ∀ a : ℕ, a % (m0 * M * v₁) / (m0 * M) < v₁ := fun a => nat_div_lt_of_lt_mul hPos22 (Nat.mod_lt a hPos27)
  have ht : ∀ z : ZMod (m0 * M * v₁ * v'), z.val / (m0 * M * v₁) < v' := fun z =>
    nat_div_lt_of_lt_mul hPos27 (ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((((x j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
        (((((y j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) :=
      congrFun (congrArg (fun p => p.2.1.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.1.2) h) j
    have h4 : (((x j).val / (m0 * M * v₁) : ℕ) : ZMod v') = (((y j).val / (m0 * M * v₁) : ℕ) : ZMod v') :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := mod_eq_of_zmod_natCast_eq h1
    have e2 := mod_eq_of_zmod_natCast_eq h2
    have hExpEqPow2 := mod_eq_of_zmod_natCast_eq h3
    have hKeyEq := mod_eq_of_zmod_natCast_eq h4
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    rw [Nat.mod_eq_of_lt (ht _), Nat.mod_eq_of_lt (ht _)] at hKeyEq
    have hm0DvdProd : m0 ∣ m0 * M := Nat.dvd_mul_right m0 M
    have hProdDvd : m0 * M ∣ m0 * M * v₁ := Nat.dvd_mul_right (m0 * M) v₁
    have hModEqM : (x j).val % (m0 * M) = (y j).val % (m0 * M) := by
      refine eq_of_mod_eq_and_div_eq (k := m0) ?_ e1
      rw [Nat.mod_mod_of_dvd _ hm0DvdProd, Nat.mod_mod_of_dvd _ hm0DvdProd]
      exact hExpEqPow2
    have hModEqV : (x j).val % (m0 * M * v₁) = (y j).val % (m0 * M * v₁) := by
      refine eq_of_mod_eq_and_div_eq (k := m0 * M) ?_ e2
      rw [Nat.mod_mod_of_dvd _ hProdDvd, Nat.mod_mod_of_dvd _ hProdDvd]
      exact hModEqM
    exact eq_of_mod_eq_and_div_eq hModEqV hKeyEq
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
    ring

end MixedRadixSplit

section Laws
variable {D : Type} [Fintype D] [DecidableEq D] {m0 M v₁ v' targetModulus q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁]
  [NeZero v'] [NeZero targetModulus] [NeZero q]

theorem ker_outer_eq_ker_lowOuter_high (hA : targetModulus = m0 * M * v₁) (hq : q = targetModulus * v') :
    Setoid.ker (outerResidues m0 M (v₁ * v') : ResidueVector D q → _) =
      Setoid.ker (fun x : ResidueVector D q => (lowOuterResidues m0 M v₁ targetModulus x, highResidues targetModulus v' x)) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have hPos22 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hPos27 : 0 < m0 * M * v₁ := Nat.mul_pos hPos22 (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have key : ∀ a b : ℕ, a < m0 * M * v₁ * v' → b < m0 * M * v₁ * v' →
      ((((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v'))) ↔
      (((((a : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
          (((b : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁)) ∧
        (((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')))) := by
    intro a b ha hb
    have hu : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) < v₁ * v' := fun c hc =>
      MixedRadixSplit.nat_div_lt_of_lt_mul hPos22 (lt_of_lt_of_eq hc (by ring))
    have ht : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) / v₁ < v' := fun c hc => by
      rw [Nat.div_div_eq_div_mul]
      exact MixedRadixSplit.nat_div_lt_of_lt_mul hPos27 hc
    simp only [ZMod.natCast_eq_natCast_iff', ZMod.val_natCast]
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.mod_mod, Nat.mod_mod,
      ← Nat.div_div_eq_div_mul a (m0 * M) v₁, ← Nat.div_div_eq_div_mul b (m0 * M) v₁,
      Nat.mod_eq_of_lt (hu a ha), Nat.mod_eq_of_lt (hu b hb), Nat.mod_eq_of_lt (ht a ha),
      Nat.mod_eq_of_lt (ht b hb)]
    exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => MixedRadixSplit.eq_of_mod_eq_and_div_eq h.1 h.2⟩
  have hValLt : ∀ z : ZMod (m0 * M * v₁ * v'), z.val < m0 * M * v₁ * v' := fun z => ZMod.val_lt z
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  constructor
  · intro h
    exact Prod.ext
      (Prod.ext (funext fun j => ((key _ _ (hValLt (x j)) (hValLt (y j))).1 (congrFun (congrArg Prod.fst h) j)).1)
        (funext fun j => congrFun (congrArg Prod.snd h) j))
      (funext fun j => ((key _ _ (hValLt (x j)) (hValLt (y j))).1 (congrFun (congrArg Prod.fst h) j)).2)
  · intro h
    exact Prod.ext (funext fun j => (key _ _ (hValLt (x j)) (hValLt (y j))).2
        ⟨congrFun (congrArg (fun p => p.1.1) h) j, congrFun (congrArg Prod.snd h) j⟩)
      (funext fun j => congrFun (congrArg (fun p => p.1.2) h) j)

theorem nondegenerate_low_high_pair (hA : targetModulus = m0 * M * v₁) (hq : q = targetModulus * v') {X : SampleDomain → ResidueVector D q} (hX : Uniform2 X) :
    Uniform2 (pair2 (fun ω => reduceCoords targetModulus (X ω)) (fun ω => highResidues targetModulus v' (X ω))) := by
  exact MixedRadixSplit.nondegenerate_comp_bijective2 hX (MixedRadixSplit.bijective_low_high_split D targetModulus v' hq)

theorem nondegenerate_mid_outer_pair (hA : targetModulus = m0 * M * v₁) (hq : q = targetModulus * v') {X : SampleDomain → ResidueVector D q} (hX : Uniform2 X) :
    Uniform2 (pair2 (fun ω => midResidues m0 M (X ω)) (fun ω => outerResidues m0 M (v₁ * v') (X ω))) := by
  exact MixedRadixSplit.nondegenerate_comp_bijective2 hX (MixedRadixSplit.bijective_mid_outer_split D m0 M (v₁ * v') (by rw [hq, hA]; ring))

theorem nondegenerate_mid_lowOuter_pair (hA : targetModulus = m0 * M * v₁) (hq : q = targetModulus * v') {X : SampleDomain → ResidueVector D q} (hX : Uniform2 X) :
    Uniform2 (pair2 (fun ω => midResidues m0 M (X ω)) (fun ω => lowOuterResidues m0 M v₁ targetModulus (X ω))) := by
  have h3 := MixedRadixSplit.nondegenerate_comp_bijective2 hX (MixedRadixSplit.bijective_three_way_split D m0 M v₁ v' hA hq)
  exact Locality.nondegenerate_fst_of_pair (MixedRadixSplit.nondegenerate_comp_bijective2 h3 (Equiv.prodAssoc _ _ _).symm.bijective)

theorem nondegenerate_three_way_split (hA : targetModulus = m0 * M * v₁) (hq : q = targetModulus * v') {X : SampleDomain → ResidueVector D q} (hX : Uniform2 X) :
    Uniform2 (fun ω => (midResidues m0 M (X ω), lowOuterResidues m0 M v₁ targetModulus (X ω), highResidues targetModulus v' (X ω))) := by
  exact MixedRadixSplit.nondegenerate_comp_bijective2 hX (MixedRadixSplit.bijective_three_way_split D m0 M v₁ v' hA hq)

variable {O : Type} [CommRing O]

theorem integerLift_eq_mid_add_outer (hA : targetModulus = m0 * M * v₁) (hq : q = targetModulus * v') (b : Module.Basis D ℤ O) (x : ResidueVector D q) :
    lift2 b x = (m0 : O) * lift2 b (midResidues m0 M x) + liftResiduePair b m0 M (outerResidues m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have hPos22 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold lift2 liftResiduePair
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (x j).val = m0 * (midResidues m0 M x j).val +
      (((outerResidues m0 M (v₁ * v') x).1 j).val * (m0 * M) + ((outerResidues m0 M (v₁ * v') x).2 j).val) := by
    simp only [midResidues, outerResidues, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (MixedRadixSplit.nat_div_lt_of_lt_mul hm0 (Nat.mod_lt _ hPos22)),
      Nat.mod_eq_of_lt (MixedRadixSplit.nat_div_lt_of_lt_mul hPos22 (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact MixedRadixSplit.nat_eq_mixed_radix_split m0 M _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem integerLift_low_eq_mid_add_trunc (hA : targetModulus = m0 * M * v₁) (hq : q = targetModulus * v') (b : Module.Basis D ℤ O) (x : ResidueVector D q) :
    lift2 b (reduceCoords targetModulus x) = (m0 : O) * lift2 b (midResidues m0 M x) + truncRemainderOperator b m0 M v₁ (outerResidues m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have hPos22 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold lift2 truncRemainderOperator
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (reduceCoords (m0 * M * v₁) x j).val = m0 * (midResidues m0 M x j).val +
      (((outerResidues m0 M (v₁ * v') x).1 j).val % v₁ * (m0 * M) + ((outerResidues m0 M (v₁ * v') x).2 j).val) := by
    simp only [reduceCoords, midResidues, outerResidues, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (MixedRadixSplit.nat_div_lt_of_lt_mul hm0 (Nat.mod_lt _ hPos22)),
      Nat.mod_eq_of_lt (MixedRadixSplit.nat_div_lt_of_lt_mul hPos22 (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact MixedRadixSplit.mod_mul_eq_mixed_radix_split m0 M v₁ _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem integerLift_low_eq_mid_add_lowOuter (hA : targetModulus = m0 * M * v₁) (hq : q = targetModulus * v') (b : Module.Basis D ℤ O) (x : ResidueVector D q) :
    lift2 b (reduceCoords targetModulus x) = (m0 : O) * lift2 b (midResidues m0 M x) + liftResiduePair b m0 M (lowOuterResidues m0 M v₁ targetModulus x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have hPos22 : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hPos27 : 0 < m0 * M * v₁ := Nat.mul_pos hPos22 (Nat.pos_of_ne_zero (NeZero.ne v₁))
  unfold lift2 liftResiduePair
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (reduceCoords (m0 * M * v₁) x j).val = m0 * (midResidues m0 M x j).val +
      (((lowOuterResidues m0 M v₁ (m0 * M * v₁) x).1 j).val * (m0 * M) + ((lowOuterResidues m0 M v₁ (m0 * M * v₁) x).2 j).val) := by
    simp only [reduceCoords, midResidues, lowOuterResidues, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (MixedRadixSplit.nat_div_lt_of_lt_mul hm0 (Nat.mod_lt _ hPos22)),
      Nat.mod_eq_of_lt (MixedRadixSplit.nat_div_lt_of_lt_mul hPos22 (Nat.mod_lt _ hPos27))]
    have h := MixedRadixSplit.nat_eq_mixed_radix_split m0 M ((x j).val % (m0 * M * v₁))
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right (m0 * M) v₁),
      Nat.mod_mod_of_dvd _ ((Nat.dvd_mul_right m0 M).mul_right v₁)] at h
    exact h
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

end Laws

section Quotient2
variable {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι] {m0 v₁ q : ℕ}
  {M v' targetModulus : ι → ℕ} [NeZero m0] [∀ k, NeZero (M k)] [NeZero v₁] [∀ k, NeZero (v' k)] [∀ k, NeZero (targetModulus k)]
  [NeZero q]

theorem nondegenerate_pi_low_high_split (hA : ∀ k, targetModulus k = m0 * M k * v₁) (hq : ∀ k, q = targetModulus k * v' k) {X : ι → SampleDomain → ResidueVector D q}
    (hX : Uniform2 (fun ω k => X k ω)) :
    Uniform2 (fun ω (k : ι) => ((reduceCoords (targetModulus k) (X k ω), highResidues (targetModulus k) (v' k) (X k ω)) :
      ResidueVector D (targetModulus k) × (D → ZMod (v' k)))) := by
  exact MixedRadixSplit.nondegenerate_comp_bijective2 hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (MixedRadixSplit.bijective_low_high_split D (targetModulus k) (v' k) (hq k))).bijective

theorem nondegenerate_pi_mid_outer_split (hA : ∀ k, targetModulus k = m0 * M k * v₁) (hq : ∀ k, q = targetModulus k * v' k) {X : ι → SampleDomain → ResidueVector D q}
    (hX : Uniform2 (fun ω k => X k ω)) :
    Uniform2 (fun ω (k : ι) => ((midResidues m0 (M k) (X k ω), outerResidues m0 (M k) (v₁ * v' k) (X k ω)) :
      ResidueVector D (M k) × ((D → ZMod (v₁ * v' k)) × ResidueVector D m0))) := by
  exact MixedRadixSplit.nondegenerate_comp_bijective2 hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (MixedRadixSplit.bijective_mid_outer_split D m0 (M k) (v₁ * v' k) (by rw [hq k, hA k]; ring))).bijective

end Quotient2

end ZeroEstimates.Field
