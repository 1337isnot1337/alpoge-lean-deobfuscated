/- Reading edition
Constructs a balanced rejection-style map from ZMod M to ZMod M0 via fiber equivalences
and proves that uniform box lifts can be coupled to a smaller modulus with bounded
disagreement probability.
-/

module
public import P.ZeroEstimates.C.CoordinateReductionMod

@[expose] public section

noncomputable section
open scoped NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

namespace BoxShrinkCoupling

def one2 {M : ℕ} (M₀ : ℕ) (p : ZMod M × ZMod M₀) : ZMod M₀ :=
  if p.1.val < M₀ then (p.1.val : ZMod M₀) else p.2

def map {D : Type} {M : ℕ} (M₀ : ℕ) (p : ResidueVector D M × ResidueVector D M₀) : ResidueVector D M₀ :=
  fun j => one2 M₀ (p.1 j, p.2 j)

def fiberEquivZMod {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (c : ZMod M₀) :
    {p : ZMod M × ZMod M₀ // one2 M₀ p = c} ≃ ZMod M where
  toFun p := if p.1.1.val < M₀ then (p.1.2.val : ZMod M) else p.1.1
  invFun z := if hz : z.val < M₀ then
      ⟨((c.val : ZMod M), (z.val : ZMod M₀)), by
        have hc : (c.val : ZMod M).val = c.val := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
        simp only [one2, hc, ZMod.val_lt c, if_true, ZMod.natCast_zmod_val]⟩
    else ⟨(z, c), by simp only [one2, hz, if_false]⟩
  left_inv p := by
    rcases p with ⟨⟨x, y⟩, hp⟩
    simp only [one2] at hp
    by_cases hx : x.val < M₀
    · rw [if_pos hx] at hp
      have hy : (y.val : ZMod M).val = y.val := ZMod.val_cast_of_lt ((ZMod.val_lt y).trans_le h)
      have hcx : c.val = x.val := by rw [← hp, ZMod.val_cast_of_lt hx]
      simp only [hx, if_true, hy, ZMod.val_lt y, dif_pos, hcx, ZMod.natCast_zmod_val]
    · rw [if_neg hx] at hp
      simp only [hx, if_false, dif_neg, not_false_eq_true, hp]
  right_inv z := by
    by_cases hz : z.val < M₀
    · have hc : (c.val : ZMod M).val = c.val := ZMod.val_cast_of_lt ((ZMod.val_lt c).trans_le h)
      have hz' : ((z.val : ZMod M₀)).val = z.val := ZMod.val_cast_of_lt hz
      simp only [hz, dif_pos, hc, ZMod.val_lt c, if_true, hz', ZMod.natCast_zmod_val]
    · simp only [hz, dif_neg, not_false_eq_true, if_false]

def mapFiberEquiv {D : Type} {M M₀ : ℕ} (c : ResidueVector D M₀) :
    {p : ResidueVector D M × ResidueVector D M₀ // map M₀ p = c} ≃ ∀ j, {p : ZMod M × ZMod M₀ // one2 M₀ p = c j} where
  toFun p j := ⟨(p.1.1 j, p.1.2 j), congrFun p.2 j⟩
  invFun f := ⟨(fun j => (f j).1.1, fun j => (f j).1.2), funext fun j => (f j).2⟩
  left_inv p := rfl
  right_inv f := rfl

theorem isBalancedMap_map {D : Type} [Fintype D] [DecidableEq D] {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) :
    isBalancedMap (map (D := D) (M := M) M₀) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (mapFiberEquiv c), Fintype.card_pi,
    Finset.prod_congr rfl fun j _ => Fintype.card_congr (fiberEquivZMod h (c j))]
  simp [Fintype.card_prod, Fintype.card_fun, ZMod.card, Finset.prod_const]

theorem card_filter_val_ge {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) :
    (Finset.univ.filter fun z : ZMod M => M₀ ≤ z.val).card = M - M₀ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  have h1 : (Finset.univ.filter fun z : Fin (n + 1) => (z : ℕ) < M₀).card = M₀ := by
    rw [Fin.card_filter_val_lt]
    omega
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + 1))))
    (fun z : Fin (n + 1) => (z : ℕ) < M₀)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at h2
  show (Finset.univ.filter fun z : Fin (n + 1) => M₀ ≤ (z : ℕ)).card = _
  omega

theorem card_filter_val_ge_decidable {M M₀ : ℕ} [NeZero M] (h : M₀ ≤ M) [DecidablePred fun z : ZMod M => M₀ ≤ z.val] :
    (Finset.univ.filter fun z : ZMod M => M₀ ≤ z.val).card = M - M₀ := by
  convert card_filter_val_ge h

end BoxShrinkCoupling

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

theorem exists_box_shrink_coupling (b : Module.Basis D ℤ (𝓞 L)) {M M₀ : ℕ} [NeZero M] [NeZero M₀] (h : M₀ ≤ M) (X : SampleDomain → ResidueVector D M)
    (hX : Uniform2 X) :
    ∃ X' : SampleDomain → ResidueVector D M₀, Uniform2 X' ∧
      prob (fun o => lift2 b (X o) ≠ lift2 b (X' o)) ≤ (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
  classical
  obtain ⟨Y, hY, hYX⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep (ResidueVector D M₀) hX.1
  have hP : Uniform2 (pair2 X Y) := AuxiliaryTheory.PrimeCoordinates.nondegenerate_pair_iff.2 ⟨hX, hY, hYX.symm⟩
  have hU : Uniform2 (fun o => BoxShrinkCoupling.map M₀ (X o, Y o)) := Uniform2.comp hP (BoxShrinkCoupling.isBalancedMap_map h)
  refine ⟨fun o => BoxShrinkCoupling.map M₀ (X o, Y o), hU, ?_⟩
  have hsub : ∀ o, lift2 b (X o) ≠ lift2 b (BoxShrinkCoupling.map M₀ (X o, Y o)) → ∃ j ∈ (Finset.univ : Finset D),
      M₀ ≤ (X o j).val := by
    intro o hO
    by_contra imported_bound_spec
    push_neg at imported_bound_spec
    apply hO
    unfold ZeroEstimates.Field.lift2
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := imported_bound_spec j (Finset.mem_univ j)
    simp only [BoxShrinkCoupling.map, BoxShrinkCoupling.one2, if_pos hj, ZMod.val_cast_of_lt hj]
  have hCoordTailMeasure : ∀ j, prob (fun o => M₀ ≤ (X o j).val) = ((M : ℝ) - M₀) / M := by
    intro j
    have hCoordNondegenerate : Uniform2 (fun o => X o j) :=
      Uniform2.comp hX (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : D => ZMod M) j) fun z => ⟨fun _ => z, rfl⟩)
    rw [AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_eq_average_indicator hCoordNondegenerate (fun z : ZMod M => M₀ ≤ z.val), Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, ZMod.card]
    congr 1
    have hs : (∑ i : ZMod M, if M₀ ≤ i.val then (1 : ℝ) else 0) = (M : ℝ) - M₀ := by
      rw [Finset.sum_boole, BoxShrinkCoupling.card_filter_val_ge_decidable h, Nat.cast_sub h]
    convert hs
  calc prob (fun o => lift2 b (X o) ≠ lift2 b (BoxShrinkCoupling.map M₀ (X o, Y o)))
      ≤ prob (fun o => ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X o j).val) := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono hsub
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), prob (fun o => M₀ ≤ (X o j).val) := by
        unfold AuxiliaryTheory.PrimeCoordinates.prob
        have hExistsCoordSetEq : {ω : SampleDomain | ∃ j ∈ (Finset.univ : Finset D), M₀ ≤ (X ω j).val} =
            ⋃ j ∈ (Finset.univ : Finset D), {ω | M₀ ≤ (X ω j).val} := by
          ext ω
          simp
        rw [hExistsCoordSetEq]
        exact MeasureTheory.measureReal_biUnion_finset_le _ _
    _ = (Fintype.card D : ℝ) * ((M : ℝ) - M₀) / M := by
        simp only [hCoordTailMeasure, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ZeroEstimates.Field.Quantitative2
