/- Reading edition
Splits residues modulo q into a residue modulo m and a quotient digit, using balanced
counting to build uniform independent digit pairs whose integer recombination differs from
the original with probability at most m divided by q.
-/

module
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Split
variable {q m : ℕ} [NeZero q] [NeZero m]

private def splitResidueWithFallback (p : ZMod q × (ZMod m × Fin (q / m))) : ZMod m × Fin (q / m) :=
  if h : p.1.val < q / m * m then
    ((p.1.val : ZMod m), ⟨p.1.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩)
  else p.2

private def encodeResidueQuotient (c : ZMod m × Fin (q / m)) : ZMod q := ((c.1.val + m * c.2.val : ℕ) : ZMod q)

omit [NeZero q] in
private theorem encoded_value_lt_complete_block_bound (c : ZMod m × Fin (q / m)) : c.1.val + m * c.2.val < q / m * m := by
  have h1 := ZMod.val_lt c.1
  have h2 := c.2.isLt
  calc c.1.val + m * c.2.val < m * (c.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (q / m) := Nat.mul_le_mul_left _ h2
    _ = q / m * m := Nat.mul_comm _ _

omit [NeZero q] in
private theorem val_encode_residue_quotient (c : ZMod m × Fin (q / m)) : (encodeResidueQuotient c : ZMod q).val = c.1.val + m * c.2.val := by
  unfold encodeResidueQuotient
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((encoded_value_lt_complete_block_bound c).trans_le (Nat.div_mul_le_self q m))]

private theorem split_eq_iff_eq_encode {x : ZMod q} (h : x.val < q / m * m) (c : ZMod m × Fin (q / m)) :
    (((x.val : ZMod m), (⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩ : Fin (q / m))) = c) ↔
      x = encodeResidueQuotient c := by
  have hm := NeZero.pos m
  have hc1 := ZMod.val_lt c.1
  constructor
  · intro he
    have e1 : x.val % m = c.1.val := by
      have := congrArg (fun p : ZMod m × Fin (q / m) => p.1.val) he
      dsimp only at this
      rw [ZMod.val_natCast] at this
      exact this
    have e2 : x.val / m = c.2.val := by rw [← he]
    apply ZMod.val_injective
    rw [val_encode_residue_quotient, ← e1, ← e2, Nat.mod_add_div]
  · rintro rfl
    have hCoordAux := val_encode_residue_quotient (q := q) c
    have e1 : (c.1.val + m * c.2.val) % m = c.1.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
    have e2 : (c.1.val + m * c.2.val) / m = c.2.val := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hc1, zero_add]
    ext
    · apply ZMod.val_injective
      simp only [hCoordAux, ZMod.val_natCast, e1]
    · simp only [hCoordAux, e2]

omit [NeZero m] in
private theorem card_complete_residue_blocks : Fintype.card {x : ZMod q // x.val < q / m * m} = q / m * m := by
  have hle : q / m * m ≤ q := Nat.div_mul_le_self q m
  let e : {x : ZMod q // x.val < q / m * m} ≃ Fin (q / m * m) :=
    { toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun i => ⟨(i.val : ZMod q), by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]; exact i.isLt⟩
      left_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.1)
      right_inv := fun i => Fin.ext (by simp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

omit [NeZero m] in
private theorem card_incomplete_residue_block : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / m * m).card = q - q / m * m := by
  have h := Fintype.card_subtype_compl (fun x : ZMod q => x.val < q / m * m)
  rw [card_complete_residue_blocks, ZMod.card] at h
  rw [← h, Fintype.card_subtype]

private theorem card_split_residue_fiber (c : ZMod m × Fin (q / m)) : Fintype.card {p // splitResidueWithFallback p = c} = q := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hT : ∀ x : ZMod q, (∑ u : ZMod m × Fin (q / m), if splitResidueWithFallback (x, u) = c then 1 else 0) =
      (if x = encodeResidueQuotient c then q / m * m else 0) + (if ¬ x.val < q / m * m then 1 else 0) := by
    intro x
    by_cases h : x.val < q / m * m
    · have hx : ∀ u : ZMod m × Fin (q / m), splitResidueWithFallback (x, u) = ((x.val : ZMod m), ⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩) :=
        fun u => by simp [splitResidueWithFallback, h]
      simp only [hx, split_eq_iff_eq_encode h, h, not_true_eq_false, ite_false, add_zero]
      split_ifs
      · simp [Finset.card_univ, ZMod.card, Nat.mul_comm]
      · simp
    · have hXNeImage : x ≠ encodeResidueQuotient c := by
        rintro rfl; exact h (by rw [val_encode_residue_quotient]; exact encoded_value_lt_complete_block_bound c)
      have hx : ∀ u : ZMod m × Fin (q / m), splitResidueWithFallback (x, u) = u := fun u => by simp [splitResidueWithFallback, h]
      simp [hx, hXNeImage, h]
  rw [Finset.sum_congr rfl fun x _ => hT x, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true, Finset.sum_boole, card_incomplete_residue_block, Nat.cast_id]
  have := Nat.div_mul_le_self q m
  omega

end Split

private def splitResiduesWithFallback {q : σ → ℕ} {m : ℕ} [NeZero m]
    (p : ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) : (α : σ) → ZMod m × Fin (q α / m) :=
  fun α => splitResidueWithFallback (p.1 α, p.2 α)

private theorem balanced_split_residues_with_fallback {q : σ → ℕ} [∀ α, NeZero (q α)] {m : ℕ} [NeZero m] :
    isBalancedMap (splitResiduesWithFallback (q := q) (m := m)) := by
  intro c
  let e : {p // splitResiduesWithFallback (q := q) (m := m) p = c} ≃
      ((α : σ) → {r : ZMod (q α) × (ZMod m × Fin (q α / m)) // splitResidueWithFallback r = c α}) :=
    { toFun := fun p α => ⟨(p.1.1 α, p.1.2 α), congrFun p.2 α⟩
      invFun := fun r => ⟨(fun α => (r α).1.1, fun α => (r α).1.2), funext fun α => (r α).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, card_split_residue_fiber, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin]


theorem exists_independent_residue_decoder {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → SampleDomain → ZMod (q α)}
    (hX : Uniform2 fun o α => X α o) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {m : ℕ}
    [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ (E : σ → SampleDomain → ZMod m) (Q : (α : σ) → SampleDomain → Fin (q α / m)),
      Uniform2 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, prob (fun o => lift2 (X α) o ≠ lift2 (E α) o + (m : ℤ) * ((Q α o : ℕ) : ℤ)) ≤ (m : ℝ) / q α := by
  classical
  obtain ⟨hNondeg29, hIX⟩ := hX.1
  obtain ⟨supportZ, hIZ⟩ := hDataZ
  have hk : ∀ α, 0 < q α / m := fun α => Nat.div_pos (hm α) (NeZero.pos m)
  have : Nonempty ((α : σ) → ZMod m × Fin (q α / m)) := ⟨fun α => (0, ⟨0, hk α⟩)⟩
  obtain ⟨U, J, hUnionDisjointJ, hU, hUSpanLe⟩ := exists_disjoint_uniform_copy ((α : σ) → ZMod m × Fin (q α / m)) (hNondeg29 ∪ supportZ)
  have hIU := Locality.dependsOn_of_copySupport_is hUSpanLe
  have hXIndepU : Indep (fun o α => X α o) U :=
    indep_of_disjoint_supports hIX hIU (Finset.disjoint_of_subset_left Finset.subset_union_left hUnionDisjointJ)
  have hUIndepXZ : Indep U (pair2 (fun o α => X α o) Z) :=
    indep_of_disjoint_supports hIU (Locality.pair_dependsOn_support hIX hIZ) hUnionDisjointJ.symm
  have hUXIndepZ : Indep (pair2 U (fun o α => X α o)) Z := (Indep.box_assoc2 hUIndepXZ hXZ).1
  have hF : Uniform2 (splitResiduesWithFallback ∘ pair2 (fun o α => X α o) U) := (nondegenerate_pair_iff.2 ⟨hX, hU, hXIndepU⟩).comp balanced_split_residues_with_fallback
  refine ⟨fun α o => (splitResiduesWithFallback ((fun α => X α o), U o) α).1, fun α o => (splitResiduesWithFallback ((fun α => X α o), U o) α).2,
    hF, ?_, ?_⟩
  · refine hUXIndepZ.mono ?_ (Locality.factors_through_self Z)
    intro o o' h
    have h1 : U o = U o' := congrArg Prod.fst h
    have h2 : (fun α => X α o) = fun α => X α o' := congrArg Prod.snd h
    simp only [h1, h2]
  · intro α
    have hsub : {o | lift2 (X α) o ≠ lift2 (fun o => (splitResiduesWithFallback ((fun α => X α o), U o) α).1) o +
        (m : ℤ) * (((splitResiduesWithFallback ((fun α => X α o), U o) α).2 : ℕ) : ℤ)} ⊆ {o | ¬ (X α o).val < q α / m * m} := by
      intro o ho hlt
      apply ho
      have he : splitResiduesWithFallback ((fun α => X α o), U o) α =
          (((X α o).val : ZMod m), ⟨(X α o).val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hlt⟩) := by
        simp [splitResiduesWithFallback, splitResidueWithFallback, hlt]
      simp only [lift2, he, ZMod.val_natCast]
      exact_mod_cast (Nat.mod_add_div (X α o).val m).symm
    have hXNondegenerate : Uniform2 (X α) := ((nondegenerate_family_iff.1 hX).1 α)
    calc prob (fun o => lift2 (X α) o ≠ lift2 (fun o => (splitResiduesWithFallback ((fun α => X α o), U o) α).1) o +
          (m : ℤ) * (((splitResiduesWithFallback ((fun α => X α o), U o) α).2 : ℕ) : ℤ))
        ≤ prob (fun o => ¬ (X α o).val < q α / m * m) := measureReal_mono hsub
      _ = ((q α - q α / m * m : ℕ) : ℝ) / q α := by
        rw [Locality.prob_uniform_pred hXNondegenerate (fun x => ¬ x.val < q α / m * m)]
        unfold FiniteEntropy.prob
        rw [ZMod.card]
        congr 2
        convert card_incomplete_residue_block (q := q α) (m := m)
      _ ≤ (m : ℝ) / q α := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have h1 := Nat.mod_add_div (q α) m
        have h2 := Nat.mod_lt (q α) (NeZero.pos m)
        have h3 : q α / m * m = m * (q α / m) := Nat.mul_comm _ _
        exact_mod_cast (by omega : q α - q α / m * m ≤ m)

theorem shift_chain_of_integer_lifts {ω : PrimeWeights2} {S : ℝ} (hS : 1 ≤ S) {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasUniformProfileBounds ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : SizeParams ω S n q) {X : (α : σ) → SampleDomain → ZMod (q α)}
    (hX : Uniform2 fun o α => X α o) : ShiftChainCondition ω S n a fun α => lift2 (X α) := by
  obtain ⟨hA, hcard, hSetCond⟩ := hst
  obtain ⟨hNondeg29, hIX⟩ := hX.1
  refine ⟨fun α => hX.1.of_determined (fun o o' h => by
    have h' : X α o = X α o' := congrFun h α
    simp only [lift2, h']), hcard,
    fun P hP => ⟨(hA P hP).1, (hA P hP).2, hSetCond P hP, ?_⟩⟩
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have hOneLeSPow : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hPPowLeQ : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have h := (hq α).2 P hP
    have hPowPos16 := pow_pos hP0 n
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by nlinarith
    exact_mod_cast this
  obtain ⟨E, Q, hECond, -, hpr⟩ := exists_independent_residue_decoder hX (Z := fun _ : SampleDomain => ()) ⟨∅, fun _ _ _ => rfl⟩
    (indep_of_disjoint_supports hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)) hPPowLeQ
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Fin (q α / (P : ℕ) ^ n)) ≃
      ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Fin (q α / (P : ℕ) ^ n)) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : Uniform2 (pair2 (fun o α => E α o) (fun o α => Q α o)) := Locality.nondegenerate_comp_equiv hECond e
  refine ⟨E, Locality.nondegenerate_fst_of_pair hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ project2 ((P : ℕ) ^ n) (lift2 (X α)) o} ⊆
      {o | lift2 (X α) o ≠ lift2 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)} := by
    intro o ho heq
    apply ho
    simp only [project2]
    rw [heq]
    simp only [lift2, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  have hQRealPos : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  have hQPrimeBound := (hq α).2 P hP
  calc prob (fun o => E α o ≠ project2 ((P : ℕ) ^ n) (lift2 (X α)) o)
      ≤ prob (fun o => lift2 (X α) o ≠ lift2 (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)) := measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ tau2 S := by
      rw [div_le_iff₀ hQRealPos, tau2, inv_pow]
      push_cast
      have hS0 : (0 : ℝ) < S ^ 20 := by linarith
      have hPowPos16 := pow_pos hP0 n
      calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (((P : ℕ) : ℝ) ^ n * S ^ 20) := by field_simp
        _ ≤ (S ^ 20)⁻¹ * q α := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hS0.le)
          nlinarith

end ZeroEstimates
