/- Reading edition
Defines a balanced digit reduction on pairs from ZMod Q and ZMod m to ZMod m. The high
range of the first coordinate takes the second coordinate. Below it, the value is reduced
modulo m. Counts its fibres and wraparound events, and bounds the probability that
reductions of carried sums disagree with reduced digits. Plain name `hZAux13` is the
independence of the auxiliary digits. It has no index pair, so it cannot be renamed.
-/

module
public import P.Zeta.C.CellIndicatorProfiles

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.DigitReduction2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private def balancedReduction (Q m : ℕ) (p : ZMod Q × ZMod m) : ZMod m :=
  if Q / m * m ≤ p.1.val then p.2 else (p.1.val : ZMod m)

private theorem splitDigit_of_lt {Q m : ℕ} {a : ZMod Q} (z : ZMod m) (h : ¬ Q / m * m ≤ a.val) :
    balancedReduction Q m (a, z) = (a.val : ZMod m) := by
  simp [balancedReduction, h]

private theorem card_highRange (Q m : ℕ) [NeZero Q] :
    (Finset.univ.filter fun x : ZMod Q => Q / m * m ≤ x.val).card = Q - Q / m * m := by
  rw [← Nat.card_Ico (Q / m * m) Q]
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
  · intro a _ b _ h
    exact ZMod.val_injective Q h
  · intro n hn
    rw [Finset.mem_Ico] at hn
    refine ⟨(n : ZMod Q), ?_, ZMod.val_cast_of_lt hn.2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_cast_of_lt hn.2]
    exact hn.1

private theorem card_residue_below_mul_div (Q m : ℕ) [NeZero Q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun x : ZMod Q => ¬ Q / m * m ≤ x.val ∧ (x.val : ZMod m) = c).card = Q / m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hkm2 : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  have hc : ((Finset.range (Q / m * m)).filter fun n => n ≡ c.val [MOD m]).card = Q / m := by
    have h0 := Nat.count_modEq_card (Q / m * m) hm c.val
    rw [Nat.count_eq_card_filter_range] at h0
    rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
    simp
  refine Eq.trans ?_ hc
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
  · intro a _ b _ h
    exact ZMod.val_injective Q h
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    have hnq : n < Q := lt_of_lt_of_le hn.1 hkm2
    refine ⟨(n : ZMod Q), ?_, ZMod.val_cast_of_lt hnq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, ZMod.val_cast_of_lt hnq]
    exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩

private theorem card_splitDigit_fiber (Q m : ℕ) [NeZero Q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun p : ZMod Q × ZMod m => balancedReduction Q m p = c).card = Q := by
  classical
  have hkm2 : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hFiberCount : ∀ a : ZMod Q, (∑ z : ZMod m, if balancedReduction Q m (a, z) = c then 1 else 0) =
      (if Q / m * m ≤ a.val then 1 else 0) +
        m * (if ¬ Q / m * m ≤ a.val ∧ (a.val : ZMod m) = c then 1 else 0) := by
    intro a
    by_cases hb : Q / m * m ≤ a.val
    · simp [balancedReduction, hb]
    · by_cases hc : (a.val : ZMod m) = c
      · simp [balancedReduction, hb, hc, ZMod.card]
      · simp [balancedReduction, hb]
  simp_rw [hFiberCount]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, card_highRange,
    card_residue_below_mul_div Q m c]
  rw [Nat.mul_comm m (Q / m)]
  omega

private theorem splitDigit_isBalanced (Q m : ℕ) [NeZero Q] [NeZero m] : isBalancedMap (balancedReduction Q m) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_splitDigit_fiber, Fintype.card_prod, ZMod.card,
    ZMod.card]

private theorem is_balanced_map_prod_map {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Δ} {g : Γ' → Δ'} (hf : isBalancedMap f) (hg : isBalancedMap g) : isBalancedMap (Prod.map f g) := by
  intro c
  have e : {p // Prod.map f g p = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    (Equiv.subtypeEquivRight (q := fun p : Γ × Γ' => f p.1 = c.1 ∧ g p.2 = c.2) fun _ => Prod.ext_iff).trans
      (Equiv.subtypeProdEquivProd (p := fun a => f a = c.1) (q := fun b => g b = c.2))
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod, ← hf c.1, ← hg c.2]
  ring

private theorem is_balanced_map_pi {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, isBalancedMap (f α)) :
    isBalancedMap (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {x : ∀ α, Γ α // (fun α => f α (x α)) = c} ≃ ∀ α, {a // f α a = c α} :=
    (Equiv.subtypeEquivRight (q := fun x : ∀ α, Γ α => ∀ α, f α (x α) = c α) fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun α a => f α a = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)

open AuxiliaryTheory.PrimeCoordinates.Locality in
private theorem highRange_prob_le {Q m : ℕ} [NeZero Q] [NeZero m] {V : SampleDomain → ZMod Q} (hV : Uniform2 V) :
    prob (fun o => Q / m * m ≤ (V o).val) ≤ (m : ℝ) / Q := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hkm2 : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  have hrm : Q - Q / m * m < m := by
    have h1 : m * (Q / m) + Q % m = Q := Nat.div_add_mod Q m
    have h2 : Q % m < m := Nat.mod_lt _ hm
    rw [Nat.mul_comm] at h1
    omega
  rw [prob_uniform_pred hV (fun x : ZMod Q => Q / m * m ≤ x.val), FiniteEntropy.prob, ZMod.card]
  have hc := card_highRange Q m
  calc _ = ((Q - Q / m * m : ℕ) : ℝ) / Q := by
        congr 2
        convert hc
    _ ≤ (m : ℝ) / Q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
        exact_mod_cast hrm.le

open AuxiliaryTheory.PrimeCoordinates.Locality in
private theorem balanced_reduction_error_le {Q m : ℕ} [NeZero Q] [NeZero m] {V : SampleDomain → ZMod Q} (hV : Uniform2 V) (Z : SampleDomain → ZMod m) :
    prob (fun o => balancedReduction Q m (V o, Z o) ≠ project2 m (fun o' => ((V o').val : ℤ)) o) ≤ (m : ℝ) / Q := by
  have hsub : {o | balancedReduction Q m (V o, Z o) ≠ project2 m (fun o' => ((V o').val : ℤ)) o} ⊆
      {o | Q / m * m ≤ (V o).val} := by
    intro o ho
    by_contra hb
    apply ho
    rw [splitDigit_of_lt _ hb]
    simp [project2]
  calc prob (fun o => balancedReduction Q m (V o, Z o) ≠ project2 m (fun o' => ((V o').val : ℤ)) o)
      = pairConsistencyIndicator.real {o | balancedReduction Q m (V o, Z o) ≠ project2 m (fun o' => ((V o').val : ℤ)) o} := rfl
    _ ≤ pairConsistencyIndicator.real {o | Q / m * m ≤ (V o).val} := measureReal_mono hsub
    _ ≤ (m : ℝ) / Q := highRange_prob_le hV

private theorem card_add_wrap_le (Q : ℕ) [NeZero Q] (x : ℕ) :
    (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x).card ≤ x := by
  calc (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x).card ≤ (Finset.range x).card := by
        refine Finset.card_le_card_of_injOn (fun a => Q - 1 - a.val) ?_ ?_
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
          have := ZMod.val_lt a
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro a _ b _ h
          have ha := ZMod.val_lt a
          have hb := ZMod.val_lt b
          simp only at h
          exact ZMod.val_injective Q (by omega)
    _ = x := Finset.card_range x

private theorem sum_val_mul_two_le_sq (q : ℕ) [NeZero q] : (∑ x : ZMod q, x.val) * 2 ≤ q * q := by
  have hImageVal : Finset.univ.image (fun x : ZMod q => x.val) = Finset.range q := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ZMod.val_lt x
    · intro h
      exact ⟨(n : ZMod q), ZMod.val_cast_of_lt h⟩
  have hs : (∑ x : ZMod q, x.val) = ∑ n ∈ Finset.range q, n := by
    rw [← hImageVal, Finset.sum_image fun a _ b _ h => ZMod.val_injective q h]
  rw [hs, Finset.sum_range_id_mul_two]
  exact Nat.mul_le_mul_left q (Nat.sub_le q 1)

open AuxiliaryTheory.PrimeCoordinates.Locality in
private theorem wraparound_prob_le {Q q : ℕ} [NeZero Q] [NeZero q] {V : SampleDomain → ZMod Q × ZMod q} (hV : Uniform2 V) :
    prob (fun o => Q ≤ (V o).1.val + (V o).2.val) ≤ (q : ℝ) / (2 * Q) := by
  classical
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card * 2 ≤ q * q := by
    have hsplit : (Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card =
        ∑ x : ZMod q, (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x.val).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
    rw [hsplit]
    calc (∑ x : ZMod q, (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x.val).card) * 2
        ≤ (∑ x : ZMod q, x.val) * 2 :=
          Nat.mul_le_mul_right 2 (Finset.sum_le_sum fun x _ => card_add_wrap_le Q x.val)
      _ ≤ q * q := sum_val_mul_two_le_sq q
  rw [prob_uniform_pred hV (fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val), FiniteEntropy.prob, Fintype.card_prod,
    ZMod.card, ZMod.card]
  have hc : ((Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card : ℝ) * 2 ≤
      (q : ℝ) * q := by exact_mod_cast hcard
  calc _ = ((Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card : ℝ) /
        ((Q : ℝ) * q) := by
        congr 1
        · congr 1
          convert rfl
        · push_cast; ring
    _ ≤ (q : ℝ) / (2 * Q) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

private theorem val_add_of_lt2 {Q q : ℕ} [NeZero Q] (a : ZMod Q) (x : ZMod q) (h : a.val + x.val < Q) :
    (a + (x.val : ZMod Q)).val = a.val + x.val := by
  rw [ZMod.val_add, ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt h]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem carry_digit_decomposition (m : ℕ) [NeZero m] {A : SampleDomain → ∀ α, ZMod (Q α)} {X : SampleDomain → ∀ α, ZMod (q α)}
    (h : Uniform2 fun o => (A o, X o)) :
    Uniform2 (fun o => liftAdd (A o) (X o)) ∧ ∃ leftDigits rightDigits : SampleDomain → σ → ZMod m, Uniform2 (fun o => (leftDigits o, rightDigits o)) ∧
      (∀ α, prob (fun o => leftDigits o α ≠ project2 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α) ∧
      (∀ α, prob (fun o => rightDigits o α ≠ project2 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α) ∧
      ∀ α, prob (fun o => leftDigits o α + rightDigits o α ≠ project2 m (fun o' => ((liftAdd (A o') (X o') α).val : ℤ)) o) ≤
        (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α) := by
  classical
  obtain ⟨hA, hX, hIndepAX⟩ := nondegenerate_pair_iff.1 h
  refine ⟨?_, ?_⟩
  · let e : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (liftAdd p.1 p.2, p.2)
        invFun := fun p => (fun α => p.1 α - ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => Prod.ext (funext fun α => by simp [liftAdd]) rfl
        right_inv := fun p => Prod.ext (funext fun α => by simp [liftAdd]) rfl }
    have h2 : Uniform2 (pair2 (fun o => liftAdd (A o) (X o)) X) := Locality.nondegenerate_comp_equiv h e
    exact Locality.nondegenerate_fst_of_pair h2
  · obtain ⟨Z, hZNondegenerate, hZAux13⟩ := exists_nondegenerate_indep ((σ → ZMod m) × (σ → ZMod m)) h.1
    let leftDigits : SampleDomain → σ → ZMod m := fun o α => balancedReduction (Q α) m (A o α, (Z o).1 α)
    let rightDigits : SampleDomain → σ → ZMod m := fun o α => balancedReduction (q α) m (X o α, (Z o).2 α)
    have hW : Uniform2 (pair2 (fun o => (A o, X o)) Z) := nondegenerate_pair_iff.2 ⟨h, hZNondegenerate, hZAux13.symm⟩
    let e : ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) × ((σ → ZMod m) × (σ → ZMod m)) ≃
        (∀ α, ZMod (Q α) × ZMod m) × (∀ α, ZMod (q α) × ZMod m) :=
      { toFun := fun p => ((fun α => (p.1.1 α, p.2.1 α)), fun α => (p.1.2 α, p.2.2 α))
        invFun := fun r => (((fun α => (r.1 α).1), fun α => (r.2 α).1),
          ((fun α => (r.1 α).2), fun α => (r.2 α).2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hV := Locality.nondegenerate_comp_equiv hW e
    have hB : isBalancedMap (Prod.map (fun (x : ∀ α, ZMod (Q α) × ZMod m) α => balancedReduction (Q α) m (x α))
        (fun (x : ∀ α, ZMod (q α) × ZMod m) α => balancedReduction (q α) m (x α))) :=
      is_balanced_map_prod_map (is_balanced_map_pi fun α => splitDigit_isBalanced (Q α) m)
        (is_balanced_map_pi fun α => splitDigit_isBalanced (q α) m)
    have hE : Uniform2 (fun o => (leftDigits o, rightDigits o)) := hV.comp hB
    have hNondegA : ∀ α, Uniform2 fun o => A o α := ((nondegenerate_family_iff (E := fun α o => A o α)).1 hA).1
    have hNondegX : ∀ α, Uniform2 fun o => X o α := ((nondegenerate_family_iff (E := fun α o => X o α)).1 hX).1
    have hAMismatchLe : ∀ α, prob (fun o => leftDigits o α ≠ project2 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α :=
      fun α => balanced_reduction_error_le (V := fun o => A o α) (hNondegA α) (fun o => (Z o).1 α)
    have hXMismatchLe : ∀ α, prob (fun o => rightDigits o α ≠ project2 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α :=
      fun α => balanced_reduction_error_le (V := fun o => X o α) (hNondegX α) (fun o => (Z o).2 α)
    refine ⟨leftDigits, rightDigits, hE, hAMismatchLe, hXMismatchLe, fun α => ?_⟩
    have hCoordIndep : Indep (fun o => A o α) (fun o => X o α) :=
      hIndepAX.mono (Locality.determined_comp A fun a => a α) (Locality.determined_comp X fun x => x α)
    have hP : Uniform2 (pair2 (fun o => A o α) (fun o => X o α)) := nondegenerate_pair_iff.2 ⟨hNondegA α, hNondegX α, hCoordIndep⟩
    have hsub : {o | leftDigits o α + rightDigits o α ≠ project2 m (fun o' => ((liftAdd (A o') (X o') α).val : ℤ)) o} ⊆
        ({o | leftDigits o α ≠ project2 m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | rightDigits o α ≠ project2 m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val} := by
      intro o ho
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      apply ho
      rw [h1, h2]
      simp only [project2, liftAdd]
      rw [val_add_of_lt2 _ _ h3]
      push_cast
      rfl
    calc prob (fun o => leftDigits o α + rightDigits o α ≠ project2 m (fun o' => ((liftAdd (A o') (X o') α).val : ℤ)) o)
        = pairConsistencyIndicator.real {o | leftDigits o α + rightDigits o α ≠ project2 m (fun o' => ((liftAdd (A o') (X o') α).val : ℤ)) o} := rfl
      _ ≤ pairConsistencyIndicator.real (({o | leftDigits o α ≠ project2 m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | rightDigits o α ≠ project2 m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val}) := measureReal_mono hsub
      _ ≤ pairConsistencyIndicator.real ({o | leftDigits o α ≠ project2 m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | rightDigits o α ≠ project2 m (fun o' => ((X o' α).val : ℤ)) o}) +
          pairConsistencyIndicator.real {o | Q α ≤ (A o α).val + (X o α).val} := measureReal_union_le _ _
      _ ≤ pairConsistencyIndicator.real {o | leftDigits o α ≠ project2 m (fun o' => ((A o' α).val : ℤ)) o} +
          pairConsistencyIndicator.real {o | rightDigits o α ≠ project2 m (fun o' => ((X o' α).val : ℤ)) o} +
          pairConsistencyIndicator.real {o | Q α ≤ (A o α).val + (X o α).val} := by
        gcongr
        exact measureReal_union_le _ _
      _ ≤ (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α) :=
        add_le_add (add_le_add (hAMismatchLe α) (hXMismatchLe α)) (wraparound_prob_le hP)

end ZetaTheory.Full2.DigitReduction2
