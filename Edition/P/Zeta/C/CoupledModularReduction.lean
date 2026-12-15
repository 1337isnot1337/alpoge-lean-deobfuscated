/- Reading edition
Establishes probability monotonicity and union bounds, counts carries in residue sums, and
constructs nondegenerate reduced residues whose sum matches the reduction of the added
residues with small failure probability.
-/

module
public import P.Zeta.C.CellIndicatorProfiles
public import P.ZeroEstimates.S.SplitVariableCongruenceBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ModularReduction2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem val_cast_eq_of_decomp {n m : ℕ} [NeZero m] {a : ZMod n} {f : ZMod m} {k : ℕ}
    (h : (a.val : ℤ) = (f.val : ℤ) + (m : ℤ) * (k : ℤ)) : ((a.val : ℤ) : ZMod m) = f := by
  rw [h]
  push_cast
  simp

private theorem prob_mono15 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono fun o ho => h o ho

private theorem prob_le_three_union {A B C D : SampleDomain → Prop} (h : ∀ o, A o → B o ∨ C o ∨ D o) :
    prob A ≤ prob B + prob C + prob D := by
  unfold prob
  calc pairConsistencyIndicator.real {o | A o} ≤ pairConsistencyIndicator.real ({o | B o} ∪ {o | C o} ∪ {o | D o}) :=
        measureReal_mono fun o ho => by rcases h o ho with h | h | h <;> simp [h]
    _ ≤ pairConsistencyIndicator.real ({o | B o} ∪ {o | C o}) + pairConsistencyIndicator.real {o | D o} := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_union_le _ _) le_rfl

private theorem card_carry_pairs_le {Q q : ℕ} (hqLeQ : q ≤ Q) :
    ((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card * 2 ≤ q * q := by
  rw [Finset.card_filter, Finset.sum_product_right]
  have hj : ∀ j ∈ Finset.range q, (∑ i ∈ Finset.range Q, if Q ≤ i + j then 1 else 0) = j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.card_filter]
    have e : (Finset.range Q).filter (fun i => Q ≤ i + j) = Finset.Ico (Q - j) Q := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [e, Nat.card_Ico]
    omega
  rw [Finset.sum_congr rfl hj, Finset.sum_range_id_mul_two]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

private theorem carry_probability_le_half_ratio {Q q : ℕ} [NeZero Q] [NeZero q] (hqLeQ : q ≤ Q) {Z : SampleDomain → ZMod Q × ZMod q}
    (hDataZ : Uniform2 Z) : prob (fun o => Q ≤ (Z o).1.val + (Z o).2.val) ≤ (q : ℝ) / (2 * Q) := by
  set f : ZMod Q × ZMod q → ℕ × ℕ := fun p => (p.1.val, p.2.val) with hf
  have hs : ∀ o, (f ∘ Z) o ∈ Finset.range Q ×ˢ Finset.range q := fun o => by
    simp only [Function.comp, hf, Finset.mem_product, Finset.mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  have e := Locality.prob_pred_eq_sum (hDataZ.1.comp f) (fun c : ℕ × ℕ => Q ≤ c.1 + c.2) hs
  rw [Finset.filter_congr_decidable] at e
  have hQPos12 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQNonneg2 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc : ∀ c ∈ Finset.range Q ×ˢ Finset.range q, prob (fun o => (f ∘ Z) o = c) = 1 / ((Q : ℝ) * q) := by
    rintro ⟨i, j⟩ hc
    simp only [Finset.mem_product, Finset.mem_range] at hc
    rw [Locality.prob_congr (B := fun o => Z o = ((i : ZMod Q), (j : ZMod q))), hDataZ.2, Fintype.card_prod,
      ZMod.card, ZMod.card]
    · push_cast; rfl
    · intro o
      simp only [Function.comp, hf, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        refine Prod.ext ?_ ?_
        · rw [← h1, ZMod.natCast_zmod_val]
        · rw [← h2, ZMod.natCast_zmod_val]
      · intro h
        rw [h]
        exact ⟨ZMod.val_cast_of_lt hc.1, ZMod.val_cast_of_lt hc.2⟩
  refine (le_of_eq e).trans ?_
  rw [Finset.sum_congr rfl fun c hc' => hc c (Finset.mem_filter.1 hc').1, Finset.sum_const, nsmul_eq_mul]
  have hk : ((((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card : ℕ) : ℝ) * 2 ≤
      (q : ℝ) * q := by exact_mod_cast card_carry_pairs_le hqLeQ
  have hqLeQ3 : (q : ℝ) ≤ Q := by exact_mod_cast hqLeQ
  have key : ((((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card : ℕ) : ℝ) *
      (1 / ((Q : ℝ) * q)) ≤ (q : ℝ) / (2 * Q) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact key

theorem exists_reduced_coupled_residues {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] {A : SampleDomain → ∀ α, ZMod (Q α)} {X : SampleDomain → ∀ α, ZMod (q α)} (hU : Uniform2 (pair2 A X))
    {m : ℕ} [NeZero m] {τ : ℝ} (hτ : τ ≤ 1) (hm : ∀ α, 10 * (m : ℝ) ≤ τ * q α)
    (hQ : ∀ α, (q α : ℝ) ≤ τ * Q α) :
    ∃ E E' : SampleDomain → σ → ZMod m, Uniform2 (pair2 E E') ∧
      (∀ α, prob (fun o => E o α ≠ project2 m (fun o' => ((A o' α).val : ℤ)) o) ≤ τ) ∧
      (∀ α, prob (fun o => E' o α ≠ project2 m (fun o' => ((X o' α).val : ℤ)) o) ≤ τ) ∧
      ∀ α, prob (fun o => E o α + E' o α ≠ project2 m (fun o' => ((liftAdd (A o') (X o') α).val : ℤ)) o) ≤ τ := by
  classical
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hQNonneg2 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hQPos12 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
  have hTauPos : ∀ α, 0 < τ := fun α => by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (hQNonneg2 α).le
    linarith [hm α]
  have hmLeQReal : ∀ α, (m : ℝ) ≤ q α := fun α => by nlinarith [hm α, hQNonneg2 α, hTauPos α]
  have hqLeQ : ∀ α, (q α : ℝ) ≤ Q α := fun α => by nlinarith [hQ α, hQPos12 α, hTauPos α]
  have hmLeQ : ∀ α, m ≤ q α := fun α => by exact_mod_cast hmLeQReal α
  have hqLeQReal : ∀ α, q α ≤ Q α := fun α => by exact_mod_cast hqLeQ α
  have hbq : ∀ α, (m : ℝ) / q α ≤ τ / 10 := fun α => by
    rw [div_le_iff₀ (hQNonneg2 α)]; linarith [hm α]
  have hRatioBound : ∀ α, (m : ℝ) / Q α ≤ τ / 10 := fun α =>
    (div_le_div_of_nonneg_left (by positivity) (hQNonneg2 α) (hqLeQ α)).trans (hbq α)
  obtain ⟨F, F', K, K', hFSpec, hA, hX⟩ :=
    Split2.exists_digit_split hU (m := m) (fun α => (hmLeQ α).trans (hqLeQReal α)) hmLeQ
  obtain ⟨hFPairNondeg, hFMem2, hI⟩ := nondegenerate_pair_iff.1 hFSpec
  have hP : Uniform2 (pair2 F F') := nondegenerate_pair_iff.2 ⟨Locality.nondegenerate_fst_of_pair hFPairNondeg, Locality.nondegenerate_fst_of_pair hFMem2,
    hI.mono (Locality.fst_factors_through_pair F K) (Locality.fst_factors_through_pair F' K')⟩
  have hw : ∀ α, prob (fun o => Q α ≤ (A o α).val + (X o α).val) ≤ τ / 2 := by
    intro α
    let g : ((∀ α, ZMod (Q α)) × ∀ α, ZMod (q α)) →+ ZMod (Q α) × ZMod (q α) :=
      (Pi.evalAddMonoidHom (fun α => ZMod (Q α)) α).prodMap (Pi.evalAddMonoidHom (fun α => ZMod (q α)) α)
    have hg : Function.Surjective g := by
      rintro ⟨a, x⟩
      exact ⟨(Pi.single α a, Pi.single α x), by simp [g]⟩
    have hDataZ : Uniform2 (fun o => (A o α, X o α)) := Uniform2.comp hU (uniform_fibers_surjective_add_hom g hg)
    refine (carry_probability_le_half_ratio (hqLeQReal α) hDataZ).trans ?_
    rw [div_le_iff₀ (by linarith [hQPos12 α])]
    nlinarith [hQ α]
  refine ⟨F, F', hP, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · refine (prob_mono15 ?_).trans ((hA α).trans ((hRatioBound α).trans (by linarith [hTauPos α])))
    intro o ho he
    have hOneLeE4 : ((A o α).val : ℤ) = ((F o α).val : ℤ) + (m : ℤ) * ((K o α : ℕ) : ℤ) := he
    exact ho (val_cast_eq_of_decomp hOneLeE4).symm
  · refine (prob_mono15 ?_).trans ((hX α).trans ((hbq α).trans (by linarith [hTauPos α])))
    intro o ho he
    have hOneLeE4 : ((X o α).val : ℤ) = ((F' o α).val : ℤ) + (m : ℤ) * ((K' o α : ℕ) : ℤ) := he
    exact ho (val_cast_eq_of_decomp hOneLeE4).symm
  · refine (prob_le_three_union (B := fun o => lift2 (fun o => A o α) o ≠ lift2 (fun o => F o α) o + (m : ℤ) * ((K o α : ℕ) : ℤ))
      (C := fun o => lift2 (fun o => X o α) o ≠ lift2 (fun o => F' o α) o + (m : ℤ) * ((K' o α : ℕ) : ℤ))
      (D := fun o => Q α ≤ (A o α).val + (X o α).val) ?_).trans ?_
    · intro o ho
      by_contra hn
      simp only [not_or, ne_eq, not_not, not_le] at hn
      obtain ⟨h1, h2, h3⟩ := hn
      have hAVal : ((A o α).val : ℤ) = ((F o α).val : ℤ) + (m : ℤ) * ((K o α : ℕ) : ℤ) := h1
      have h2' : ((X o α).val : ℤ) = ((F' o α).val : ℤ) + (m : ℤ) * ((K' o α : ℕ) : ℤ) := h2
      have hxv : ((((X o α).val : ℕ) : ZMod (Q α))).val = (X o α).val :=
        ZMod.val_cast_of_lt (lt_of_lt_of_le (ZMod.val_lt _) (hqLeQReal α))
      have hAddVal : (liftAdd (A o) (X o) α).val = (A o α).val + (X o α).val := by
        show (A o α + (((X o α).val : ℕ) : ZMod (Q α))).val = _
        rw [ZMod.val_add_of_lt (by rw [hxv]; exact h3), hxv]
      apply ho
      show F o α + F' o α = ((((liftAdd (A o) (X o) α).val : ℕ) : ℤ) : ZMod m)
      rw [hAddVal, Nat.cast_add, Int.cast_add, val_cast_eq_of_decomp hAVal, val_cast_eq_of_decomp h2']
    · linarith [hA α, hX α, hw α, hRatioBound α, hbq α, hTauPos α]

end ZetaTheory.Full2.ModularReduction2
