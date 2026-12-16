/- Reading edition
Builds a balanced coupling map on residue rings from a residue, a quotient digit and a
fallback residue, bounds the tail and overflow probabilities, and couples nondegenerate
modular and quotient variables matching integer lifts outside small exceptional sets.
The private name mk is the coupling map. The names event_measure_mono3 and
card_zmod_add_overflow_le2 are archive names for probability monotonicity and the
overflow count.
-/

module
public import P.Zeta.C.CellIndicatorProfiles
public import P.Zeta.M.ModularDigitReductionErrors

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.PartitionPath
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.Full2
private def mk (N m : ℕ) (p : ZMod m × Fin (N / m) × ZMod N) : ZMod N :=
  if N / m * m ≤ p.2.2.val then p.2.2 else ((p.1.val + m * (p.2.1 : ℕ) : ℕ) : ZMod N)
private theorem val_add_mul_lt_div_mul {N m : ℕ} [NeZero m] (e : ZMod m) (t : Fin (N / m)) :
    e.val + m * (t : ℕ) < N / m * m := by
  have he := ZMod.val_lt e
  have ht := t.isLt
  calc e.val + m * (t : ℕ) < m + m * (t : ℕ) := Nat.add_lt_add_right he _
    _ = m * ((t : ℕ) + 1) := by ring
    _ ≤ m * (N / m) := Nat.mul_le_mul_left _ ht
    _ = N / m * m := Nat.mul_comm _ _
private theorem mk_val_of_lt_div_mul {N m : ℕ} [NeZero N] [NeZero m] {p : ZMod m × Fin (N / m) × ZMod N}
    (h : ¬ N / m * m ≤ p.2.2.val) : (mk N m p).val = p.1.val + m * (p.2.1 : ℕ) := by
  simp only [mk, h, ↓reduceIte, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt ((val_add_mul_lt_div_mul _ _).trans_le (Nat.div_mul_le_self N m))
private theorem card_zmod_lt_div_mul (N m : ℕ) [NeZero N] :
    Fintype.card {v : ZMod N // ¬ N / m * m ≤ v.val} = N / m * m := by
  have hk : N / m * m ≤ N := Nat.div_mul_le_self N m
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin _)
  exact
    { toFun := fun v => ⟨v.1.val, by have := v.2; omega⟩
      invFun := fun i => ⟨(i.1 : ZMod N), by
        rw [ZMod.val_cast_of_lt (lt_of_lt_of_le i.2 hk)]; have := i.2; omega⟩
      left_inv := fun v => Subtype.ext (ZMod.natCast_zmod_val v.1)
      right_inv := fun i => Fin.ext (ZMod.val_cast_of_lt (lt_of_lt_of_le i.2 hk)) }
private theorem isBalancedMap_mk (N m : ℕ) [NeZero N] [NeZero m] : isBalancedMap (mk N m) := by
  classical
  intro c
  rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin]
  by_cases hc : N / m * m ≤ c.val
  · have e : {p // mk N m p = c} ≃ ZMod m × Fin (N / m) :=
      { toFun := fun p => (p.1.1, p.1.2.1)
        invFun := fun r => ⟨(r.1, r.2, c), by simp [mk, hc]⟩
        left_inv := fun p => by
          obtain ⟨⟨e, t, v⟩, hp⟩ := p
          have hWitness : v = c := by
            by_cases hWitness : N / m * m ≤ v.val
            · simpa [mk, hWitness] using hp
            · exfalso
              have h1 := mk_val_of_lt_div_mul (p := (e, t, v)) hWitness
              rw [hp] at h1
              have := val_add_mul_lt_div_mul (N := N) e t
              simp only at h1
              omega
          subst hWitness
          rfl
        right_inv := fun r => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fin]
    ring
  · have hValLt : c.val < N / m * m := by omega
    have hm : 0 < m := Nat.pos_of_ne_zero   (NeZero.ne m)
    have hDivLt : c.val / m < N / m := by
      rw [Nat.div_lt_iff_lt_mul hm]; exact  hValLt
    have e : {p // mk N m p = c} ≃ {v :     ZMod N // ¬ N / m * m ≤ v.val} :=
      { toFun := fun p => ⟨p.1.2.2, by
          intro hWitness
          have := p.2
          simp only [mk, hWitness, ite_true] at this
          exact hc (this ▸ hWitness)⟩
        invFun := fun v => ⟨(((c.val % m    : ℕ) : ZMod m), ⟨c.val / m, hDivLt⟩, v.1), by
          have h1 := mk_val_of_lt_div_mul (p := (((c.val % m : ℕ) : ZMod m), ⟨c.val / m, hDivLt⟩, v.1)) v.2
          apply ZMod.val_injective
          rw [h1]
          simp only [ZMod.val_natCast, Nat.mod_mod]
          exact Nat.mod_add_div _ _⟩
        left_inv := fun p => by
          obtain ⟨⟨e, t, v⟩, hp⟩ := p
          have hWitness : ¬ N / m * m ≤ v.val := by
            intro hWitness
            simp only [mk, hWitness, ite_true] at hp
            exact hc (hp ▸ hWitness)
          have h1 := mk_val_of_lt_div_mul (p := (e,      t, v)) hWitness
          rw [hp] at h1
          simp only at h1
          have he : e.val < m := ZMod.val_lt e
          have hModEq : c.val % m = e.val  := by
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
          have hDivEq : c.val / m = (t : ℕ) := by
            rw [h1, Nat.add_mul_div_left    _ _ hm, Nat.div_eq_of_lt he, zero_add]
          apply Subtype.ext
          refine Prod.ext ?_ (Prod.ext (Fin.ext hDivEq) rfl)
          show ((c.val % m : ℕ) : ZMod m)   = e
          rw [hModEq, ZMod.natCast_zmod_val]
        right_inv := fun v => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_zmod_lt_div_mul]
    ring
private theorem prob_zmod_ge_div_mul_le {N m : ℕ} [NeZero N] [NeZero m] {V : SampleDomain → ZMod N} (hV : Uniform2 V) :
    prob (fun o => N / m * m ≤ (V o).val) ≤ (m : ℝ) / N := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hrm : N - N / m * m < m := by
    have h1 : m * (N / m) + N % m = N := Nat.div_add_mod N m
    have h2 : N % m < m := Nat.mod_lt _ hm
    rw [Nat.mul_comm] at h1
    omega
  have hk : N / m * m ≤ N := Nat.div_mul_le_self N m
  rw [prob_uniform_pred hV (fun x : ZMod N => N / m * m ≤ x.val), FiniteEntropy.prob, ZMod.card]
  have hc : (Finset.univ.filter fun x : ZMod N => N / m * m ≤ x.val).card = N - N / m * m := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod N)))
      (fun x : ZMod N => N / m * m ≤ x.val)
    have h2 : (Finset.univ.filter fun x : ZMod N => ¬ N / m * m ≤ x.val).card = N / m * m := by
      have h3 := card_zmod_lt_div_mul N m
      rw [Fintype.card_subtype] at h3
      exact h3
    rw [h2, Finset.card_univ, ZMod.card] at h1
    omega
  calc _ = ((N - N / m * m : ℕ) : ℝ) / N := by
        congr 2
        convert hc
    _ ≤ (m : ℝ) / N := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
        exact_mod_cast hrm.le
private theorem card_zmod_add_overflow_le2 (N : ℕ) [NeZero N] (x : ℕ) :
    (Finset.univ.filter fun a : ZMod N => N ≤ a.val + x).card ≤ x := by
  calc (Finset.univ.filter fun a : ZMod N => N ≤ a.val + x).card ≤ (Finset.range x).card := by
        refine Finset.card_le_card_of_injOn (fun a => N - 1 - a.val) ?_ ?_
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
          have := ZMod.val_lt a
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro a _ b _ h
          have ha := ZMod.val_lt a
          have hb := ZMod.val_lt b
          simp only at h
          exact ZMod.val_injective N (by omega)
    _ = x := Finset.card_range x
private theorem two_mul_sum_zmod_val_le_sq (q : ℕ) [NeZero q] : (∑ x : ZMod q, x.val) * 2 ≤ q * q := by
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
private theorem prob_zmod_sum_overflow_le {Q q : ℕ} [NeZero Q] [NeZero q] {V : SampleDomain → ZMod Q × ZMod q} (hV : Uniform2 V) :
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
          Nat.mul_le_mul_right 2 (Finset.sum_le_sum fun x _ => card_zmod_add_overflow_le2 Q x.val)
      _ ≤ q * q := two_mul_sum_zmod_val_le_sq q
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
private theorem val_add_zmod_cast_of_lt {Q q : ℕ} [NeZero Q] (a : ZMod Q) (x : ZMod q) (h : a.val + x.val < Q) :
    (a + (x.val : ZMod Q)).val = a.val + x.val := by
  rw [ZMod.val_add, ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt h]
private theorem isBalancedMap_prodMap {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Δ} {g : Γ' → Δ'} (hf : isBalancedMap f) (hg : isBalancedMap g) : isBalancedMap (Prod.map f g) := by
  intro c
  have e : {p // Prod.map f g p = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    (Equiv.subtypeEquivRight (q := fun p : Γ × Γ' => f p.1 = c.1 ∧ g p.2 = c.2) fun _ => Prod.ext_iff).trans
      (Equiv.subtypeProdEquivProd (p := fun a => f a = c.1) (q := fun b => g b = c.2))
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod, ← hf c.1, ← hg c.2]
  ring
private theorem isBalancedMap_piMap {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, isBalancedMap (f α)) :
    isBalancedMap (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {x : ∀ α, Γ α // (fun α => f α (x α)) = c} ≃ ∀ α, {a // f α a = c α} :=
    (Equiv.subtypeEquivRight (q := fun x : ∀ α, Γ α => ∀ α, f α (x α) = c α) fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun α a => f α a = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)
private theorem mutually_indep_comp {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} (h : mutuallyIndep Z)
    (f : ∀ α, Γ α → Δ α) : mutuallyIndep fun α o => f α (Z α o) := by
  classical
  obtain ⟨g, I, hd, hgSpec⟩ := h.exists_injective_variable_code
  have h1 : mutuallyIndep fun α => rename2 g (fun o => f α (Z α o)) :=
    joint_indep_of_disjoint_supports (fun α => dependsOn_of_determined (hgSpec α) (determined_comp _ _)) hd
  have hL : ∀ α, Loc fun o => f α (Z α o) := fun α => Loc.of_determined (h.1 α) (determined_comp _ _)
  refine ⟨hL, fun c => ?_⟩
  have e := h1.2 c
  have hA : Loc fun o => ∀ α, f α (Z α o) = c α :=
    Loc.of_determined (Loc.stack h.1) fun o o' ho => by
      have : ∀ α, Z α o = Z α o' := fun α => congrFun ho α
      simp only [this]
  rw [show (fun ω => ∀ α, rename2 g (fun o => f α (Z α o)) ω = c α) =
      rename2 g (fun o => ∀ α, f α (Z α o) = c α) from rfl, prob_rename g hA] at e
  rw [e]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hA' : Loc fun o => f α (Z α o) = c α := Loc.of_determined (hL α) fun o o' ho => by rw [ho]
  exact prob_rename g hA'
private theorem event_measure_mono3 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono fun o ho => h o ho
private theorem mk_val_cast_zmod_eq {N m : ℕ} [NeZero N] [NeZero m] {p : ZMod m × Fin (N / m) × ZMod N}
    (h : ¬ N / m * m ≤ p.2.2.val) : ((((mk N m p).val : ℤ)) : ZMod m) = p.1 := by
  rw [mk_val_of_lt_div_mul h]
  push_cast
  simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]
theorem exists_coupled_mod_quotient_vars (m : ℕ) [NeZero m] (hmLeq : ∀ α, m ≤ q α) (hqLeQ : ∀ α, q α ≤ Q α) :
    ∃ (A : SampleDomain → ∀ α, ZMod (Q α)) (X : SampleDomain → ∀ α, ZMod (q α)) (leftDigits rightDigits : SampleDomain → σ → ZMod m)
      (T : SampleDomain → ∀ α, Fin (q α / m)),
      Uniform2 (fun o => (A o, X o)) ∧ Uniform2 (fun o => (leftDigits o, rightDigits o)) ∧
      (∀ α, prob (fun o => leftDigits o α ≠ project2 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α) ∧
      (∀ α, prob (fun o => rightDigits o α ≠ project2 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α) ∧
      (∀ α, prob (fun o => leftDigits o α + rightDigits o α ≠ project2 m (fun o' => ((liftAdd (A o') (X o') α).val : ℤ)) o) ≤
        (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α)) ∧
      Indep (fun o => (leftDigits o, rightDigits o)) T ∧ Uniform2 (pair2 rightDigits T) ∧
      mutuallyIndep (fun α => pair2 (fun o => X o α) (pair2 (fun o => rightDigits o α) (fun o => T o α))) ∧
      ∀ α, prob (fun o => lift2 (fun o => X o α) o ≠ lift2 (fun o => rightDigits o α) o + (m : ℤ) * ((T o α : ℕ) : ℤ)) ≤
        (m : ℝ) / q α := by
  classical
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have : ∀ α, NeZero (Q α / m) := fun α => ⟨(Nat.div_pos ((hmLeq α).trans (hqLeQ α)) hm0).ne'⟩
  have : ∀ α, NeZero (q α / m) := fun α => ⟨(Nat.div_pos (hmLeq α) hm0).ne'⟩
  obtain ⟨W, hW, -⟩ := exists_nondegenerate_indep
    (∀ α, (ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α)))
    (Z := fun _ : SampleDomain => ()) ⟨∅, fun _ _ _ => rfl⟩
  obtain ⟨hNondegEach, hIndepFamily⟩ := (nondegenerate_family_iff (E := fun α o => W o α)).1 hW
  have hNondegMk : Uniform2 (fun o => ((fun α => mk (Q α) m (W o α).1 : ∀ α, ZMod (Q α)),
      (fun α => mk (q α) m (W o α).2 : ∀ α, ZMod (q α)))) := by
    have h1 := hW.comp (isBalancedMap_piMap (f := fun α (b : (ZMod m × Fin (Q α / m) × ZMod (Q α)) ×
      (ZMod m × Fin (q α / m) × ZMod (q α))) => Prod.map (mk (Q α) m) (mk (q α) m) b)
      fun α => isBalancedMap_prodMap (isBalancedMap_mk _ _) (isBalancedMap_mk _ _))
    let e : (∀ α, ZMod (Q α) × ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
        invFun := fun r => fun α => (r.1 α, r.2 α)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact nondegenerate_comp_equiv h1 e
  let e2 : (∀ α, (ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
      (((σ → ZMod m) × (σ → ZMod m)) × (∀ α, Fin (q α / m))) ×
        (∀ α, (Fin (Q α / m) × ZMod (Q α)) × ZMod (q α)) :=
    { toFun := fun w => (((fun α => (w α).1.1, fun α => (w α).2.1), fun α => (w α).2.2.1),
        fun α => (((w α).1.2.1, (w α).1.2.2), (w α).2.2.2))
      invFun := fun r => fun α => ((r.1.1.1 α, (r.2 α).1.1, (r.2 α).1.2), (r.1.1.2 α, r.1.2 α, (r.2 α).2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h2 : Uniform2 (pair2 (fun o => ((fun α => (W o α).1.1 : σ → ZMod m), (fun α => (W o α).2.1 : σ → ZMod m)))
      (fun o α => (W o α).2.2.1)) :=
    nondegenerate_fst_of_pair (E' := fun o α => (((W o α).1.2.1, (W o α).1.2.2), (W o α).2.2.2)) (nondegenerate_comp_equiv hW e2)
  obtain ⟨hNondegFst, -, hNondegLast⟩ := nondegenerate_pair_iff.1 h2
  have hNondegPair : Uniform2 (pair2 (fun o α => (W o α).2.1) (fun o α => (W o α).2.2.1)) := by
    let splitEquiv : ((σ → ZMod m) × (σ → ZMod m)) × (∀ α, Fin (q α / m)) ≃
        ((σ → ZMod m) × (∀ α, Fin (q α / m))) × (σ → ZMod m) :=
      { toFun := fun r => ((r.1.2, r.2), r.1.1)
        invFun := fun r => ((r.2, r.1.1), r.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact nondegenerate_fst_of_pair (E' := fun o α => (W o α).1.1) (nondegenerate_comp_equiv h2 splitEquiv)
  have hNondegInnerA : ∀ α, Uniform2 fun o => (W o α).1.2.2 := fun α => by
    let reindexEquiv : ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
        ZMod (Q α) × ((ZMod m × Fin (Q α / m)) × (ZMod m × Fin (q α / m) × ZMod (q α))) :=
      { toFun := fun b => (b.1.2.2, ((b.1.1, b.1.2.1), b.2))
        invFun := fun r => ((r.2.1.1, r.2.1.2, r.1), r.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact nondegenerate_fst_of_pair (E' := fun o => (((W o α).1.1, (W o α).1.2.1), (W o α).2)) (nondegenerate_comp_equiv (hNondegEach α) reindexEquiv)
  have hNondegInnerB : ∀ α, Uniform2 fun o => (W o α).2.2.2 := fun α => by
    let reindexEquiv : ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m) × ZMod (q α))) ≃
        ZMod (q α) × ((ZMod m × Fin (Q α / m) × ZMod (Q α)) × (ZMod m × Fin (q α / m))) :=
      { toFun := fun b => (b.2.2.2, (b.1, (b.2.1, b.2.2.1)))
        invFun := fun r => (r.2.1, (r.2.2.1, r.2.2.2, r.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact nondegenerate_fst_of_pair (E' := fun o => ((W o α).1, ((W o α).2.1, (W o α).2.2.1))) (nondegenerate_comp_equiv (hNondegEach α) reindexEquiv)
  refine ⟨fun o α => mk (Q α) m (W o α).1, fun o α => mk (q α) m (W o α).2, fun o α => (W o α).1.1,
    fun o α => (W o α).2.1, fun o α => (W o α).2.2.1, hNondegMk, hNondegFst, ?_, ?_, ?_, hNondegLast, hNondegPair,
    mutually_indep_comp hIndepFamily (fun α b => (mk (q α) m b.2, (b.2.1, b.2.2.1))), ?_⟩
  · intro α
    refine (event_measure_mono3 fun o ho => ?_).trans (prob_zmod_ge_div_mul_le (hNondegInnerA α))
    by_contra hb
    exact ho (mk_val_cast_zmod_eq hb).symm
  · intro α
    refine (event_measure_mono3 fun o ho => ?_).trans (prob_zmod_ge_div_mul_le (hNondegInnerB α))
    by_contra hb
    exact ho (mk_val_cast_zmod_eq hb).symm
  · intro α
    set A : SampleDomain → ∀ α, ZMod (Q α) := fun o α => mk (Q α) m (W o α).1 with hAConditions
    set X : SampleDomain → ∀ α, ZMod (q α) := fun o α => mk (q α) m (W o α).2 with hdStep
    set leftDigits : SampleDomain → σ → ZMod m := fun o α => (W o α).1.1 with hXDef
    set rightDigits : SampleDomain → σ → ZMod m := fun o α => (W o α).2.1 with hYDef3
    obtain ⟨hA, hX, hJoint⟩ := nondegenerate_pair_iff.1 hNondegMk
    have hNondegA : ∀ α, Uniform2 fun o => A o α := ((nondegenerate_family_iff (E := fun α o => A o α)).1 hA).1
    have hNondegX : ∀ α, Uniform2 fun o => X o α := ((nondegenerate_family_iff (E := fun α o => X o α)).1 hX).1
    have hI : Indep (fun o => A o α) (fun o => X o α) :=
      hJoint.mono (Locality.determined_comp A fun a => a α) (Locality.determined_comp X fun x => x α)
    have hP : Uniform2 (pair2 (fun o => A o α) (fun o => X o α)) := nondegenerate_pair_iff.2 ⟨hNondegA α, hNondegX α, hI⟩
    have hMismatchA : prob (fun o => leftDigits o α ≠ project2 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α := by
      refine (event_measure_mono3 fun o ho => ?_).trans (prob_zmod_ge_div_mul_le (hNondegInnerA α))
      by_contra hb
      exact ho (mk_val_cast_zmod_eq hb).symm
    have hMismatchX : prob (fun o => rightDigits o α ≠ project2 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α := by
      refine (event_measure_mono3 fun o ho => ?_).trans (prob_zmod_ge_div_mul_le (hNondegInnerB α))
      by_contra hb
      exact ho (mk_val_cast_zmod_eq hb).symm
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
      rw [val_add_zmod_cast_of_lt _ _ h3]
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
        add_le_add (add_le_add hMismatchA hMismatchX) (prob_zmod_sum_overflow_le hP)
  · intro α
    refine (event_measure_mono3 fun o ho => ?_).trans (prob_zmod_ge_div_mul_le (hNondegInnerB α))
    by_contra hb
    apply ho
    simp only [lift2]
    rw [mk_val_of_lt_div_mul hb]
    push_cast
    ring

end ZetaTheory.PartitionPath
