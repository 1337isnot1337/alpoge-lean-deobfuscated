/- Reading edition
Proves cheap decodability bounds for sums, counts, active loads and slot labels used in
shift routing, and bounds squared active-option loads via growth-function hypotheses on
extended slots.
-/

module
public import P.Auxiliary.O.OneHotChoiceGadgetExpansion

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace FiniteGroupSums

section of_power_of_two_bounds
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : ValueContext (Fin z) z} {R N ι H G Λ : Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld : ℕ} {𝓦 : LocalFunctionFamily}

lemma decodable_sum {ν : (R → F) → N} (h : IsCheapDecodable Γ c ν) (r : ι → R) (f : ι → N → F → ℕ) (hι : Condition z c' ι)
    (hf : ∀ j n t, f j n t ≤ L) : IsCheapDecodable Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) := by
  have hZOut := hz.out
  have hOneLeZ : 1 ≤ z := by omega
  have hm : card ι * L ≤ z ^ (c' + L) := by
    rw [pow_add]; exact Nat.mul_le_mul hι (self_le_pow_self L)
  have hι' : Condition z (c' + L) ι := hι.trans (Nat.pow_le_pow_right hOneLeZ (by omega))
  have := h.sum' (fun j => some (r j)) f hι' le_rfl (m := z ^ (c' + L)) (fun n b => (Finset.sum_le_card_nsmul _ _ _
    fun j _ => hf j n (b j)).trans (by simpa using hm)) (by positivity)
  refine this.mono ?_ le_rfl
  calc 2 * z ^ (c' + L) ≤ z * z ^ (c' + L) := Nat.mul_le_mul_right _ hZOut
    _ = z ^ (c' + L + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right hOneLeZ (by omega)

lemma block_slots : Condition z (card H + 4) (UniformBounds2 z H) := by
  have hZOut := hz.out
  have h1 : card H ≤ z ^ card H := (Nat.lt_pow_self (by omega)).le
  show card (UniformBounds2 z H) ≤ _
  simp only [UniformBounds2, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit]
  calc z * card H * (2 + 1) ≤ z * z ^ card H * (z * z) := by gcongr; nlinarith
    _ ≤ z ^ (card H + 4) := by
      rw [show card H + 4 = 1 + card H + 2 + 1 by ring, pow_add, pow_add, pow_add, pow_one, pow_two]
      exact Nat.le_mul_of_pos_right _ (by omega)

lemma weight_le (h β ld : ℕ) (s : TriState) : translationEdgeArity h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [translationEdgeArity]

private lemma block_pair_fin_card_bound : Condition z (2 * card H + card (H × G) + 10) ((H × G) × Fin z) := by
  have hZOut := hz.out
  show card ((H × G) × Fin z) ≤ _
  rw [Fintype.card_prod (H × G), Fintype.card_fin]
  calc card (H × G) * z ≤ z ^ card (H × G) * z := by gcongr; exact (Nat.lt_pow_self (by omega)).le
    _ = z ^ (card (H × G) + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

private lemma block_slots_sum_option_bound : Condition z (2 * card H + card (H × G) + 10) (UniformBounds2 z H ⊕ Option (Fin z × H)) := by
  have hZOut := hz.out
  have hX : card (UniformBounds2 z H) ≤ z ^ (card H + 4) := block_slots
  have hY : card (Fin z × H) ≤ card (UniformBounds2 z H) := by
    simp only [UniformBounds2, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool, Fintype.card_unit]; omega
  have h1 : 1 ≤ z ^ (card H + 4) := Nat.one_le_pow _ _ (by omega)
  show card (UniformBounds2 z H ⊕ Option (Fin z × H)) ≤ _
  rw [Fintype.card_sum, Fintype.card_option]
  calc card (UniformBounds2 z H) + (card (Fin z × H) + 1) ≤ z ^ 2 * z ^ (card H + 4) := by
        nlinarith [Nat.pow_le_pow_left hZOut 2]
    _ = z ^ (card H + 6) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

variable {r : (R → F) → ℕ} (hr : IsCheapDecodable Γ c r) (indexMap11 : UniformBounds2 z H → R)
include hr

lemma decodable_total_weight : IsCheapDecodable Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, activeChoiceLoad β ld (r ω) (fun i => ω (indexMap11 i)) i := by
  refine decodable_sum hr indexMap11 (fun i n t => if i.1.1 < n ∧ t = 1 then translationEdgeArity (card H) β ld (decodeChoice i.2) else 0) block_slots
    fun i n t => ?_
  split_ifs
  exacts [weight_le .., Nat.zero_le _]

lemma decodable_offset (i : UniformBounds2 z H) : IsCheapDecodable Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => agreeOff (activeChoiceLoad β ld (r ω) fun i => ω (indexMap11 i)) i := by
  refine decodable_sum hr indexMap11 (fun j n t => if Fintype.equivFin _ j < Fintype.equivFin _ i then
    if j.1.1 < n ∧ t = 1 then translationEdgeArity (card H) β ld (decodeChoice j.2) else 0 else 0) block_slots fun j n t => ?_
  split_ifs
  exacts [weight_le .., Nat.zero_le _, Nat.zero_le _]


lemma decodable_badLocus (i : Option (Fin z × H)) : IsCheapDecodable Γ (2 * c + 2 * card H + 2000) fun ω => HasBlockViolation (r ω) (fun i => ω (indexMap11 i)) i := by
  cases i with
  | none =>
    have := (hr.left_independent_input_proof indexMap11 (fun j n t => ¬ j.1.1 < n ∧ t = 1) block_slots).map (· ≠ 0)
    refine (this.mono ?_).congr fun ω => ?_
    · omega
    · simp only [HasBlockViolation]; congr 2; ext; simp
  | some j =>
    exact ((hr.pair2 (IsCheapDecodable.pi_family fun t : Bool ⊕ Unit => IsCheapDecodable.eval_coord (Γ := Γ) (indexMap11 (j, t)))).map
      fun p => j.1 < p.1 ∧ ¬ IsOneHot p.2).mono (by simp; omega)

lemma decodable_operator (fl : G → Equiv.Perm H) (A : H → TranslationFactorFamily 𝓦.W H G β ld) (slotLabel : H → Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : UniformBounds2 z H ⊕ Option (Fin z × H)) : IsCheapDecodable Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => choiceLocalFactor fl A slotLabel (r ω) (fun i => ω (indexMap11 i)) v i := by
  cases i with
  | inl i =>
    exact ((hr.pair2 ((IsCheapDecodable.eval_coord (Γ := Γ) (indexMap11 i)).pair2 (decodable_offset hr indexMap11 (β := β) (ld := ld) i))).map fun p =>
      shiftedBlockOp (incidentEdge fl) (fun v w => A i.1.2 (decodeChoice i.2) v fun l => w (l.map (slotLabel v i.1) id))
        (i.1.1 < p.1 ∧ p.2.1 = 1) p.2.2 v).mono (by omega)
  | inr i =>
    have := (decodable_badLocus hr indexMap11 i).map fun p (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) => (indicator2 (¬ p) : LaurentPoly)
    exact this.mono (by omega)
end of_power_of_two_bounds

section FiniteIndexMaps
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {component2 : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev extendedSlots (component2 : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim component2 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma count_active_le {ω} (h : Good σ (extendedSlots component2 U i) ω) (c : Bool) : countSatisfying (fun u : U => ω (.inr (u, .inl c)) = 1) ≤ σ := by
  refine le_trans ?_ (h (i, c))
  refine Finset.card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun u hu => ?_) fun u _ v _ e => ?_
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨by simp [extendedSlots], hu⟩
  · simpa using e

lemma sum_count_le {ω} (h : Good σ (extendedSlots component2 (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, activeBoolBitCount (r o) (fun i : UniformBounds2 z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  calc ∑ o, activeBoolBitCount (r o) (fun i : UniformBounds2 z H => ω (.inr ((o, i.1), i.2)))
      ≤ ∑ o, ∑ j : Fin z × H, ∑ c : Bool, (if ω (.inr ((o, j), .inl c)) = 1 then 1 else 0) := by
        gcongr with o
        rw [activeBoolBitCount, count_eq_sum_indicator, Fintype.sum_prod_type]
        gcongr with j _ c
        split_ifs <;> simp_all
    _ = ∑ c : Bool, ∑ u : X' × Fin z × H, (if ω (.inr (u, .inl c)) = 1 then 1 else 0) := by
        conv_rhs => rw [Finset.sum_comm, Fintype.sum_prod_type]
    _ ≤ ∑ _c : Bool, σ := by
        gcongr with c
        rw [← count_eq_sum_indicator]
        exact count_active_le h c
    _ = 2 * σ := by simp

lemma sum_sq_load_le {β ld : ℕ} {ω} (h : Good σ (extendedSlots component2 (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, activeChoiceLoad β ld (r o) (fun i : UniformBounds2 z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  set evalSlice := fun o => activeBoolBitCount (r o) (fun i : UniformBounds2 z H => ω (.inr ((o, i.1), i.2)))
  have key : ∀ o, (∑ j, activeChoiceLoad β ld (r o) (fun i : UniformBounds2 z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * evalSlice o := by
    intro o
    have h1 := sum_load_le_of_active_bit_count (β := β) (ld := ld) (r := r o) fun i : UniformBounds2 z H => ω (.inr ((o, i.1), i.2))
    have h2 : evalSlice o ≤ 2 * z * card H :=
      (active_bool_bit_count_le _).trans (by have := hr o; nlinarith)
    set S := ∑ j, activeChoiceLoad β ld (r o) (fun i : UniformBounds2 z H => ω (.inr ((o, i.1), i.2))) j
    set a := r o * card H * (ld + 1)
    set B := 2 * β * card H
    have h3 : (B * evalSlice o) ^ 2 ≤ B ^ 2 * (2 * z * card H) * evalSlice o := by
      rw [mul_pow, sq (evalSlice o), mul_assoc]; gcongr
    change S ≤ a + B * evalSlice o at h1
    have h4 : (a + B * evalSlice o) ^ 2 ≤ 2 * a ^ 2 + 2 * (B * evalSlice o) ^ 2 := by
      zify; nlinarith [sq_nonneg ((a : ℤ) - B * evalSlice o)]
    nlinarith [Nat.pow_le_pow_left h1 2]
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * evalSlice o) :=
        Finset.sum_le_sum fun o _ => key o
    _ = 2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * ∑ o, evalSlice o := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        have := sum_count_le h r
        have : 2 * (2 * β * card H) ^ 2 * (2 * z * card H) * ∑ o, evalSlice o ≤
            2 * (2 * β * card H) ^ 2 * (2 * z * card H) * (2 * σ) := by gcongr
        nlinarith
end FiniteIndexMaps

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]

def shiftConsistent {W Λ : Type} {z β : ℕ} (slotLabel : H → Fin z × H → Bool × Fin β → Λ) (r : ℕ) (x : H → Λ → W) : Prop :=
  ∀ u : Fin z × H, u.1 < r → ∀ v t, x v (slotLabel v u (true, t)) = x (v + u.2) (slotLabel (v + u.2) u (false, t))

theorem shift_step (fl : G → Equiv.Perm H) (β ld c : ℕ) : ∃ c', c ≤ c' ∧ ∀ (𝒜 : ExpansionContext) (X X' R Λ : Type) [Fintype X]
    [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) (component2 : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.ExtraInput → 𝒜.W) → LaurentPoly) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (r : X' → (R → F) → ℕ)
    (slotLabel : H → Fin 𝒜.z × H → Bool × Fin β → Λ) (N N' : ℕ), 𝒜.withinBounds → 𝒜.k < 𝒜.km →
    HasTranslationFactorizations 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → boundedProductExpansion 𝒜.P 𝒜.k 𝒜.f component2 V → (∀ o, IsCheapDecodable 𝒜.Γ c (r o)) →
    (∀ o κ, c' * r o κ ≤ 𝒜.z) → card R ≤ 𝒜.nb → card X * 𝒜.Γ.budget c' ≤ 𝒜.nb →
    (∀ κ, Good 𝒜.σ₁ component2 κ → ∑ o, (r o κ + 1) ≤ N') →
    HasLocalProductExpansion 𝒜 c N (Good 𝒜.σ₁ component2) V (fun κ a => indicator2 (q κ a ∧ ∀ o, shiftConsistent slotLabel (r o κ) fun v => a (ε (o, v)))) →
    ∃ (R' Λ' : Type) (_ : Fintype R') (_ : Fintype Λ') (extendedStep : R' → Option (ℕ × Bool))
      (V' : (R' → F) → (𝒜.ExtraInput → 𝒜.W) → LaurentPoly) (ι : R → R') (μ : Λ → Λ') (M : X' → (R' → F) → ℕ)
      (cm : H → (H × G) × Fin 𝒜.z → Λ'), card R' ≤ card R + 3 * card X * 𝒜.z ∧ boundedProductExpansion 𝒜.P (𝒜.k + 1) 𝒜.f extendedStep V' ∧
      (∀ ω, Good 𝒜.σ₁ extendedStep ω → Good 𝒜.σ₁ component2 fun i => ω (ι i)) ∧ (∀ o, IsCheapDecodable 𝒜.Γ c' (M o)) ∧
      (∀ o ω, M o ω ≤ c' * r o fun i => ω (ι i)) ∧
      (∀ ω, Good 𝒜.σ₁ extendedStep ω → ∑ o, M o ω ^ 2 ≤
        2 * ∑ o, ((r o fun i => ω (ι i)) * card H * (ld + 1)) ^ 2 + c' * (𝒜.z * 𝒜.σ₁)) ∧
      HasLocalProductExpansion (𝒜.next 1) c' (N + c' * N') (Good 𝒜.σ₁ extendedStep) V' fun ω (a : X → Λ' → 𝒜.W) =>
        indicator2 (q (fun i => ω (ι i)) (fun x l => a x (μ l)) ∧
          ∀ o, GroundRelation (permutationEdgeEndpoint fl) (fun _ => M o ω) fun v s => a (ε (o, v)) (cm v s)) := by
  classical
  refine ⟨c + (3 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 2000) + 4 * card H + card (H × G) + 20 +
    card H * (ld + 1 + 4 * β * card H) +
    card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) +
    8 * card H * (2 * β * card H) ^ 2, by omega, ?_⟩
  intro 𝒜 X X' R Λ _ _ _ _ ε component2 V q r slotLabel N N' hValid hk hEntropyBound hCoeffMem hExpansionBound hZEstimate h1 h2 hN' hst
  have := 𝒜.hz
  have hZOut := 𝒜.hz.out
  set L := card H * (ld + 1 + 4 * β * card H) with hL
  set n₁ := card H * (card H * card G * L + 4 * card H + 1) with hn₁
  set c₁ := 3 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 2000 with hc₁
  set K := 8 * card H * (2 * β * card H) ^ 2 with hK
  generalize hc' : c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ + K = c' at hZEstimate h2 ⊢
  have hX : card X = card X' * card H := by rw [← Fintype.card_prod]; exact (Fintype.card_congr ε).symm
  have hZLeGamma : 𝒜.z ≤ 𝒜.Γ.budget c' :=
    le_trans (le_trans (by simp) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ c'))) pow_le_budget
  have hD : 𝒜.𝓕.D = 𝒜.P.Frame2.D := hValid.1
  choose A hA hBound27 using hEntropyBound
  have hst' : HasLocalProductExpansion 𝒜 c N (Good 𝒜.σ₁ component2) V fun κ a => indicator2 (q κ a) * ∏ u : X' × Fin 𝒜.z × H,
      indicator2 ((u.2.1 : ℕ) < r u.1 κ → ∀ v t, a (ε (u.1, v)) (slotLabel v u.2 (true, t)) =
        a (ε (u.1, v + u.2.2)) (slotLabel (v + u.2.2) u.2 (false, t))) :=
    hst.congr fun κ a => by
      rw [prod_boolIndicator, indicator_mul]
      exact bool_indicator_congr ⟨fun h => ⟨h.1, fun o j => h.2 (o, j)⟩, fun h => ⟨h.1, fun u => h.2 u.1 u.2⟩⟩
  have hg : ∀ κ (a : X → Λ → 𝒜.W) (u : X' × Fin 𝒜.z × H),
      IsSplitGadget 𝒜.P.Frame2.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p ((u.2.1 : ℕ) < r u.1 κ → ∀ v t, a (ε (u.1, v)) (slotLabel v u.2 (true, t)) =
        a (ε (u.1, v + u.2.2)) (slotLabel (v + u.2.2) u.2 (false, t)))
      (fun s => if (u.2.1 : ℕ) < r u.1 κ then
        permutationContraction (𝓦 := 𝒜.currentFamily) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (slotLabel v u.2 t)) s else indicator2 (s = none)) := by
    intro κ a u
    by_cases hact : (u.2.1 : ℕ) < r u.1 κ
    · simp only [hact, ite_true, true_imp_iff]
      rw [← hD]
      exact hA u.2.2 fun v t => a (ε (u.1, v)) (slotLabel v u.2 t)
    · simp only [hact, ite_false, false_imp_iff]
      exact IsSplitGadget.trivial_extension2 _
  have h3 : card (X' × Fin 𝒜.z × H) ≤ 𝒜.nb := by
    refine le_trans ?_ h2
    rw [hX, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    calc card X' * (𝒜.z * card H) = card X' * card H * 𝒜.z := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hZLeGamma
  obtain ⟨V', hVPrimeSpec, hVPrimeSpec2⟩ := HasLocalProductExpansion.exists_power_series_correction (U := X' × Fin 𝒜.z × H) (B := Unit) hValid hk hCoeffMem q _ _
    (fun κ a u b => centeredMatrixOfCode ((u.2.1 : ℕ) < r u.1 κ)
      (permutationContraction (𝓦 := 𝒜.currentFamily) fl (A u.2.2) (fun v t => a (ε (u.1, v)) (slotLabel v u.2 t))) b)
    hg (fun κ a u s => by convert conditional_eq_sum_encoded_factors _ _ s) (fun κ a u b h0 h1 => encoded_factor_zero_of_both_bits _ _ h0 h1) h1
    (le_trans (Nat.mul_le_mul_left _ (budget_mono (by omega))) h2) h3 hst'
  have : Nonempty H := ⟨0⟩
  have hNextExpansion : HasLocalProductExpansion (𝒜.next 1) c N (Good 𝒜.σ₁ (extendedSlots component2 (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k))) V'
      fun ω (a : X → Λ → 𝒜.W) => indicator2 (q (fun i => ω (.inl i)) a) * ∏ _u : Unit, ∏ o : X',
        (fun x : H → Λ → 𝒜.W => ∏ j : Fin 𝒜.z × H, centeredMatrixOfCode ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (permutationContraction (𝓦 := (𝒜.next 1).currentFamily) fl (A j.2) fun v t => x v (slotLabel v j t)) fun t => ω (.inr ((o, j), t)))
          fun v => a (ε (o, v)) :=
    hVPrimeSpec2.congr fun ω a => by
      rw [Fintype.prod_unique, Fintype.prod_prod_type]
      rfl
  have hA' : ∀ q s v, (𝒜.next 1).currentFamily.FieldInequalityAt _ (A q s v) := hBound27
  have hPointwise : ∀ o (ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F),
      ∑ i, activeChoiceLoad β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds2 𝒜.z H => ω (.inr ((o, i.1), i.2))) i ≤
        c' * r o fun i => ω (.inl i) :=
    fun o ω => (sum_active_choice_load_le _).trans (Nat.mul_le_mul_right _ (by omega))
  have hGammaSpec : ∀ (_ : Unit) o v (s : (H × G) × Fin 𝒜.z), IsCheapDecodable 𝒜.Γ c₁ fun ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F =>
      (∃ b, permutationEdgeEndpoint fl s.1 b = v) ∧ (s.2 : ℕ) <
        ∑ i, activeChoiceLoad β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds2 𝒜.z H => ω (.inr ((o, i.1), i.2))) i := by
    intro _ o v s
    refine ((decodable_total_weight (β := β) (ld := ld) ((hExpansionBound o).comp Sum.inl)
      (fun i : UniformBounds2 𝒜.z H => Sum.inr ((o, i.1), i.2))).map fun n => (∃ b, permutationEdgeEndpoint fl s.1 b = v) ∧ (s.2 : ℕ) < n).mono ?_
    omega
  have hIndexSpec : ∀ (_ : Unit) o v (i : UniformBounds2 𝒜.z H ⊕ Option (Fin 𝒜.z × H)),
      IsCheapDecodable 𝒜.Γ c₁ fun ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F =>
        choiceLocalFactor (𝓦 := (𝒜.next 1).currentFamily) fl A slotLabel (r o fun i => ω (.inl i)) (fun i : UniformBounds2 𝒜.z H => ω (.inr ((o, i.1), i.2))) v i := by
    intro _ o v i
    refine (decodable_operator (𝓦 := (𝒜.next 1).currentFamily) (β := β) (ld := ld) ((hExpansionBound o).comp Sum.inl) (fun i : UniformBounds2 𝒜.z H => Sum.inr ((o, i.1), i.2)) fl A slotLabel v i).mono ?_
    omega
  have hUnitPointwise : ∀ (_ : Unit) o (ω : R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F),
      HasLinkedLocalExpansion (𝓦 := (𝒜.next 1).currentFamily) (card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) *
               ((r o fun i => ω (.inl i)) + 1)) (permutationEdgeEndpoint fl)
        (fun _ => ∑ i, activeChoiceLoad β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds2 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
        (fun x : H → Λ → 𝒜.W => ∏ j : Fin 𝒜.z × H, centeredMatrixOfCode ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (permutationContraction (𝓦 := (𝒜.next 1).currentFamily) fl (A j.2) fun v t => x v (slotLabel v j t)) fun t => ω (.inr ((o, j), t)))
        (id : (H × G) × Fin 𝒜.z → _)
        (fun v (s : (H × G) × Fin 𝒜.z) => (∃ b, permutationEdgeEndpoint fl s.1 b = v) ∧ (s.2 : ℕ) <
          ∑ i, activeChoiceLoad β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds2 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
        (choiceLocalFactor (𝓦 := (𝒜.next 1).currentFamily) fl A slotLabel (r o fun i => ω (.inl i))
          fun i : UniformBounds2 𝒜.z H => ω (.inr ((o, i.1), i.2))) :=
    fun _ o ω => encoded_product_linked_expansion (𝓦 := (𝒜.next 1).currentFamily) (r := r o fun i => ω (.inl i)) fl A hA' slotLabel
      (fun i : UniformBounds2 𝒜.z H => ω (.inr ((o, i.1), i.2))) ((hPointwise o ω).trans (hZEstimate o _))
  have hU : Condition 𝒜.z (2 * card H + card (H × G) + 10) ((H × G) × Fin 𝒜.z) := block_pair_fin_card_bound
  have hC : Condition 𝒜.z (2 * card H + card (H × G) + 10) (UniformBounds2 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) := block_slots_sum_option_bound
  have hrw := HasLocalProductExpansion.expand_linked_factors (𝒜 := 𝒜.next 1) (Q := Unit) (LocalIndex := X') (Index9 := H) (P := H × G) (en := permutationEdgeEndpoint fl)
    (U := (H × G) × Fin 𝒜.z) (C' := UniformBounds2 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (c₁ := c₁)
    (c₂ := 2 * card H + card (H × G) + 10)
    (N' := card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) * N')
    hU hC (fun _ v o => ε (o, v)) (fun _ v o o' e => by simpa using ε.injective e) id
    (m := fun _ o ω => card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) *
      ((r o fun i => ω (.inl i)) + 1))
    (ld := fun _ o ω _ => ∑ i, activeChoiceLoad β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds2 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
    (g := fun _ o ω (x : H → Λ → 𝒜.W) => ∏ j : Fin 𝒜.z × H, centeredMatrixOfCode ((j.1 : ℕ) < r o fun i => ω (.inl i))
          (permutationContraction (𝓦 := (𝒜.next 1).currentFamily) fl (A j.2) fun v t => x v (slotLabel v j t)) fun t => ω (.inr ((o, j), t)))
    (lv := fun _ o ω v (s : (H × G) × Fin 𝒜.z) => (∃ b, permutationEdgeEndpoint fl s.1 b = v) ∧ (s.2 : ℕ) <
          ∑ i, activeChoiceLoad β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds2 𝒜.z H => ω (.inr ((o, i.1), i.2))) i)
    (op' := fun _ o ω => choiceLocalFactor (𝓦 := (𝒜.next 1).currentFamily) fl A slotLabel (r o fun i => ω (.inl i))
          fun i : UniformBounds2 𝒜.z H => ω (.inr ((o, i.1), i.2)))
    (shareChannel := fun ω (a : X → Λ → 𝒜.W) => indicator2 (q (fun i => ω (.inl i)) a))
    (V := V') (c := c) (N := N) (TaggedIndex := Good 𝒜.σ₁ (extendedSlots component2 (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k)))
    hGammaSpec hIndexSpec hUnitPointwise (fun ω hω => by
      rw [Fintype.sum_unique, ← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (hN' _ (Good.restrict_inl hω))) hNextExpansion
  have hCardPolyLeC : card H * (card H * card G * (card H * (ld + 1 + 4 * β * card H)) + 4 * card H + 1) ≤ c' := by
    rw [← hc', hn₁, hL]; omega
  refine ⟨R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit), Λ ⊕ (Unit × H) × ((H × G) × Fin 𝒜.z), inferInstance,
    inferInstance, extendedSlots component2 (X' × Fin 𝒜.z × H) (𝒜.P.i₀ + 𝒜.k), V', Sum.inl, Sum.inl,
    fun o ω => ∑ i, activeChoiceLoad β ld (r o fun i => ω (.inl i)) (fun i : UniformBounds2 𝒜.z H => ω (.inr ((o, i.1), i.2))) i,
    fun v s => .inr (((), v), s), ?_, hVPrimeSpec, fun ω hω => Good.restrict_inl hω, fun o => ?_, fun o ω => hPointwise o ω,
    fun ω hω => ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_unit, hX]
    apply le_of_eq; ring
  · refine (decodable_total_weight (β := β) (ld := ld) ((hExpansionBound o).comp Sum.inl)
      (fun i : UniformBounds2 𝒜.z H => Sum.inr ((o, i.1), i.2))).mono ?_
    omega
  · refine (sum_sq_load_le (β := β) (ld := ld) hω (fun o => r o fun i => ω (.inl i))
      fun o => le_trans (Nat.le_mul_of_pos_left _ (by omega)) (hZEstimate o _)).trans ?_
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  · refine (hrw.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hCardPolyLeC) _)).congr fun ω a => ?_
    · rw [show card (Unit × H) = card H by simp]; omega
    · rw [indicator_mul]
      exact bool_indicator_congr ⟨fun h => ⟨h.1, fun _ o => h.2 o⟩, fun h => ⟨h.1, fun o => h.2 () o⟩⟩

end FiniteGroupSums

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
