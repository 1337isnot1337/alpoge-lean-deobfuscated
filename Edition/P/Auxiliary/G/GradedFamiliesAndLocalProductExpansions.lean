/- Reading edition
Defines graded families of bounded Laurent polynomial functions, expansion contexts, and
local product expansions over budget-decodable state maps. Proves monotonicity,
reindexing, counting and placement lemmas that feed a one-step expansion advance.
-/

module

public import P.Auxiliary.L.LocalFactorNetworksAndRouting

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

structure GradedFunctionFamily where
  W : Type
  [one_le_I_two : Fintype W] [alpha_add_three_le_two_pow_I_two : Zero W]
  FieldInequalityAt : ℕ → ∀ Λ : Type, ((Λ → W) → LaurentPoly) → Prop
  reindex2 : ∀ {i Λ Λ' f}, FieldInequalityAt i Λ f → ∀ r : Λ → Option Λ', FieldInequalityAt i Λ' fun a => f fun j => (r j).elim 0 a
  eq : ∀ {i Λ} (j k : Λ), FieldInequalityAt i Λ fun a => indicator2 (a j = a k)
  constantLift : ∀ {i Λ} (c : LaurentPoly), c = 0 ∨ c = 1 → FieldInequalityAt i Λ fun _ => c
  mono : ∀ {i i' Λ f}, i ≤ i' → FieldInequalityAt i Λ f → FieldInequalityAt i' Λ f
  D : ℕ
  degree15 : ℕ
  lw : ℕ
  varsInRange : ∀ {i Λ f}, FieldInequalityAt i Λ f → ∀ a, VarsInRange 0 i (f a)
  norm2 : ∀ {i Λ f}, FieldInequalityAt i Λ f → ∀ a, norm2 D (f a) ≤ 2 ^ degree15
  card : card W ≤ 2 ^ lw
attribute [instance] GradedFunctionFamily.one_le_I_two GradedFunctionFamily.alpha_add_three_le_two_pow_I_two
abbrev GradedFunctionFamily.at (𝓕 : GradedFunctionFamily) (i : ℕ) : LocalFunctionFamily := ⟨𝓕.W, 𝓕.FieldInequalityAt i, 𝓕.reindex2, 𝓕.eq, 𝓕.constantLift⟩

structure ExpansionContext where
  𝓕 : GradedFunctionFamily
  ExtraInput : Type
  [fin : Fintype ExtraInput]
  z : ℕ
  [hz : Fact (2 ≤ z)]
  Γ : ValueContext (Fin z) z
  P : ProductExpansionParams
  p : GadgetParams
  k : ℕ
  km : ℕ
  σ₁ : ℕ
  nb : ℕ
  f : (ExtraInput → 𝓕.W) → LaurentPoly
attribute [instance] ExpansionContext.hz ExpansionContext.fin
abbrev ExpansionContext.currentFamily (𝒜 : ExpansionContext) : LocalFunctionFamily := 𝒜.𝓕.at (𝒜.P.i₀ + 𝒜.k)
abbrev ExpansionContext.W (𝒜 : ExpansionContext) := 𝒜.𝓕.W
abbrev ExpansionContext.FieldInequalityAt (𝒜 : ExpansionContext) := 𝒜.𝓕.FieldInequalityAt (𝒜.P.i₀ + 𝒜.k)
abbrev ExpansionContext.up (𝒜 : ExpansionContext) (c : ℕ) : ExpansionContext := { 𝒜 with Γ := 𝒜.Γ.up c }
abbrev ExpansionContext.next (𝒜 : ExpansionContext) (e : ℕ) : ExpansionContext := { 𝒜 with k := 𝒜.k + e }
def ExpansionContext.withinBounds (𝒜 : ExpansionContext) : Prop := 𝒜.𝓕.D = 𝒜.P.Frame2.D ∧ 𝒜.P.Frame2.Flat 𝒜.P.i₀ (𝒜.P.i₀ + 𝒜.km) 𝒜.P.h ∧
  𝒜.P.c + 𝒜.P.Q * 𝒜.nb * (𝒜.𝓕.lw + 𝒜.𝓕.degree15 + 𝒜.p.m + 3) + 𝒜.P.Frame2.s ≤ 𝒜.P.h ∧ 𝒜.p.AdmissibleScale 𝒜.P.h (𝒜.P.Q *
      𝒜.nb) 𝒜.P.σ
def Good {R : Type} [Fintype R] (σ₁ : ℕ) (component2 : R → Option (ℕ × Bool)) (κ : R → F) : Prop := ∀ j,
    left_independent_input_proof component2 κ j ≤ σ₁

variable {𝒜 : ExpansionContext} {X X' R R' Λ : Type} [Fintype X] [Fintype X'] [Fintype R] [Fintype R'] [Fintype
    Λ]
  {c c' N N' : ℕ}

def HasLocalProductExpansion (𝒜 : ExpansionContext) (c N : ℕ) (TaggedIndex : (R → F) → Prop) (V : (R → F) → (𝒜.ExtraInput → 𝒜.W) → LaurentPoly)
    (shareChannel : (R → F) → (X → Λ → 𝒜.W) → LaurentPoly) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (st : X → Λ → (R → F) → Option (Option 𝒜.ExtraInput))
    (op : X → C → (R → F) → (Λ → 𝒜.W) → LaurentPoly), card Λ ≤ 𝒜.Γ.budget c ∧ card C ≤ 𝒜.Γ.budget c ∧
    (∀ v i, IsBudgetDecodable 𝒜.Γ c (st v i)) ∧ (∀ v j, IsBudgetDecodable 𝒜.Γ c (op v j)) ∧ (∀ v j κ, 𝒜.FieldInequalityAt _ (op v j κ)) ∧
    (∀ κ, TaggedIndex κ → ∑ v, (countSatisfying (st v · κ ≠ none) + countSatisfying (op v · κ ≠ 1)) ≤ N) ∧
    (∀ κ o, ∃! p : X × Λ, st p.1 p.2 κ = some (some o)) ∧
    ∀ κ x, V κ x = ∑ a : X → Λ → 𝒜.W,
      (∏ v, indicator2 (∀ i, IsSaturated2 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * shareChannel κ a

variable {shareChannel : (R → F) → (X → Λ → 𝒜.W) → LaurentPoly} {TaggedIndex : (R → F) → Prop} {V : (R → F) → (𝒜.ExtraInput → 𝒜.W) → LaurentPoly}
lemma HasLocalProductExpansion.mono (h : HasLocalProductExpansion 𝒜 c N TaggedIndex V shareChannel) (hc : c ≤ c') (hN : N ≤ N') : HasLocalProductExpansion 𝒜 c' N' TaggedIndex V shareChannel := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨C, _, st, op, h1.trans (budget_mono hc), h2.trans (budget_mono hc), fun v i => (h3 v i).mono hc,
    fun v j => (h4 v j).mono hc, h5, fun κ hκ => (h6 κ hκ).trans hN, h7⟩
lemma HasLocalProductExpansion.up (h : HasLocalProductExpansion 𝒜 c N TaggedIndex V shareChannel) : HasLocalProductExpansion (𝒜.up c) 0 N TaggedIndex V shareChannel := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5⟩ := h
  exact ⟨C, _, st, op, h1.trans (by simp [ValueContext.up, ValueContext.budget]), h2.trans (by simp [ValueContext.up, ValueContext.budget]),
      fun v i => (h3 v i).up, fun v j => (h4 v j).up, h5⟩
lemma HasLocalProductExpansion.congr (h : HasLocalProductExpansion 𝒜 c N TaggedIndex V shareChannel) {channel} (e : ∀ ω a, channel ω a = shareChannel ω a) : HasLocalProductExpansion 𝒜 c N TaggedIndex V channel := by
  exact funext₂ e ▸ h
lemma Good.restrict_inl {σ₁ : ℕ} {component2 : R → Option (ℕ × Bool)} {extendedStep : R' → Option (ℕ × Bool)} {ω : R ⊕ R' →
    F}
    (h : Good σ₁ (Sum.elim component2 extendedStep) ω) : Good σ₁ component2 fun r => ω (.inl r) := by
  exact fun j => le_trans (by
    unfold left_independent_input_proof; exact card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr)
        Sum.inl_injective.injOn) (h j)
lemma Good.topPath (σ₁ : ℕ) (component2 : R → Option (ℕ × Bool)) : Good σ₁ component2 0 := by
  intro j; simp [left_independent_input_proof]

private lemma norm_indicator_product_le {𝓕 : GradedFunctionFamily} {i : ℕ} {C : Type} [Fintype C] (t : X → Prop) (q : Prop)
    (op : X → C → (Λ → 𝓕.W) → LaurentPoly) (h : ∀ v j, 𝓕.FieldInequalityAt i _ (op v j)) (a : X → Λ → 𝓕.W) :
    norm2 𝓕.D ((∏ v, indicator2 (t v) * ∏ j, op v j (a v)) * indicator2 q) ≤ 2 ^ (card X * card C * 𝓕.degree15) := by
  have hp : ∀ {ι : Type} [Fintype ι] (f : ι → LaurentPoly) (b : ℝ), (∀ i, norm2 𝓕.D (f i) ≤ b) →
      norm2 𝓕.D (∏ i, f i) ≤ b ^ card ι := fun f b h =>
    (norm_prod_le _ _).trans ((prod_le_prod₀ (fun i _ => normOf_nonneg _ _) fun i _ => h i).trans_eq
        (by simp))
  rw [pow_mul', pow_mul']
  refine norm_mul_le2.trans ((mul_le_of_le_one_right (normOf_nonneg _ _) (norm_indicator_le_one q)).trans ?_)
  exact hp _ _ fun v => norm_mul_le2.trans ((mul_le_of_le_one_left (normOf_nonneg _ _) (norm_indicator_le_one
      _)).trans
    (hp _ _ fun j => 𝓕.norm2 (h v j) (a v)))

private lemma assignment_card_product_le (𝓕 : GradedFunctionFamily) :
    card (R → F) * card (X → Λ → 𝓕.W) ≤ 2 ^ (card R + card X * card Λ * 𝓕.lw) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, pow_add]
  refine Nat.mul_le_mul (by simp) ?_
  calc (card 𝓕.W ^ card Λ) ^ card X ≤ ((2 ^ 𝓕.lw) ^ card Λ) ^ card X := by gcongr; exact 𝓕.card
    _ = _ := by rw [← pow_mul, ← pow_mul]; ring

theorem HasLocalProductExpansion.exists_power_series_correction {U B : Type} [Fintype U] [Fintype B] {component2 : R → Option (ℕ × Bool)} (ok : 𝒜.withinBounds) (hk
    : 𝒜.k < 𝒜.km)
    (hR : boundedProductExpansion 𝒜.P 𝒜.k 𝒜.f component2 V) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (I : (R → F) → (X → Λ → 𝒜.W)
        → U → Prop)
    (g : (R → F) → (X → Λ → 𝒜.W) → U → TriState → LaurentPoly) (g' : (R → F) → (X → Λ → 𝒜.W) → U → (Bool ⊕ B → F)
        → LaurentPoly)
    (hg : ∀ κ a u, IsSplitGadget 𝒜.P.Frame2.D (𝒜.P.i₀ + 𝒜.k) 𝒜.p (I κ a u) (g κ a u))
    (hg' : ∀ κ a u s, g κ a u s = ∑ b : Bool ⊕ B → F, indicator2 (∀ c, b (.inl c) = indicator2 (s = some c)) * g'
        κ a u b)
    (hz : ∀ κ a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ a u b = 0)
    (h1 : card R ≤ 𝒜.nb) (h2 : card X * 𝒜.Γ.budget c ≤ 𝒜.nb) (h3 : card U ≤ 𝒜.nb)
    (h : HasLocalProductExpansion 𝒜 c N (Good 𝒜.σ₁ component2) V fun κ a => indicator2 (q κ a) * ∏ u, indicator2 (I κ a u)) :
    ∃ V', boundedProductExpansion 𝒜.P (𝒜.k + 1) (R := R ⊕ U × (Bool ⊕ B)) 𝒜.f
        (Sum.elim component2 fun r => r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none) V' ∧
      HasLocalProductExpansion (𝒜.next 1) c N (Good 𝒜.σ₁ (Sum.elim component2 fun r : U × (Bool ⊕ B) =>
        r.2.elim (fun c => some (𝒜.P.i₀ + 𝒜.k, c)) fun _ => none)) V'
        fun ω a => indicator2 (q (fun r => ω (.inl r)) a) * ∏ u, g' (fun r => ω (.inl r)) a u fun b => ω
            (.inr (u, b)) := by
  obtain ⟨C, _, st, op, hFirstProp, h2', hThirdProp, hFourthProp, h5, h6, h7, hLabelCardLeEightSq⟩ := h
  refine ⟨_, hR.exists_power_series_correction (m := 𝒜.nb * (1 + 𝒜.𝓕.lw + 𝒜.𝓕.degree15)) (ok.2.1.sub2 le_rfl (by omega) (by omega))
    (fun κ x a => (∏ v, indicator2 (∀ i, IsSaturated2 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * indicator2 (q κ a))
    (fun κ _ => I κ) (fun κ _ => g κ) (fun κ _ => g' κ)
    (fun κ x => by simp only [hLabelCardLeEightSq, mul_assoc])
    (fun κ x a => (VarsInRange.abelianProd fun v _ => (IsSign.indicator2 _).varsInRange.mul (VarsInRange.abelianProd fun j _ => 𝒜.𝓕.varsInRange (h5 v j κ) (a
        v))).mul
      (IsSign.indicator2 _).varsInRange) (fun x => ?_) (fun κ _ => hg κ) (fun κ _ => hg' κ) (fun κ _ => hz κ) h3
    (le_of_eq_of_le (by ring) ok.2.2.1) ok.2.2.2, C, _, fun v i ω => st v i fun r => ω (.inl r),
    fun v j ω => op v j fun r => ω (.inl r), hFirstProp, h2', fun v i => CoordPolynomial.comp (hThirdProp v i) Sum.inl,
    fun v j => CoordPolynomial.comp (hFourthProp v j) Sum.inl, fun v j κ => 𝒜.𝓕.mono (Nat.le_succ _) (h5 v j _),
    fun κ hκ => h6 _ hκ.restrict_inl, fun κ o => h7 _ o, fun ω x => by simp only [mul_assoc]⟩
  rw [← ok.1]
  refine (sum_le_sum fun κ _ => sum_le_sum fun a _ =>
    norm_indicator_product_le _ _ (fun v j => op v j κ) (fun v j => h5 v j κ) a).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (c := (2 : ℝ) ^ (card R + card X * card Λ * 𝒜.𝓕.lw))
    (by exact_mod_cast assignment_card_product_le 𝒜.𝓕) (by positivity)).trans ?_
  rw [← pow_add]
  refine pow_le_pow_right₀ one_le_two ?_
  have := Nat.add_le_add (Nat.add_le_add h1 (Nat.mul_le_mul_right 𝒜.𝓕.lw ((Nat.mul_le_mul_left _
      hFirstProp).trans h2)))
    (Nat.mul_le_mul_right 𝒜.𝓕.degree15 ((Nat.mul_le_mul_left _ h2').trans h2))
  linarith

lemma count_prod2 {α β : Type} [Fintype α] [Fintype β] (p : α × β → Prop) : countSatisfying p = ∑ a, countSatisfying fun b => p
    (a, b) := by
  simp only [count_eq_sum_indicator, Fintype.sum_prod_type]
lemma count_sum2 {α β : Type} [Fintype α] [Fintype β] (p : α ⊕ β → Prop) :
    countSatisfying p = countSatisfying (fun a => p (.inl a)) + countSatisfying fun b => p (.inr b) := by
  simp only [count_eq_sum_indicator, Fintype.sum_sum_type]
lemma count_mono2 {α : Type} [Fintype α] {p q : α → Prop} (h : ∀ a, p a → q a) : countSatisfying p ≤ countSatisfying q := by
  exact count_le_of_surjective_on id fun a ha => ⟨a, h a ha, rfl⟩

lemma sum_product_of_injective_placement {Y S U : Type} [Fintype Y] [Fintype S] [Fintype U] {W : Type} [Fintype W] [Inhabited W]
    (d : W)
    (pl : Y → X × S) (hi : pl.Injective) (T : Y → (U → W) → LaurentPoly) (T' : X × S → (U → W) → LaurentPoly)
    (h1 : ∀ y, T' (pl y) = T y) (h2 : ∀ s, (¬ ∃ y, pl y = s) → ∀ w, T' s w = indicator2 (∀ u, w u = d))
    (G : (Y → U → W) → LaurentPoly) : ∑ a : Y → U → W, (∏ y, T y (a y)) * G a = ∑ a : X → S × U → W,
      (∏ x, ∏ s, T' (x, s) fun u => a x (s, u)) * G fun y u => a (pl y).1 ((pl y).2, u) := by
  conv_rhs => rw [sum_curry_prod]
  rw [← sum_indicator_injective_extend (fun _ => d) pl hi]
  refine Fintype.sum_congr _ _ fun b => ?_
  show _ = (∏ x, ∏ s, T' (x, s) (b (x, s))) * G fun y => b (pl y)
  rw [← Fintype.prod_prod_type', Fintype.prod_of_injective pl hi (fun y => T y (b (pl y)))
    (fun p => if ∃ y, pl y = p then T' p (b p) else 1) (fun p hp => if_neg hp)
    fun y => by rw [if_pos ⟨y, rfl⟩, h1], ← prod_boolIndicator, ← mul_assoc, ← prod_mul_distrib]
  congr 1
  refine Fintype.prod_congr _ _ fun p => ?_
  by_cases hp : ∃ y, pl y = p
  · simp [hp]
  · simp [hp, h2 p hp, funext_iff]
lemma sum_le_of_injective_placement {Y S : Type} [Fintype Y] [Fintype S] (pl : Y → X × S) (hi : pl.Injective) (m : Y → ℕ)
    (m' : X → S → ℕ) (h1 : ∀ y, m' (pl y).1 (pl y).2 ≤ m y) (h2 : ∀ x s, (¬ ∃ y, pl y = (x, s)) →
        m' x s = 0) :
    ∑ x, ∑ s, m' x s ≤ ∑ y, m y := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective pl hi (fun y => m' (pl y).1 (pl y).2) (fun p => m' p.1 p.2)
    (fun p hp => h2 _ _ fun ⟨y, e⟩ => hp ⟨y, e⟩) fun _ => rfl).symm.trans_le ?_
  exact sum_le_sum fun y _ => h1 y

lemma HasLocalProductExpansion.stageFactor {S : Type} [Fintype S] (h : HasLocalProductExpansion 𝒜 c N TaggedIndex V shareChannel) (pl : (R → F) → X → X' × S)
    (cand : X' × S → X) (hc : ∀ ω x, cand (pl ω x) = x) (ho : ∀ y, IsCheapDecodable 𝒜.Γ c' fun ω => pl ω (cand y)
        = y) :
    HasLocalProductExpansion 𝒜 (card S + c + 2 * c' + 414) N TaggedIndex V fun ω (a : X' → S × Λ → 𝒜.W) =>
      shareChannel ω fun x l => a (pl ω x).1 ((pl ω x).2, l) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6, h7, hLabelCardLeEightSq⟩ := h
  have hi : ∀ ω, (pl ω).Injective := fun ω a b e => by rw [← hc ω a, e, hc]
  haveI : Inhabited 𝒜.W := ⟨0⟩
  refine ⟨S × C, inferInstance, fun v p ω => @ite _ (pl ω (cand (v, p.1)) = (v, p.1))
      (Classical.propDecidable _)
      (st (cand (v, p.1)) p.2 ω) none,
    fun v p ω => @ite _ (pl ω (cand (v, p.1)) = (v, p.1)) (Classical.propDecidable _)
      (fun b : S × Λ → 𝒜.W => op (cand (v, p.1)) p.2 ω fun l => b (p.1, l)) fun _ => 1, ?_, ?_, ?_,
          ?_, ?_, ?_, ?_, ?_⟩
  · exact (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul_left _ h1).trans ((mul_budget_le _).trans (budget_mono
      (by omega))))
  · exact (Fintype.card_prod _ _).trans_le ((Nat.mul_le_mul_left _ h2).trans ((mul_budget_le _).trans (budget_mono
      (by omega))))
  · exact fun v p => ((h3 (cand (v, p.1)) p.2).ite_guard (ho (v, p.1)) id none).mono (by omega)
  · exact fun v p => ((h4 (cand (v, p.1)) p.2).ite_guard (ho (v, p.1))
      (fun f (b : S × Λ → 𝒜.W) => f fun l => b (p.1, l)) fun _ => 1).mono (by omega)
  · intro v p κ; dsimp only; split_ifs
    exacts [𝒜.𝓕.reindex2 (h5 (cand (v, p.1)) p.2 κ) fun l => some (p.1, l), 𝒜.𝓕.constantLift 1 (Or.inr rfl)]
  · intro κ hκ
    simp only [count_prod2, ← sum_add_distrib]
    refine (sum_le_of_injective_placement (pl κ) (hi κ) (fun y => countSatisfying (st y · κ ≠ none) + countSatisfying (op y · κ ≠ 1)) _ (fun y =>
        ?_)
      fun x s hn => ?_).trans (h6 κ hκ)
    · simp only [Prod.mk.eta, hc, if_true]
      exact Nat.add_le_add le_rfl (count_mono2 fun j hj e => hj (by rw [e]; rfl))
    · simp [show ¬ pl κ (cand (x, s)) = (x, s) from fun e => hn ⟨_, e⟩, funext_iff]
  · intro κ o
    obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
    refine ⟨((pl κ x).1, (pl κ x).2, l), by simp [hc, e], fun ⟨x', s, l'⟩ e' => ?_⟩
    by_cases hx : pl κ (cand (x', s)) = (x', s)
    · cases u (cand (x', s), l') (by simpa [hx] using e'); rw [hx]
    · simp [hx] at e'
  · intro κ x
    refine (hLabelCardLeEightSq κ x).trans ((sum_product_of_injective_placement (0 : 𝒜.W) (pl κ) (hi κ)
      (fun v w => indicator2 (∀ i, IsSaturated2 x (st v i κ) (w i)) * ∏ j, op v j κ w)
      (fun p w => if pl κ (cand p) = p then indicator2 (∀ i, IsSaturated2 x (st (cand p) i κ) (w i)) * ∏ j, op
          (cand p) j κ w
        else indicator2 (∀ u, w u = 0)) (fun y => by simp [hc]) (fun p hp w => if_neg fun e => hp ⟨_, e⟩)
      (shareChannel κ)).trans ?_)
    refine Fintype.sum_congr _ _ fun a => congrArg (· * _) (Fintype.prod_congr _ _ fun v => ?_)
    simp only [Prod.forall, Fintype.prod_prod_type]
    conv_rhs => rw [← prod_boolIndicator, ← prod_mul_distrib]
    refine Fintype.prod_congr _ _ fun s => ?_
    by_cases hs : pl κ (cand (v, s)) = (v, s) <;> simp [hs, IsSaturated2]

variable {Q LocalIndex Index9 P : Type} [Fintype Q] [Fintype LocalIndex] [Fintype Index9] [Fintype P] {en : P → Bool → Index9}
    {c₁ c₂ : ℕ}
def HasLocalAuxiliaryExpansion {𝓦 : LocalFunctionFamily} {Λ U C : Type} [Fintype U] [Fintype C] (N : ℕ) (g : (Index9 → Λ → 𝓦.W) → LaurentPoly)
    (g' : (Index9 → Λ ⊕ U → 𝓦.W) → Prop) (lv : Index9 → U → Prop) (op : Index9 → C → (Λ ⊕ U → 𝓦.W) → LaurentPoly) : Prop
        :=
  (∀ v c, 𝓦.FieldInequalityAt _ (op v c)) ∧ ∑ v, (countSatisfying (lv v) + countSatisfying (op v · ≠ 1)) ≤ N ∧
    ∀ x, g x = ∑ y : Index9 → U → 𝓦.W, (∏ v, indicator2 (∀ u, ¬ lv v u → y v u = 0) *
      ∏ c, op v c (Sum.elim (x v) (y v))) * indicator2 (g' fun v => Sum.elim (x v) (y v))
lemma HasLocalProductExpansion.expand_local_factors {U C' : Type} [Fintype U] [Fintype C'] (hU : Condition 𝒜.z c₂ U) (hC : Condition 𝒜.z c₂ C')
    (shiftedTeich : Q → Index9 → LocalIndex → X) (hWitness : ∀ q v, (shiftedTeich q v).Injective)
    {g : Q → LocalIndex → (R → F) → (Index9 → Λ → 𝒜.W) → LaurentPoly} {g' : Q → LocalIndex → (R → F) → (Index9 → Λ ⊕ U → 𝒜.W) → Prop}
    {m : Q → LocalIndex → (R → F) → ℕ}
    {lv : Q → LocalIndex → (R → F) → Index9 → U → Prop} {op' : Q → LocalIndex → (R → F) → Index9 → C' → (Λ ⊕ U → 𝒜.W) → LaurentPoly}
    (one_le_I_one : ∀ q o v u, IsCheapDecodable 𝒜.Γ c₁ (lv q o · v u)) (three_le_two_pow_I_one : ∀ q o v u, IsCheapDecodable 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, HasLocalAuxiliaryExpansion (𝓦 := 𝒜.currentFamily) (m q o ω) (g q o ω) (g' q o ω) (lv q o ω) (op' q o ω))
    (hm : ∀ ω, TaggedIndex ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : HasLocalProductExpansion 𝒜 c N TaggedIndex V fun ω a => shareChannel ω a * ∏ q, ∏ o, g q o ω fun v => a (shiftedTeich q v o)) :
    HasLocalProductExpansion 𝒜 (c + card (Q × Index9) + c₁ + c₂ + 2) (N + N') TaggedIndex V
      fun ω (a : X → Λ ⊕ (Q × Index9) × U → 𝒜.W) => shareChannel ω (fun x l => a x (.inl l)) *
        indicator2 (∀ q o, g' q o ω fun v l => a (shiftedTeich q v o) (l.map id ((q, v), ·))) := by
  obtain ⟨C, _, st, op, h1, h2, h3, h4, h5, h6, h7, hLabelCardLeEightSq⟩ := h
  obtain ⟨pl, hp⟩ : ∃ pl : (Q × LocalIndex) × Index9 → X × (Q × Index9), ∀ y, pl y = (shiftedTeich y.1.1 y.2 y.1.2, y.1.1,
      y.2) :=
    ⟨_, fun _ => rfl⟩
  have hi : pl.Injective := by
    rintro ⟨⟨q, o⟩, v⟩ ⟨⟨q', o'⟩, v'⟩ e
    simp only [hp, Prod.mk.injEq] at e
    obtain ⟨e1, rfl, rfl⟩ := e
    rw [hWitness q v e1]
  let levelExtension := Function.extend pl (fun y u ω => lv y.1.1 y.1.2 ω y.2 u) fun _ _ _ => False
  let iteratedDerivation := Function.extend pl (fun y j ω => op' y.1.1 y.1.2 ω y.2 j) fun _ _ _ _ => 1
  have hL : ∀ p, (∀ u, IsCheapDecodable 𝒜.Γ c₁ (levelExtension p u)) ∧ (∀ j, IsCheapDecodable 𝒜.Γ c₁ (iteratedDerivation p j)) ∧ ∀ j ω, 𝒜.FieldInequalityAt _ (iteratedDerivation p j
      ω) := by
    intro p; by_cases hp' : ∃ y, pl y = p
    · obtain ⟨y, rfl⟩ := hp'; simp only [levelExtension, iteratedDerivation, hi.extend_apply]
      exact ⟨one_le_I_one _ _ _, three_le_two_pow_I_one _ _ _, fun j ω => (hg _ _ ω).1 _ j⟩
    · simp only [levelExtension, iteratedDerivation, Function.extend_apply' _ _ _ hp']
      exact ⟨fun _ => IsCheapDecodable.const _, fun _ => IsCheapDecodable.const _, fun _ _ => 𝒜.𝓕.constantLift 1 (Or.inr rfl)⟩
  have hc1 : ∀ (A B : Type) [Fintype A] [Fintype B], card A ≤ 𝒜.Γ.budget c → Condition 𝒜.z c₂ B →
      card (A ⊕ (Q × Index9) × B) ≤ 𝒜.Γ.budget (c + card (Q × Index9) + c₁ + c₂ + 2) := fun A B _ _ hA hB =>
    Fintype.card_sum.trans_le ((add_le_budget hA (le_trans ((Condition.constantLift (Q × Index9)).abelianProd hB) pow_le_budget)).trans (budget_mono (by
        omega)))
  refine ⟨C ⊕ (Q × Index9) × C', inferInstance,
    fun x => Sum.elim (st x) fun p ω => if levelExtension (x, p.1) p.2 ω then some none else none,
    fun x => Sum.elim (fun j ω b => op x j ω fun l => b (.inl l))
      fun p ω b => iteratedDerivation (x, p.1) p.2 ω fun l => b (l.map id (p.1, ·)),
    hc1 _ _ h1 hU, hc1 _ _ h2 hC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x (l | p)
    · exact (h3 x l).mono (by omega)
    · exact (((hL _).1 p.2).map fun b => if b then some none else none).of_cheap_decodable.mono
        (by omega)
  · rintro x (j | p)
    · exact IsBudgetDecodable.mono (CoordPolynomial.map (h4 x j) fun f (b : Λ ⊕ (Q × Index9) × U → 𝒜.W) => f fun l => b (.inl l))
        (by omega)
    · exact (((hL _).2.1 p.2).map fun f (b : Λ ⊕ (Q × Index9) × U → 𝒜.W) =>
        f fun l => b (l.map id (p.1, ·))).of_cheap_decodable.mono (by omega)
  · rintro x (j | p) κ
    · exact 𝒜.𝓕.reindex2 (h5 x j κ) fun l => some (Sum.inl l)
    · exact 𝒜.𝓕.reindex2 ((hL _).2.2 p.2 κ) fun l => some (l.map id (p.1, ·))
  · intro κ hκ
    refine (sum_le_sum fun x _ => (?_ : _ ≤ (countSatisfying (st x · κ ≠ none) + countSatisfying (op x · κ ≠ 1)) +
      ∑ indexMap2, (countSatisfying (levelExtension (x, indexMap2) · κ) + countSatisfying (iteratedDerivation (x, indexMap2) · κ ≠ 1)))).trans ?_
    · simp only [count_sum2, count_prod2, Sum.elim_inl, Sum.elim_inr, ne_eq, ite_eq_right_iff,
        reduceCtorEq, imp_false,
        not_not, sum_add_distrib]
      rw [add_add_add_comm]
      gcongr <;> exact count_mono2 fun j hj e => hj (by rw [e]; rfl)
    · refine sum_add_distrib.le.trans (Nat.add_le_add (h6 κ hκ) ((sum_le_of_injective_placement pl hi
        (fun y => countSatisfying (lv y.1.1 y.1.2 κ y.2) + countSatisfying (op' y.1.1 y.1.2 κ y.2 · ≠ 1)) _ (fun y => ?_)
        fun x s hs => ?_).trans ?_))
      · simp only [Prod.mk.eta, levelExtension, iteratedDerivation, hi.extend_apply, le_refl]
      · simp [levelExtension, iteratedDerivation, Function.extend_apply' _ _ _ hs, funext_iff]
      · simp only [Fintype.sum_prod_type]
        exact (sum_le_sum fun q _ => sum_le_sum fun o _ => (hg q o κ).2.1).trans (hm κ hκ)
  · intro κ o
    obtain ⟨⟨x, l⟩, e, u⟩ := h7 κ o
    refine ⟨(x, .inl l), e, ?_⟩
    rintro ⟨x', l' | p⟩ e'
    · cases u (x', l') e'; rfl
    · by_cases hc : levelExtension (x', p.1) p.2 κ <;> simp [hc] at e'
  · intro κ x
    have hS : ∀ P (w : 𝒜.W), IsSaturated2 x (if P then some none else none) w = (¬ P → w = 0) := fun P w =>
        by
      by_cases hP : P <;> simp [IsSaturated2, hP]
    have hsplit : ∀ hasGraphSizeBound : (X → Λ ⊕ (Q × Index9) × U → 𝒜.W) → LaurentPoly, ∑ a', hasGraphSizeBound a' =
        ∑ a : X → _, ∑ b : X → _, hasGraphSizeBound fun x => Sum.elim (a x) (b x) := fun hasGraphSizeBound => by
      rw [← Fintype.sum_prod_type']
      exact (((Equiv.piCongrRight fun _ => Equiv.sumArrowEquivProdArrow _ _ _).trans
        (Equiv.arrowProdEquivProdArrow _ _ _)).symm.sum_comp hasGraphSizeBound).symm
    haveI : Inhabited 𝒜.W := ⟨0⟩
    rw [hLabelCardLeEightSq κ x, hsplit]
    refine Fintype.sum_congr _ _ fun a => ?_
    beta_reduce
    rw [← Fintype.prod_prod_type' (f := fun q o => g q o κ fun v => a (shiftedTeich q v o))]
    simp only [(hg _ _ κ).2.2]
    rw [← sum_prod_pi, ← sum_uncurry (A := Q × LocalIndex) (B := Index9), mul_sum, mul_sum]
    refine (Fintype.sum_congr _ _ fun Z => ?_).trans ((sum_product_of_injective_placement 0 pl hi
      (fun y w => indicator2 (∀ u, ¬ lv y.1.1 y.1.2 κ y.2 u → w u = 0) *
        ∏ j, op' y.1.1 y.1.2 κ y.2 j (Sum.elim (a (shiftedTeich y.1.1 y.2 y.1.2)) w))
      (fun p w => indicator2 (∀ u, ¬ levelExtension p u κ → w u = 0) * ∏ j, iteratedDerivation p j κ (Sum.elim (a p.1) w))
      (fun y => funext fun w => by simp only [levelExtension, iteratedDerivation, hi.extend_apply]; simp only [hp])
      (fun p hp' w => by simp [levelExtension, iteratedDerivation, Function.extend_apply' _ _ _ hp'])
      fun Z => (∏ v, indicator2 (∀ i, IsSaturated2 x (st v i κ) (a v i)) * ∏ j, op v j κ (a v)) * (shareChannel κ a *
        ∏ pairIdx5 : Q × LocalIndex, indicator2 (g' pairIdx5.1 pairIdx5.2 κ fun v => Sum.elim (a (shiftedTeich pairIdx5.1 v pairIdx5.2)) (Z (pairIdx5,
            v))))).trans
      (Fintype.sum_congr _ _ fun b => ?_))
    · simp only [Fintype.prod_prod_type, prod_mul_distrib]; ring
    · simp only [hp, hS, Fintype.prod_sum_type, Fintype.prod_prod_type, Sum.forall, Prod.forall,
        Sum.elim_inl, Sum.elim_inr, Sum.elim_map, Function.comp_def, id_eq, ← indicator_mul, ← prod_boolIndicator,
        prod_mul_distrib]
      ring

lemma HasLocalProductExpansion.expand_linked_factors {U C' : Type} [Fintype U] [Fintype C'] (hU : Condition 𝒜.z c₂ U) (hC : Condition 𝒜.z c₂ C')
    (shiftedTeich : Q → Index9 → LocalIndex → X) (hWitness : ∀ q v, (shiftedTeich q v).Injective) (cl : P × Fin 𝒜.z → U)
    {g : Q → LocalIndex → (R → F) → (Index9 → Λ → 𝒜.W) → LaurentPoly} {ld : Q → LocalIndex → (R → F) → P → ℕ} {m : Q → LocalIndex → (R →
        F) → ℕ}
    {lv : Q → LocalIndex → (R → F) → Index9 → U → Prop} {op' : Q → LocalIndex → (R → F) → Index9 → C' → (Λ ⊕ U → 𝒜.W) → LaurentPoly}
    (one_le_I_one : ∀ q o v u, IsCheapDecodable 𝒜.Γ c₁ (lv q o · v u)) (three_le_two_pow_I_one : ∀ q o v u, IsCheapDecodable 𝒜.Γ c₁ (op' q o · v u))
    (hg : ∀ q o ω, HasLinkedLocalExpansion (𝓦 := 𝒜.currentFamily) (m q o ω) en (ld q o ω) (g q o ω) cl (lv q o ω) (op' q o ω))
    (hm : ∀ ω, TaggedIndex ω → ∑ q, ∑ o, m q o ω ≤ N')
    (h : HasLocalProductExpansion 𝒜 c N TaggedIndex V fun ω a => shareChannel ω a * ∏ q, ∏ o, g q o ω fun v => a (shiftedTeich q v o)) :
    HasLocalProductExpansion 𝒜 (c + card (Q × Index9) + c₁ + c₂ + 2) (N + N') TaggedIndex V
      fun ω (a : X → Λ ⊕ (Q × Index9) × U → 𝒜.W) => shareChannel ω (fun x l => a x (.inl l)) *
        indicator2 (∀ q o, GroundRelation en (ld q o ω) fun v s => a (shiftedTeich q v o) (.inr ((q, v), cl s))) := by
  exact HasLocalProductExpansion.expand_local_factors (g' := fun q o ω y => GroundRelation en (ld q o ω) fun v s => y v (.inr (cl s))) hU hC shiftedTeich hWitness one_le_I_one
      three_le_two_pow_I_one hg hm h

lemma HasLocalProductExpansion.rw {T : Type} (shiftedTeich : Q → Index9 → LocalIndex → X) (hWitness : ∀ q v, (shiftedTeich q v).Injective)
    {ν : Q → LocalIndex → (R → F) → T} (hν : ∀ q o, IsCheapDecodable 𝒜.Γ c₁ (ν q o))
    (g : Q → T → (Index9 → Λ → 𝒜.W) → LaurentPoly) (ld : Q → T → P → ℕ) (m : Q → T → ℕ)
    (hg : ∀ q o ω, (∀ p, ld q (ν q o ω) p ≤ 𝒜.z) ∧ m q (ν q o ω) ≤ 𝒜.z ∧
      HasLocalFactorNetwork (𝓦 := 𝒜.currentFamily) (m q (ν q o ω)) en (ld q (ν q o ω)) (g q (ν q o ω)))
    (hm : ∀ ω, TaggedIndex ω → ∑ q, ∑ o, m q (ν q o ω) ≤ N')
    (h : HasLocalProductExpansion 𝒜 c N TaggedIndex V fun ω a => shareChannel ω a * ∏ q, ∏ o, g q (ν q o ω) fun v => a (shiftedTeich q v o)) :
    HasLocalProductExpansion 𝒜 (c + card (Q × Index9) + c₁ + card P + 5) (N + card Index9 * N') TaggedIndex V
      fun ω (a : X → Λ ⊕ (Q × Index9) × (P × Fin 𝒜.z ⊕ Fin 𝒜.z) → 𝒜.W) => shareChannel ω (fun x l => a x (.inl
          l)) *
        indicator2 (∀ q o, GroundRelation en (ld q (ν q o ω)) fun v s => a (shiftedTeich q v o) (.inr ((q, v), .inl s))) := by
  have key : ∀ q t, ∃ lv op, (∃ o ω, ν q o ω = t) → HasLinkedLocalExpansion (𝓦 := 𝒜.currentFamily) (C := Fin 𝒜.z) (card Index9 * m q
      t) en
      (ld q t) (g q t) (Sum.inl (β := Fin 𝒜.z)) lv op := fun q t => by
    by_cases hex : ∃ o ω, ν q o ω = t
    · obtain ⟨o, ω, rfl⟩ := hex
      exact (HasLocalFactorNetwork.outputMatrix (hg q o ω).2.2 (hg q o ω).1 (hg q o ω).2.1).imp fun _ => .imp fun _ h _ => h
    · exact ⟨fun _ _ => False, fun _ _ _ => 1, fun h => (hex h).elim⟩
  choose CanonicalHeights2 hOLeP hSpec36 using key
  refine (HasLocalProductExpansion.expand_linked_factors (((Condition.constantLift P).abelianProd Condition.fin).sum2 Condition.fin) (Condition.fin.mono (by omega)) shiftedTeich hWitness Sum.inl
    (fun q o v u => (hν q o).map fun t => CanonicalHeights2 q t v u) (fun q o v u => (hν q o).map fun t => hOLeP q t
        v u)
    (fun q o ω => hSpec36 q _ ⟨o, ω, rfl⟩) (fun ω hω => ?_) h).mono (by omega) le_rfl
  simp only [← mul_sum]; exact Nat.mul_le_mul_left _ (hm ω hω)
end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
