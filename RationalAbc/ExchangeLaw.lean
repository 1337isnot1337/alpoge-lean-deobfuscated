import RationalAbc.ExchangeSum
import RationalAbc.SizeConstruction

/-!
# Prime-wise exchange from a single-pair estimate

The residue labels are reduced modulo p. The paired decomposition separates
the equal rows, whose tail gap vanishes. Each remaining coefficient costs
at most one, so their sum is at most n. At the end, replace p in the
denominator by the common lower bound ⌈J¹⁰⌉.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Exchange

variable {A : ArithmeticData} {P : Nat.Primes} {G : Geometry A P} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

-- Project 11 · P.M46990 · lines 69–76
def IndexedExchange (I : Interpolation G) (ζ : ResidueFamily A.Ω (A.Fibre P) P n) (κ : ℝ)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e : ℝ) : Prop :=
  ∀ (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) (N : Fin k → ZMod ((P : ℕ) ^ n))
    (β χ : ZMod ((P : ℕ) ^ n)) (s : ZMod (P : ℕ)),
    A.uniform (fun ω α => E α ω) → Function.Injective (fun v => residue P (N v)) →
    IsUnit β → s * residue P β = residue P χ →
    k * G.norm (ζ E a) ^ 2 -
      (weightedMoment n κ (fun j => a (α, j)) - weightedMoment n κ fun j => a (γ, j)) - e ≤
      G.inner (I.indexed (fun v => residue P (N v))
        (fun v => ζ (Function.update E α fun ω => E α ω + N v * E γ ω) a) s)
        (ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a)

-- Project 11 · P.M39810 · lines 11–18, 31–62
-- Project 11 · P.M22662 · lines 20–55 · the explicit coefficient also works there
theorem indexed_exchange (I : Interpolation G) (U : LevelSystem G n η Λ)
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (hne : α ≠ γ)
    (a : σ × Fin n → ℝ≥0) (ha : interlaced (fun j => a (α, j)) (fun j => a (γ, j)))
    (k : ℕ) (l : ℝ) (single : SingleExchange I U) (hη : 0 < η) (hη_small : η < 1 / 4)
    (hl : ∀ x ∈ Λ, 0 < x ∧ levelHi η x ≤ l) (hp : 2 * k + 8 ≤ (P : ℕ)) :
    IndexedExchange I (collapse U) (∑ x ∈ Λ, levelLo η x ^ 2 * logRatio η) α γ a k
      (η * (n * ∑ x ∈ Λ, levelLo η x ^ 2 * logRatio η) +
        2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / (P : ℕ)) := by
  let _ : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  intro E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, moment, parts⟩ := decompose_exchange hne ha
  have dep : ∀ (l : Λ) m, tailWeight (fun j => spread η Λ a (α, l, j)) (m + 1) ≤
      tailWeight (fun j => spread η Λ a (γ, l, j)) m := fun l m => by
    rw [tailWeight_spread, tailWeight_spread]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, collapse U (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      U.comb (shear P n E α γ (residue P (N v))) (spread η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := split_label (N v)
    simpa only [one_mul, collapsed_apply] using reduce_label I U hE hne isUnit_one h dep
  obtain ⟨χ', hχ⟩ := lift_label hs
  simp only [label]
  rw [collapsed_apply, collapsed_apply, reduce_label I U hE hne hβ hχ dep,
    norm_sq I U hE, moment,
    I.indexed_eq hN fun t => U.comb (shear P n E α γ t) (spread η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := combine_exchanges I U hE hne single hη hη_small hl (b := spread η Λ b)
    (fun l m => by simp only [tailGap, tailWeight_spread, hb, sub_self]) hc (parts η Λ)
    (card.symm ▸ hp) s
  have size := (I.norm_le (Finset.univ.map ⟨_, hN⟩) _ s).trans
    (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      collapsed_norm_le I U (I.uniform_shear hE hne t) hη hη_small hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, levelLo η x ^ 2 * logRatio η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (logRatio_nonneg hη hη_small)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := exchange_error_le (n := n) (k := k) (S := ∑ q, a q) (p := (P : ℕ)) (by positivity)
    (card_mul_nonneg hη hη_small hl) (size.trans_eq (nsmul_eq_mul _ _))
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

-- The same system must realize both predicates. The two implications
-- specify how the operations in ArithmeticData interpret the explicit
-- family and exchange formulas for arbitrary inputs.
def LevelRealization (A : ArithmeticData) : Prop :=
  ∀ {n : ℕ} (W : SizeWindow A n) (P : Nat.Primes), W.J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * W.J ^ 10 →
    ∃ (G : Geometry A P) (U : LevelSystem G n (mesh W.t) W.Λ) (I : Interpolation G),
      @Eq (ResidueFamily A.Ω (A.Fibre P) P n) (W.ζ P) (collapse U) ∧ SingleExchange I U ∧
      (∀ (ξ : ResidueFamily A.Ω (A.Fibre P) P n) (κ κ₁ : ℝ) (l : ℝ≥0),
        FamilyRules G ξ κ κ₁ l → A.familyRules P ξ κ κ₁ l) ∧
      ∀ (ξ : ResidueFamily A.Ω (A.Fibre P) P n) (κ : ℝ) {σ : Type} [Fintype σ] [DecidableEq σ]
        (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e : ℝ),
        IndexedExchange I ξ κ α γ a k e → A.exchange P ξ κ α γ a k e

theorem LevelRealization.first {A : ArithmeticData} (model : LevelRealization A) : FirstFamilyLaws A := by
    apply first_family_laws
    intro n W P h₁ h₂
    obtain ⟨G, U, _, he, _, laws, -⟩ := model W P h₁ h₂
    exact ⟨G, U, he, laws⟩

-- Project 11 · P.M28769 · lines 85–116
theorem LevelRealization.exchange {A : ArithmeticData} (model : LevelRealization A) : ExchangeLaw A := by
  intro n W P hP σ _ _ α γ a k hne ha hk
  have hB := W.bounds
  have hT := W.liftData
  have hη := mesh_bounds hT.t_large
  obtain ⟨hc, h₂⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  obtain ⟨G, U, I, he, single, -, interpret⟩ :=
    model W P (Nat.ceil_le.1 hc) ((Nat.le_floor_iff (by positivity)).1 h₂)
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ levelHi (mesh W.t) x ≤ ((ceilingScale W.b W.t : ℕ) : ℝ) :=
    fun x hx => ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans le_ceilingScale⟩
  have key := indexed_exchange I U hne a ha k _ single hη.1 hη.2 hl (hk.trans hc)
  rw [he]
  apply interpret
  intro E N β χ s hE hN hβ hs
  refine le_trans ?_ (key E N β χ s hE hN hβ hs)
  have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
    have : (0 : ℝ) < W.J ^ 10 := by have := hB.J_large; positivity
    exact this.trans_le (Nat.le_ceil _)
  have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
      ((ceilingScale W.b W.t : ℕ) : ℝ) ^ 2 := by positivity
  have correction : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
      ((ceilingScale W.b W.t : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
      (W.Λ.card + 1) ^ 2 * ((ceilingScale W.b W.t : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
    div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
  have e : W.exchangeError k (∑ q, (a q : ℝ)) = mesh W.t * (n * quadraticMass W.t W.Λ) + 2 * (n : ℝ) * k *
      (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((ceilingScale W.b W.t : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := rfl
  rw [e]
  exact sub_le_sub_left (add_le_add le_rfl correction) _

-- Project 11 · P.M77876 · lines 56–60
theorem size_construction_of_levels {A : ArithmeticData}
    (hc : A.heightBound 2000) (supply : ArithmeticSupply A)
    (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y)
    (sample : Sampling A) (lift : LevelLiftEstimate A)
    (model : LevelRealization A) : SizeConstruction (CertifiedSizes A) :=
  size_construction hc supply degree_nn sample lift model.first model.exchange

end Exchange

end RationalAbcReading.Preliminary
