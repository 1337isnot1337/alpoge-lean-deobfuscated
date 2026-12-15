import RationalAbc.FirstFamily

/-!
# Adding the elementary exchange estimates

The arithmetic input handles one spike pair against a remainder with
nonnegative tail gaps, with zero gap at the chosen index. Erasing
that pair from the decomposition gives exactly such a remainder.
Summing the inequalities costs one correction per level and coordinate.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Exchange

open Function

variable {A : ArithmeticData} {P : Nat.Primes} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {G : Geometry A P}
  {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}

section Labels

variable {p : ℕ} [NeZero p]

-- Project 11 · P.M46990 · line 32
def residue (p : ℕ) {n : ℕ} (x : ZMod (p ^ n)) : ZMod p := (x.val : ZMod p)

-- Project 11 · P.M54853 · lines 38–52
theorem lift_label {β χ : ZMod (p ^ n)} {s : ZMod p} (h : s * residue p β = residue p χ) :
    ∃ χ' : ZMod (p ^ n), χ = β * s.val + p * χ' := by
  have cast : ((β.val * s.val : ℤ) : ZMod p) = ((χ.val : ℤ) : ZMod p) := by
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_comm]
    exact h
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 cast
  refine ⟨k, ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hk
  push_cast at this
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at this
  linear_combination this

theorem split_label (χ : ZMod (p ^ n)) : ∃ χ' : ZMod (p ^ n), χ = 1 * (residue p χ).val + p * χ' := by
  refine ⟨(χ.val / p : ℕ), ?_⟩
  rw [residue, ZMod.val_natCast, one_mul, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

end Labels

-- Project 11 · P.M54853 · lines 66–68
def shifted_value {Ω : Type} (p n : ℕ) (E : σ → Ω → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) (ω : Ω) : ZMod (p ^ n) := E α ω + s.val * E γ ω
def shear {Ω : Type} (p n : ℕ) (E : σ → Ω → ZMod (p ^ n)) (α γ : σ) (s : ZMod p) : σ → Ω → ZMod (p ^ n) :=
  update E α (shifted_value p n E α γ s)

-- Project 11 · P.M78494 · lines 36–51
-- Interpolate either on a finite set or at an injective list of residues.
-- The interface laws are the geometric inputs to the finite summation.
structure Interpolation (G : Geometry A P) where
  interpolate : Finset (ZMod (P : ℕ)) → (ZMod (P : ℕ) → A.Fibre P) → ZMod (P : ℕ) → A.Fibre P
  indexed : ∀ {k : ℕ}, (Fin k → ZMod (P : ℕ)) → (Fin k → A.Fibre P) → ZMod (P : ℕ) → A.Fibre P
  indexed_eq : ∀ {k : ℕ} {N : Fin k → ZMod (P : ℕ)} (hN : Injective N) (z : ZMod (P : ℕ) → A.Fibre P) (s : ZMod (P : ℕ)),
    indexed N (fun v => z (N v)) s = interpolate (Finset.univ.map ⟨N, hN⟩) z s
  norm_le : ∀ T z s, G.norm (interpolate T z s) ≤ ∑ t ∈ T, G.norm (z t)
  inner_le : ∀ T z s u, ∑ t ∈ T, G.inner (z t) u ≤ G.inner (interpolate T z s) u
  superadditive : ∀ h x y, G.inner h x + G.inner h y ≤ G.inner h (G.add x y)
  norm_square : ∀ x, G.inner x x = G.norm x ^ 2
  -- Project 11 · P.M54853 · lines 100–101
  uniform_shear : ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → A.Ω → ZMod ((P : ℕ) ^ n)} {α γ : σ},
    A.uniform (fun ω δ => E δ ω) → α ≠ γ → ∀ s, A.uniform (fun ω δ => shear P n E α γ s δ ω)

variable (I : Interpolation G) (U : LevelSystem G n η Λ)

-- Project 11 · P.M78494 · lines 217–223
def SingleExchange : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → A.Ω → ZMod ((P : ℕ) ^ n)} {α γ : σ},
    A.uniform (fun ω δ => E δ ω) → α ≠ γ → 0 < η → η < 1 / 4 →
    ∀ (l : Λ) (j : Fin n) {L : ℝ}, (0 < l.1 ∧ levelHi η l ≤ L) →
    ∀ {c : ℝ≥0}, c ≤ 1 → ∀ {R : σ × Λ × Fin n → ℝ≥0}, (∀ l m, 0 ≤ tailGap α γ R l m) →
    tailGap α γ R l j = 0 → ∀ {T : Finset (ZMod (P : ℕ))}, 2 * T.card + 8 ≤ (P : ℕ) →
    ∀ s : ZMod (P : ℕ),
    let piece := (levelLo η l).toNNReal • pairWeight α γ l j
    let h := I.interpolate T (fun v => U.comb (shear P n E α γ v) (c • piece + R)) s
    T.card * levelGram η (c • piece) (c • piece + R) - c * ((1 + η) * (levelLo η l ^ 2 * logRatio η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + G.norm h * L) / (P : ℕ) ≤ G.inner h (U.comb (shear P n E α γ s) (c • piece))

variable {E : σ → A.Ω → ZMod ((P : ℕ) ^ n)} (hE : A.uniform fun ω δ => E δ ω)

include hE

-- Project 11 · P.M78494 · lines 83–88
include I in
theorem norm_sq (w : σ × Λ × Fin n → ℝ≥0) : G.norm (U.comb E w) ^ 2 = levelGram η w w := by
  exact (I.norm_square _).symm.trans (U.gram E w w hE)

include I in
theorem norm_le (h0 : 0 ≤ logRatio η) (h1 : logRatio η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    G.norm (U.comb E w) ≤ n * ∑ q, (w q : ℝ) :=
  le_of_sq_le_sq (norm_sq I U hE w ▸ levelGram_self_le h0 h1 w) (by positivity)

section Shears
variable (hne : α ≠ γ) {w : σ × Λ × Fin n → ℝ≥0}
include hne

-- Project 11 · P.M54853 · lines 108–112
theorem shear_comb {β : ZMod ((P : ℕ) ^ n)} (hβ : IsUnit β) (χ : ZMod ((P : ℕ) ^ n))
    (h : ∀ l m, tailWeight (fun j => w (α, l, j)) m ≤ tailWeight (fun j => w (γ, l, j)) m) :
    U.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = U.comb E w := by
  obtain ⟨β, rfl⟩ := hβ
  simpa using U.shear E w α γ β χ 0 hne hE h

include I in
-- Project 11 · P.M54853 · lines 114–122
theorem reduce_label {β χ χ' : ZMod ((P : ℕ) ^ n)} (hβ : IsUnit β) {s : ZMod (P : ℕ)} (hs : χ = β * s.val + (P : ℕ) * χ')
    (h : ∀ l m, tailWeight (fun j => w (α, l, j)) (m + 1) ≤ tailWeight (fun j => w (γ, l, j)) m) :
    U.comb (update E α fun ω => β * E α ω + χ * E γ ω) w = U.comb (shear P n E α γ s) w := by
  obtain ⟨β, rfl⟩ := hβ
  rw [← U.shear (shear P n E α γ s) w α γ β χ' 1 hne (I.uniform_shear hE hne s) h, shear, update_idem]
  congr 2
  funext ω
  simp only [hs, shifted_value, update_self, update_of_ne hne.symm, Fin.val_one, pow_one]
  ring

-- Project 11 · P.M54853 · lines 124–126
theorem shear_invariant (s : ZMod (P : ℕ))
    (h : ∀ l m, tailWeight (fun j => w (α, l, j)) m ≤ tailWeight (fun j => w (γ, l, j)) m) :
    U.comb (shear P n E α γ s) w = U.comb E w := by
  change U.comb (update E α fun ω => E α ω + (s.val : ZMod ((P : ℕ) ^ n)) * E γ ω) w = U.comb E w
  simpa only [one_mul] using shear_comb U hE hne isUnit_one (s.val : ZMod ((P : ℕ) ^ n)) h

end Shears

-- Project 11 · P.M87647 · lines 17–24
include I in
theorem sum_inner_le {ι : Type} (S : Finset ι) (b : σ × Λ × Fin n → ℝ≥0) (piece : ι → σ × Λ × Fin n → ℝ≥0) (h : A.Fibre P) :
    G.inner h (U.comb E b) + ∑ x ∈ S, G.inner h (U.comb E (piece x)) ≤
      G.inner h (U.comb E (b + ∑ x ∈ S, piece x)) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons x S hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_left_comm b, U.add E (piece x) _ hE]
    linarith [I.superadditive h (U.comb E (piece x)) (U.comb E (b + ∑ x ∈ S, piece x))]

-- Project 11 · P.M87647 · lines 26–34
theorem base_le (hne : α ≠ γ) {b : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, tailGap α γ b l m = 0)
    (w : σ × Λ × Fin n → ℝ≥0) (T : Finset (ZMod (P : ℕ))) (s : ZMod (P : ℕ)) :
    T.card * levelGram η b w ≤ G.inner (I.interpolate T (fun v => U.comb (shear P n E α γ v) w) s) (U.comb (shear P n E α γ s) b) := by
  have const : ∀ t, U.comb (shear P n E α γ t) b = U.comb E b := fun t =>
    shear_invariant U hE hne t fun l m => NNReal.coe_le_coe.1 (sub_nonpos.1 (hb l m).le)
  refine le_trans (le_of_eq ?_) (I.inner_le T _ s _)
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [const s, ← const v, U.gram _ _ _ (I.uniform_shear hE hne v)]
  exact levelGram_comm _ _

-- Project 11 · P.M87647 · lines 36–77
theorem combine_exchanges (hne : α ≠ γ) (hK : SingleExchange I U) (hη : 0 < η) (hη_small : η < 1 / 4) {L : ℝ}
    (hl : ∀ x ∈ Λ, 0 < x ∧ levelHi η x ≤ L) {b w : σ × Λ × Fin n → ℝ≥0} (hb : ∀ l m, tailGap α γ b l m = 0)
    {c : Fin n → ℝ≥0} (hc : ∀ j, c j ≤ 1)
    (hw : w = b + ∑ x : Λ × Fin n, c x.2 • (levelLo η x.1).toNNReal • pairWeight α γ x.1 x.2)
    {T : Finset (ZMod (P : ℕ))} (hT : 2 * T.card + 8 ≤ (P : ℕ)) (s : ZMod (P : ℕ)) :
    let h := I.interpolate T (fun v => U.comb (shear P n E α γ v) w) s
    T.card * levelGram η w w - (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, levelLo η x ^ 2 * logRatio η) -
      Λ.card * n * (2 * (T.card * (2 + 2 * n) * L ^ 2 + G.norm h * L) / (P : ℕ)) ≤
      G.inner h (U.comb (shear P n E α γ s) w) := by
  intro h
  set piece := fun x : Λ × Fin n => c x.2 • (levelLo η x.1).toNNReal • pairWeight α γ x.1 x.2
  have parts : ∀ x, T.card * levelGram η (piece x) w - c x.2 * ((1 + η) * (levelLo η x.1 ^ 2 * logRatio η)) -
      2 * (T.card * (2 + 2 * n) * L ^ 2 + G.norm h * L) / (P : ℕ) ≤ G.inner h (U.comb (shear P n E α γ s) (piece x)) := by
    intro x
    have split : piece x + (b + ∑ y ∈ Finset.univ.erase x, piece y) = w := by
      rw [hw, add_left_comm, Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    have gap_rest : ∀ l m, tailGap α γ (b + ∑ y ∈ Finset.univ.erase x, piece y) l m = ∑ y ∈ Finset.univ.erase x,
        (c y.2 : ℝ) * ((levelLo η y.1).toNNReal * if l = y.1 ∧ m = y.2 then 1 else 0) := fun l m => by
      simp only [tailGap_add, hb, tailGap_sum, piece, tailGap_smul, tailGap_pairWeight hne, zero_add]
    have := hK hE hne hη hη_small x.1 x.2 (hl _ x.1.2) (hc x.2) (fun l m => by rw [gap_rest]; positivity)
      (by
        rw [gap_rest]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [ite_eq_right fun e => Finset.ne_of_mem_erase hy (Prod.ext e.1.symm (Fin.ext e.2.symm))]
        simp) hT s
    dsimp only at this
    rwa [split] at this
  have total := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => parts x
  have norm : levelGram η w w = levelGram η b w + ∑ x, levelGram η (piece x) w := by
    nth_rw 1 [hw]
    rw [levelGram_add, levelGram_sum]
  have deg : ∑ x : Λ × Fin n, (c x.2 : ℝ) * ((1 + η) * (levelLo η x.1 ^ 2 * logRatio η)) =
      (∑ j, c j : ℝ) * ((1 + η) * ∑ x ∈ Λ, levelLo η x ^ 2 * logRatio η) := by
    rw [Fintype.sum_prod_type_right, Finset.sum_mul, ← Finset.sum_coe_sort Λ]
    simp only [Finset.mul_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, deg, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at total
  have inner_sum := sum_inner_le I U (I.uniform_shear hE hne s) Finset.univ b piece h
  rw [← hw] at inner_sum
  have := base_le I U hE hne hb w T s
  rw [norm, mul_add]
  linarith

-- Project 11 · P.M87647 · lines 79–90
include I in
theorem collapsed_norm_le (hη : 0 < η) (hη_small : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ levelHi η x ≤ L)
    (a : σ × Fin n → ℝ≥0) : G.norm (U.comb E (spread η Λ a)) ≤ n * ((∑ q, a q : ℝ) * (Λ.card * L)) := by
  refine (norm_le I U hE (logRatio_nonneg hη hη_small) (logRatio_le_one hη hη_small) _).trans ?_
  gcongr
  have endpoint_sum : ∑ l : Λ, levelLo η l ≤ Λ.card * L := by
    rw [Finset.sum_coe_sort Λ, ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (levelLo_le_levelHi hη (hl x hx).1).trans (hl x hx).2
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left endpoint_sum (by positivity))
  simp only [Fintype.sum_prod_type, spread, NNReal.coe_mul, levelLo_coe hη_small fun x hx => (hl x hx).1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

omit hE

-- Project 11 · P.M87647 · lines 94–98
theorem card_mul_nonneg (hη : 0 < η) (hη_small : η < 1 / 4) {L : ℝ} (hl : ∀ x ∈ Λ, 0 < x ∧ levelHi η x ≤ L) :
    0 ≤ Λ.card * L := by
  rw [← nsmul_eq_mul]
  refine (Finset.sum_nonneg fun x hx => (levelLo_pos hη_small (hl x hx).1).le).trans ?_
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => (levelLo_le_levelHi hη (hl x hx).1).trans (hl x hx).2

-- Project 11 · P.M87647 · lines 100–111
theorem exchange_error_le {n k m p : ℕ} {S H L : ℝ} (hS : 0 ≤ S) (card_bound : 0 ≤ m * L) (hH : H ≤ k * (n * (S * (m * L)))) :
    m * n * (2 * (k * (2 + 2 * n) * L ^ 2 + H * L) / p) ≤
      2 * n * k * (2 + 2 * n + n * S) * (m + 1) ^ 2 * L ^ 2 / p := by
  have hm : (0 : ℝ) ≤ m := m.cast_nonneg
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ p.cast_nonneg
  calc _ = 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + H * (m * L)) := by ring
    _ ≤ 2 * n * (k * (2 + 2 * n) * m * L ^ 2 + k * (n * (S * (m * L))) * (m * L)) := by gcongr
    _ = 2 * n * k * ((2 + 2 * n) * m + n * S * m ^ 2) * L ^ 2 := by ring
    _ ≤ 2 * n * k * ((2 + 2 * n) * (m + 1) ^ 2 + n * S * (m + 1) ^ 2) * L ^ 2 := by
      gcongr <;> nlinarith
    _ = _ := by ring

end Exchange

end RationalAbcReading.Preliminary
