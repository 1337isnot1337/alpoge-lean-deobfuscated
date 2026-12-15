import Mathlib.Data.Int.ModEq
import RationalAbc.Growth
import RationalAbc.Height
import RationalAbc.WeightedPoint.Vanishing

/-!
# From a preliminary prime to uniform prime selection

The preliminary problem chooses q before seeing the integer numerators,
denominator exponents and polynomial relations. The final prime p may depend
on those data and must work for every compatible representative modulo p^n.

We separate two inputs. The preliminary estimate must be uniform in the
finite index sets. The conversion from that problem to ordinary prime
selection only needs to work for one choice of index sets and thresholds.
The cardinality estimates and the common squared threshold are proved here.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MvPolynomial

noncomputable section

namespace RationalAbcReading.UniformTransfer

-- Project 11 · P.M44363 · lines 22–23
-- The congruence avoids dividing by q in the integers.
def CompatibleRepresentative {α : Type} (q : ℕ) (m : ℤ) (y : α → ℤ)
    (e : α → ℕ) (z : α → ℤ) : Prop :=
  ∀ l, (q : ℤ) ^ e l * z l ≡ y l [ZMOD m]

-- Project 11 · P.M44363 · lines 25–36 · adapted
-- The last clause uses terminalVanishing for P.M35199, lines 26–30.
-- Factors are individual variables at the prescribed positions.
def PreliminarySelection (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ]
    (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (pos : ℕ → φ → ι) (w : ℕ → φ → ℤ) (g : ℕ → φ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, (∀ f, g j f ≤ k ∧ 0 < w j f ∧ w j f ∣ M ∧ integerLogHeight (w j f) ≤ J / 4) ∧
      Pairwise (fun f f' => IsCoprime (w j f) (w j f')) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (integerLogHeight (w j f) / J)) →
    M ≠ 0 → integerLogHeight M ≤ k * J →
    ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → ℤ) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, e l * Real.log q ≤ τ l * J ∧ Q * (integerLogHeight (y l) - e l * Real.log q) ≤ J) →
      (∀ i, PolynomialBound k Q J (ρ i) ∧ aeval (fun l => (y l : ℚ) / (q : ℚ) ^ e l) (ρ i) = 0) →
      (∀ j < s, ∀ f, y (pos j f) = w j f) →
      ∃ (p : ℕ) (hp : Fact p.Prime), ¬ (p : ℤ) ∣ q * M ∧ k < p ∧
        ∀ z, CompatibleRepresentative q ((p : ℤ) ^ n) y e z →
          WeightedPoint.terminalVanishing ι κ φ n s k z ρ (fun j f => X (pos j f)) g τ γ p hp

-- Project 11 · P.M44798 · lines 8–10
-- One homogenizing coordinate and four coordinates per factor and stage.
abbrev ExtendedVariables (ι φ : Type) (s : ℕ) : Type := ι ⊕ (Unit ⊕ (Fin s × φ) × Fin 4)
abbrev ExtendedRelations (κ φ : Type) (s : ℕ) : Type := κ ⊕ (Fin s × φ) × Fin 2

-- Project 11 · P.M44798 · line 24
def extendedSize (k : ℕ) : ℕ := 1000 * k ^ 8

-- Project 11 · P.M00169 · lines 23–27 · adapted
-- This is the statement of the conversion at fixed indices. Its proof,
-- P.M00169 lines 28–49, is a separate input to the uniform argument.
def PointwiseTransfer : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ),
    Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    PreliminarySelection (ExtendedVariables ι φ s) (ExtendedRelations κ φ s) φ
      n s (extendedSize k) J₀ Q →
    PrimeSelection WeightedPoint.terminalVanishing ι κ φ n s k
      (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1)

-- Project 11 · P.M14996 · lines 85–98
-- The depth and number of stages fit the new size parameter.
theorem extended_size_bounds {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) :
    Fintype.card (ExtendedVariables ι φ s) ≤ extendedSize k ∧
      Fintype.card (ExtendedRelations κ φ s) ≤ extendedSize k ∧
      Fintype.card φ ≤ extendedSize k ∧ n ≤ extendedSize k ∧ s ≤ extendedSize k ∧
      k < extendedSize k ∧ 1 ≤ k := by
  have hk : 1 ≤ k := by omega
  have hSquare : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have hLinear : k ≤ k ^ 2 := Nat.le_self_pow two_ne_zero k
  have hPairs : s * Fintype.card φ ≤ k ^ 2 := sq k ▸ Nat.mul_le_mul hs hφ
  simp only [extendedSize, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

-- Project 11 · P.M00169 · lines 8–21
-- The preliminary bound takes (4s + 2)a as its cardinality parameter.
-- The extra copy of a absorbs the single homogenizing coordinate since a > 0.
private theorem extended_card_bounds {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 0 < a) (hak : a ≤ k) (hs : s ≤ k) :
    Fintype.card (ExtendedVariables ι φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card (ExtendedRelations κ φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card φ ≤ (4 * s + 2) * a ∧ (4 * s + 2) * a ≤ extendedSize k := by
  have hk : 1 ≤ k := ha.trans_le hak
  have hSquare : k * k ≤ k ^ 8 := (sq k).symm.trans_le (Nat.pow_le_pow_right hk (by norm_num))
  have hLinear : k ≤ k * k := Nat.le_mul_self k
  have hPairs : s * Fintype.card φ ≤ s * a := Nat.mul_le_mul_left s hφ
  have hProduct : s * a ≤ k * k := Nat.mul_le_mul hs hak
  have hExpand : (4 * s + 2) * a = 4 * (s * a) + 2 * a := by ring
  simp only [extendedSize, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, hExpand]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

-- Project 11 · P.M09223 · line 43 and P.M00169 · lines 51–61 · adapted
-- Replace the upstream pointwise theorem by an explicit hypothesis.
theorem uniform_transfer (bridge : PointwiseTransfer) (B : ℕ → ℕ → ℕ → ℕ → ℕ)
    (preliminary : UniformFiniteBound PreliminarySelection B) :
    UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing) (squareEnvelope B) := by
  intro ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  obtain ⟨hι', hκ', hφ', hSize⟩ := extended_card_bounds (κ := κ) hι hκ hφ ha hak hs
  obtain ⟨-, -, -, hn', hs', -, hk⟩ :=
    extended_size_bounds (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
  -- Write b = B ((4s + 2)a) s n (1000 k^8). The two thresholds returned
  -- by the bridge are max b (squareEnvelope B a s n k) and b + 1.
  have hCover : B ((4 * s + 2) * a) s n (extendedSize k) + 1 ≤
      (10 ^ 4 * k ^ 8 * (B ((4 * s + 2) * a) s n (extendedSize k) + 1)) ^ 2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_self_pow two_ne_zero _)
  have hPre := preliminary _ _ φ n s _ _ hι' hκ' hφ' (Nat.mul_pos (by omega) ha) hSize hn hn' hs'
  exact primeSelection_mono WeightedPoint.terminalVanishing
    (bridge ι κ φ n s k _ _ (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs hPre)
    (max_le ((Nat.le_succ _).trans hCover) le_rfl) hCover

-- Project 11 · P.M12451 · lines 25–28 · adapted
-- Specialize to the inner bound used for rational abc. The local polynomial
-- estimate supplies the second hypothesis in the original proof.
theorem uniform_prime_selection (bridge : PointwiseTransfer)
    (preliminary : UniformFiniteBound PreliminarySelection (amplifiedGrowth (scaledGrowth explicitGrowth))) :
    UniformFiniteBound (PrimeSelection WeightedPoint.terminalVanishing) (heightEnvelope explicitGrowth) :=
  uniform_transfer bridge _ preliminary

end RationalAbcReading.UniformTransfer
