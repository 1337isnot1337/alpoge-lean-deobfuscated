import RationalAbc.SizeAssembly
import RationalAbc.SizeFamilies
import RationalAbc.SizeLifts

/-!
# Construction of the witness for raw rule selection

First choose a geometric collection of levels between tᵇ/2 and tᵇ.
The supplied first family admits a nearby exact family. Individual
lifts can then be assembled over the requested sizes. The arithmetic
inputs are explicit arguments of size_construction. Selection from
the resulting witness is a separate step.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M68397 · line 18
def levelInterval (η l : ℝ) : Set ℝ := Set.Ioo (levelLo η l) (levelHi η l)

-- Project 11 · P.M91256 · line 13
def primeInterval (p : ℕ) : Set ℝ := Set.Ioo 2 (p / 2)

-- Project 11 · P.M06879 · lines 60–81
section Side
variable {θ η L : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hη : 0 < η) (hη_small : η < 1 / 4)
include h0 h1 hη hη_small

theorem levels_nonempty (hL : 0 < L) (small : 3 * η < 1 - θ) : (levels θ η L).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro empty
  have sum := linear_mass_estimate h0 h1 hη hη_small hL
  rw [empty, Finset.sum_empty, zero_sub, abs_neg] at sum
  exact absurd ((le_abs_self _).trans sum) (not_le.2 (mul_lt_mul_of_pos_right small hL))

theorem intervals_fit (hL : 27 ≤ L) {p : ℕ} (hp : 2 * L ≤ p) : ∀ l ∈ levels θ η L, levelInterval η l ⊆ primeInterval p := by
  intro l hl
  obtain ⟨low, high⟩ := level_bounds h0 h1 hη hη_small (by linarith) l hl
  refine Set.Ioo_subset_Ioo ?_ (by linarith)
  rw [levelLo]
  nlinarith

theorem card_mul_logRatio_le : (levels θ η L).card * logRatio η ≤ 2 :=
  (mul_le_mul (card_levels_le h0 h1 hη hη_small) (logRatio_le hη hη_small) (logRatio_nonneg hη hη_small) (by positivity)).trans_eq
    (div_mul_cancel₀ _ hη.ne')
end Side

-- Project 11 · P.M11504 · lines 27–32
def SquaredApproximation (A : ArithmeticData) (P : Nat.Primes) {n : ℕ} (η : ℝ) (Λ : Finset ℝ)
    (ξ : ResidueFamily A.Ω (A.Fibre P) P n) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, levelInterval η l ⊆ primeInterval P) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, levelHi η l ≤ lam) → ∃ ζ : ResidueFamily A.Ω (A.Fibre P) P n,
    A.familyRules P ζ (exactMass η Λ) (exactLinearMass η Λ) lam ∧ A.exactFamily P ζ (exactMass η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0),
      A.uniform (fun ω α => E α ω) →
      A.distance P (ζ E a) (ξ E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * logRatio η))


-- Project 11 · P.M40786 · lines 45–64
-- The level system is represented by its residue family ζ. Its geometric
-- laws and lifting conditions are carried by A.levelLifts.
def LevelSupply (A : ArithmeticData) (n b C : ℕ) (J t : ℝ) : Prop :=
  ∀ Λ : Finset ℝ, (∀ l ∈ Λ, t ^ b / 2 ≤ l ∧ l ≤ t ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → levelHi (mesh t) l ≤ levelLo (mesh t) l') →
    ∃ ζ : ∀ P : Nat.Primes, ResidueFamily A.Ω (A.Fibre P) P n,
      (∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        SquaredApproximation A P (mesh t) Λ (ζ P)) ∧
      A.levelLifts C J t Λ ζ

-- Project 11 · P.M54950 · lines 17–19
def ArithmeticSupply (A : ArithmeticData) : Prop :=
  A.heightBound 2000 → ∀ (n : ℕ) (J t : ℝ), 0 < n →
    10 ^ 6 * ((orderCutoff 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (growthParameter n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    LevelSupply A n (growthParameter n) (growthParameter n * 530) J t

-- Project 11 · P.M06879 · lines 95–103
theorem approximates_of_squared {A : ArithmeticData} {P : Nat.Primes} {n : ℕ}
    {η : ℝ} {Λ : Finset ℝ} {ξ : ResidueFamily A.Ω (A.Fibre P) P n}
    (h : SquaredApproximation A P η Λ ξ) (hη : 0 ≤ η) (ne : Λ.Nonempty)
    (sub : ∀ l ∈ Λ, levelInterval η l ⊆ primeInterval P) (card : Λ.card * logRatio η ≤ 2)
    {lam : ℝ≥0} (hl : ∀ l ∈ Λ, levelHi η l ≤ lam) :
    ∃ ζ', ApproximatesLevels A P η Λ lam ζ' ξ := by
  obtain ⟨ζ', rules, isExact, comparison⟩ := h ne sub lam hl
  refine ⟨ζ', rules, isExact, fun E a hE => le_of_sq_le_sq ((comparison E a hE).trans ?_) (by positivity)⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

-- Project 11 · P.M27798 · lines 155–183
theorem prepare_families {A : ArithmeticData} {n b C : ℕ} {θ J t : ℝ}
    (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t)
    (small : 3 * mesh t < 1 - θ) (range : t ^ b ≤ J) (hJ : 2 ≤ J)
    (supply : LevelSupply A n b C J t) :
    ∃ ζ ζ' : ∀ P : Nat.Primes, ResidueFamily A.Ω (A.Fibre P) P n,
      LevelData A b C J t (levels θ (mesh t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        ApproximatesLevels A P (mesh t) (levels θ (mesh t) (t ^ b)) (ceilingScale b t) (ζ' P) (ζ P) := by
  classical
  obtain ⟨hη, hη_small⟩ := mesh_bounds ht
  have hL : 0 < t ^ b := by positivity
  have mem := level_bounds h0 h1 hη hη_small hL
  have pos : ∀ l ∈ levels θ (mesh t) (t ^ b), 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨ζ, hKN, lifts⟩ := supply (levels θ (mesh t) (t ^ b)) (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (levels_disjoint h0 hη hη_small hL)
  have low : 27 ≤ t ^ b :=
    le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have high : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  choose ζ' approximates using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    approximates_of_squared (hKN P h.1 h.2) hη.le (levels_nonempty h0 h1 hη hη_small hL small)
      (intervals_fit h0 h1 hη hη_small low (high.trans h.1)) (card_mul_logRatio_le h0 h1 hη hη_small) (lam := (ceilingScale b t))
      fun l hl => (mem l hl).2.trans le_ceilingScale
  -- Outside the window there is no condition on ζ'. Reuse ζ there.
  refine ⟨ζ, fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else ζ P,
    ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (card_levels_le h0 h1 hη hη_small).trans_eq ?_, lifts⟩,
    fun P h h' => ?_⟩
  · rw [mesh, inv_pow, div_inv_eq_mul]
  · simpa only [dite_eq_left (And.intro h h')] using approximates P ⟨h, h'⟩

-- Project 11 · P.M77876 · lines 45–60
theorem size_construction {A : ArithmeticData}
    (hc : A.heightBound 2000) (supply : ArithmeticSupply A)
    (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y)
    (sample : Sampling A) (lift : LevelLiftEstimate A)
    (first : FirstFamilyLaws A) (exchange : ExchangeLaw A) :
    SizeConstruction (CertifiedSizes A) := by
  intro n J t 𝔖 hn hT hJ hlog h𝔖 card
  have hB := explicit_scale_bounds hT hJ (log_le_scale hn hT hJ hlog)
  have ht_large : (20 : ℝ) ≤ t := by linarith [hB.parameters.2.1, Nat.cast_nonneg (α := ℝ) n]
  have pow_le : ∀ k ≤ growthParameter n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hJ
  have lifts := supply hc n J t hn hT hB.power_le hlog
  have small : 3 * mesh t < 1 - 1 / 2 := by
    have : mesh t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht_large) 2
    linarith
  obtain ⟨ζ, ζ', liftData, approximates⟩ := prepare_families (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.b_large])
    (by linarith) small (pow_le _ (by unfold growthParameter; omega)) (by linarith [hB.J_large]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := assemble_witness (prune_primeWindow primeWindow_lower)
    (individual_lifts degree_nn sample lift) (exchange_bounds exchange)
    (family_laws first) (mass_bounds A)
    ⟨growthParameter n, growthParameter n * 530, 2000, J, t, hc, hB, ζ, ζ', liftData, approximates⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes⟩

-- Project 11 · P.M35315 · lines 34–41
theorem raw_rule_estimate_of_supply {A : ArithmeticData} {D : LocalLengthModel}
    (hc : A.heightBound 2000) (supply : ArithmeticSupply A)
    (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y)
    (sample : Sampling A) (lift : LevelLiftEstimate A)
    (first : FirstFamilyLaws A) (exchange : ExchangeLaw A)
    (select : SelectionFromSizes (CertifiedSizes A) D) : RawRuleEstimate D explicitGrowth :=
  explicit_raw_rule_estimate (CertifiedSizes A)
    (size_construction hc supply degree_nn sample lift first exchange) select

end RationalAbcReading.Preliminary
