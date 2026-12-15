import RationalAbc.ShortLifts

/-!
# The size of the error after changing a residue

Reading edition of Alpöge–Anonymous–Claude, project 11. The geometric
input bounds the local distance by four times a square root involving
binary entropy. We verify that this fits the inverse-level budget at
every prime in the window.
-/

noncomputable section
namespace RationalAbcReading.Preliminary.Levels
open ResidueSampling

-- P.M32900:152–170. The two terms in the binary entropy require
-- separate endpoint cases before applying log x ≤ x − 1.
theorem entropy_le_twice_sqrt {q : ℝ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) : Real.binEntropy q ≤ 2 * √q := by
  have first : q * Real.log q⁻¹ ≤ 2 * √q - 2 * q := by
    rcases h₀.eq_or_lt with rfl | h
    · simp
    have hs : 0 < √q := Real.sqrt_pos.2 h
    have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
    rw [← Real.sqrt_inv, Real.log_sqrt (inv_pos.2 h).le, Real.sqrt_inv] at hl
    have e : q * (√q)⁻¹ = √q := by rw [← div_eq_mul_inv, Real.div_sqrt]
    nlinarith
  have second : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
    rcases h₁.eq_or_lt with rfl | h
    · simp
    have hs : 0 < 1 - q := sub_pos.2 h
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 hs)) hs.le
    rw [mul_sub, mul_inv_cancel₀ hs.ne'] at hl
    linarith
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  rw [Real.log_inv] at first second
  linarith

-- P.M84917:67–90 at the scale used in P.M50577:56–91. The arithmetic
-- condition 3 l^(4c) ≤ J is the input used by the square-root estimate.
theorem entropy_decay {J l τ N : ℝ} {c : ℕ} (hJ : 1 ≤ J) (hl : 1 ≤ l)
    (power : 3 * l ^ (4 * c) ≤ J) (h₀ : 0 ≤ τ) (hτ : τ ≤ J⁻¹ ^ 3) (hN : N ≤ J) :
    l ^ c * √(Real.binEntropy τ + τ * N) ≤ l⁻¹ ^ c := by
  have pos : 0 < J := by linarith
  have hi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ
  have h32 : J⁻¹ ^ 3 ≤ J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have entropy : Real.binEntropy τ ≤ 2 * J⁻¹ :=
    (entropy_le_twice_sqrt h₀ (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have linear : τ * N ≤ J⁻¹ :=
    calc τ * N ≤ τ * J := by gcongr
      _ ≤ J⁻¹ ^ 2 * J := by gcongr; exact hτ.trans h32
      _ = J⁻¹ := by field_simp
  have root : √(Real.binEntropy τ + τ * N) ≤ l⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ pos (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact power
  calc l ^ c * √(Real.binEntropy τ + τ * N) ≤ l ^ c * l⁻¹ ^ (2 * c) := by gcongr
    _ = l⁻¹ ^ c := by rw [two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp

variable {A : ArithmeticData} {G : Geometry A} {K : Cutoffs G} {n : ℕ} {J t l : ℝ} {T : Target A n J}

-- P.M50577:39–54. For p ≤ 2J¹⁰ we have log(pⁿ) ≤ 11 n t.
theorem Admissible.log_card (adm : Admissible n J t l) (P : Nat.Primes)
    (hp : (P : ℕ) ≤ 2 * J ^ 10) : Real.log (Fintype.card (ZMod ((P : ℕ) ^ n))) ≤ J := by
  obtain ⟨ht, ht4, hl, hJ, _⟩ := adm.basic
  have nn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h : ((P : ℕ) : ℝ) ≤ J ^ 11 := by
    rw [show (11 : ℕ) = 10 + 1 by rfl, pow_succ']
    exact hp.trans (by gcongr; linarith)
  have log := Real.log_le_log (by exact_mod_cast P.2.pos) h
  rw [Real.log_pow] at log
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  calc (n : ℝ) * Real.log (P : ℕ) ≤ n * (11 * t) :=
        mul_le_mul_of_nonneg_left (by push_cast at log; linarith [adm.log_le]) nn
    _ = (11 * n) * t := by ring
    _ ≤ t * t := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ = t ^ 2 := (sq _).symm
    _ ≤ t ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    _ ≤ J := ht4.trans hJ

-- P.M50577:82–91 uses the entropy estimate with exponent 2
-- when the desired error is l⁻¹. This absorbs the factor 4.
theorem Admissible.entropy_cost (adm : Admissible n J t l) (P : Nat.Primes)
    (hp : (P : ℕ) ≤ 2 * J ^ 10) {τ : ℝ} (h₀ : 0 ≤ τ) (hτ : τ ≤ J⁻¹ ^ 3) :
    4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card (ZMod ((P : ℕ) ^ n)))) ≤ l⁻¹ := by
  obtain ⟨ht, _, hl, hJ, _⟩ := adm.basic
  have large : 4 ≤ l := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have power : 3 * l ^ (4 * 2) ≤ J := by
    calc 3 * l ^ (4 * 2) ≤ l * l ^ (4 * 2) := by gcongr; linarith
      _ = l ^ 9 := by ring
      _ ≤ l ^ 530 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ J := adm.upper
  have four : 4 ≤ l ^ 2 := large.trans (le_self_pow₀ (by linarith) (by norm_num))
  exact (mul_le_mul_of_nonneg_right four (Real.sqrt_nonneg _)).trans
    ((entropy_decay (by linarith) (by linarith) power h₀ hτ (adm.log_card P hp)).trans
      (by rw [sq]; exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by linarith))))

/-- P.M50577:30–37 and P.M37473:16–20, in the case δ = 0 and ϱ = 1.
These are the two remaining geometric inputs for sample transport. -/
structure EquivariantTargets (X : fromArithmetic A = Coordinates.experiment)
    (K : Cutoffs G) (T : Target A n J) (t : ℝ) : Prop where
  action : ∀ (r : Equiv.Perm A.Ω), Reindexes X r → Reindexes X r.symm →
    ∀ {y D}, Candidate K y (t + 1) D → ∃ y', Candidate K y' (t + 1) D ∧
      ∀ j ≤ n, ∀ (P : Nat.Primes) h₁ h₂ (E : A.Ω → ZMod ((P : ℕ) ^ n)), A.uniform E →
        A.distance P (A.reduce P y') (T P h₁ h₂ j E) =
          A.distance P (A.reduce P y) (T P h₁ h₂ j (E ∘ r.symm))
  entropy : ∀ j ≤ n, ∀ (P : Nat.Primes) h₁ h₂ (E₀ E : A.Ω → ZMod ((P : ℕ) ^ n)),
    A.uniform E₀ → A.uniform E → ∀ τ : ℝ, A.probability (fun ω => E₀ ω ≠ E ω) ≤ τ → τ ≤ 1 / 2 →
      A.distance P (T P h₁ h₂ j E₀) (T P h₁ h₂ j E) ≤
        4 * √(Real.binEntropy τ + τ * Real.log (Fintype.card (ZMod ((P : ℕ) ^ n))))

variable {X : fromArithmetic A = Coordinates.experiment}

theorem EquivariantTargets.transport (inputs : EquivariantTargets X K T t) (adm : Admissible n J t l) :
    ∀ j ≤ n, TransportLaws X K T t l j := by
  intro j hj
  constructor
  · intro r hr hi y D hy
    obtain ⟨y', hy', eq⟩ := inputs.action r hr hi hy
    exact ⟨y', hy', eq j hj⟩
  · intro P h₁ h₂ E₀ E hu hv pair
    obtain ⟨ht, _, hl, hJ, _⟩ := adm.basic
    have four : 4 ≤ J := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have small : J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
    have half : J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ (by positivity) small 3).trans (by norm_num)
    exact (inputs.entropy j hj P h₁ h₂ E₀ E hu hv _ pair half).trans
      (adm.entropy_cost P h₂ (by positivity) le_rfl)

theorem all_sizes_of_targets (X : fromArithmetic A = Coordinates.experiment)
    (adm : Admissible n J t l) (origin : Origin K T) (B : Triangle K T t l)
    (inputs : EquivariantTargets X K T t) (split : SplitLaw K T t l)
    (growth : 5 * (2 * Real.log J + 4) ^ n ≤ √t) : AllSizes K T t l :=
  all_sizes_of_triangle X adm origin B (inputs.transport adm) split growth

end RationalAbcReading.Preliminary.Levels
