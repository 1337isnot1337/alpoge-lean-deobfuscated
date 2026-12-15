/- Reading edition
Defines an explicit secondary exponent rate and an imported-below condition on tensor
evaluations, then combines step-count identities with exponential tail estimates to
establish a growth-class property for tensor powers.
-/

module

public import P.Auxiliary.E.ExtendedGridTensorReductionPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion

namespace AuxiliaryBounds9

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ}
  {L : Fin 3 → (CellSide → Q) → ℚ} {Y₁ Y₂ : ExtendedGridPoint m → Type} [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
  {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ}

noncomputable def secondaryExponentRate (ε : ℝ) (m q ϱ : ℕ) : ℝ := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem secondaryExponentRate_nonneg (hε : 0 ≤ ε) (hRhoLower3 : 1 ≤ ϱ) : 0 ≤ secondaryExponentRate ε m q ϱ := by
  have h1 : (0 : ℝ) ≤ ϱ - 1 := by rw [sub_nonneg]; exact_mod_cast hRhoLower3
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) h1) (by positivity)) (by positivity)

def ImportedBelow (ε : ℝ) (q : ℕ) (L : Fin 3 → (CellSide → Q) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) : Prop :=
  ∀ h k : ℕ, 0 < h → ∀ (p : StepBounds (2 * m * h) k) (F : TensorValuation (ExtendedGridPoint m)),
    F.val (mkLabeled (boundaryTensorWithDiagonal q (glue2 L p.1.1)) id) ≤
      totalMultiplicity p / (2 * m * h : ℕ) * F.val (mkLabeled T₁ id) + gluingError ε q p * F.val (mkLabeled T₂ id)

theorem sum_normalized_cone_weights (hm : 0 < m) (hh : 0 < h) {ω : Fin j → StepBounds (2 * m * h) (k * ϱ)}
    (hω : ∑ i, totalMultiplicity (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (totalMultiplicity (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← Finset.sum_div, ← Nat.cast_sum, hω]
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem sum_secondary_coefficients (hh : 0 < h) {ω : Fin j → StepBounds (2 * m * h) (k * ϱ)}
    (hω : ∑ i, totalMultiplicity (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, gluingError ε q (ω i) = secondaryExponentRate ε m q ϱ * (h * k * j : ℕ) := by
  simp only [gluingError, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Nat.cast_sum, hω, secondaryExponentRate]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
    ring
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem combined_error_le_geometric (hL : Split2 L e b) (hProductLeHalf : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) {M N : ℕ}
    (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  subst hN
  have h2 : (ρ + 2) * M - ρ * M = 2 * M := by rw [add_mul, Nat.add_sub_cancel_left]
  have he : 0 ≤ e := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have hp : (3 ^ (ρ + 2) * e ^ ρ * b ^ 2) ^ M ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_left₀ (by positivity) hProductLeHalf M
  rw [h2, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  rw [one_div_pow] at hp
  linarith [show (2 : ℝ) / 2 ^ M = 1 / 2 ^ M + 1 / 2 ^ M by ring]

theorem eventually_tensorPower_estimate (hL : Split2 L e b) (hProductLeHalf : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : ImportedBelow ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε)
    (hm : 0 < m) (hh : 0 < h) (k : ℕ) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      secondaryExponentRate ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        BoundedExpansion θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (Real.exp ((3 * (2 * m * h : ℕ) ^ 2 * Real.log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (Real.exp (r * (j + α + β))) (scale2 j (boundaryTensorWithDiagonal q (line_estimates (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (tensor2 (scale2 α T₁) (scale2 β T₂)) := by
  obtain ⟨r, hr⟩ := eventually_bigTensor_heightSumDecomp
    (fun p : StepBounds (2 * m * h) (k * (ρ + 2)) => boundaryTensorWithDiagonal q (glue2 L p.1.1)) T₁ T₂ h₁ h₂ _ _
    (fun _ => by positivity) (gluingError_nonneg hε) (hB h _ hh)
  refine ⟨r, ?_⟩
  filter_upwards [hr] with j hj α β hα hβ θ
  set M := j * k * (2 * m * h) ^ 2
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by ring
  obtain ⟨θ₁, Z, hZSpec⟩ :=
    exists_approx_sum_multiplicity (m := m) (h := h) (k := k * (ρ + 2)) (j := j) (q := q) hL M (ρ * M) θ
  refine (boundedExpansion_of_sum_decomp (J := Real.exp j) _ _ (fun τ hτ => ?_) θ₁ Z
    fun z => (hZSpec z).trans (combined_error_le_geometric hL hProductLeHalf hN)).mono le_rfl
    ((mul_le_mul_of_nonneg_right (card_admissibleMultiplicity_le ..) (Real.exp_pos _).le).trans_eq ?_) le_rfl
  · obtain ⟨ω, hOmegaMem, hOmegaSpec⟩ := exists_step_bounds_extension hτ (by linarith)
    simpa only [hOmegaMem] using hj ω α β (by simpa only [sum_normalized_cone_weights hm hh hOmegaSpec])
      (by simpa only [sum_secondary_coefficients hh hOmegaSpec])
  · rw [← Real.exp_add]
    congr 1
    push_cast
    ring

theorem two_div_pow_le_exp_neg {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) :
    (2 : ℝ) / 2 ^ M ≤ Real.exp (-x) := by
  rw [div_le_iff₀ (by positivity), ← Real.exp_log (two_pos (α := ℝ)), ← Real.exp_nat_mul,
    ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_gt_d9])

theorem div_succ_rounding_bounds {w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := Nat.div_add_mod n w
  have h2 := Nat.mod_lt n (by omega : w > 0)
  have h3 : 2 * (n / w) ≤ w * (n / w) := Nat.mul_le_mul_right _ hw
  rw [Nat.mul_add, mul_one]
  generalize n / w = d at *
  generalize n % w = r at *
  generalize w * d = p at *
  omega

theorem asympRestricts_of_cone_bounds [Nonempty Q] (hL : Split2 L e b) (hProductLeHalf : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : ImportedBelow ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε)
    (hm : 0 < m)    {β : ℕ} (hβ : secondaryExponentRate ε m q (ρ + 2) + 1 ≤ β) :
    AsympRestricts GrowthClass.allFunctions (lineDiagonalTensor m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q))
      (tensor2 (scale2 (2 * m + 1) T₁) (scale2 β T₂)) := by
  refine asympRestricts_of_bounded_expansion (V := ExtendedGridPoint m) ((h₁.1.scale2 _).tensor2 (h₂.1.scale2 _)) fun η hη C hC => ?_
  set h := ⌈2 * C⌉₊
  have hTwoCLeH : 2 * C ≤ h := Nat.le_ceil _
  have hh : 0 < h := Nat.ceil_pos.2 (by linarith)
  obtain ⟨k, hkLower, hk⟩ := exists_log_le_linear (3 * ((2 * m * h : ℕ) : ℝ) ^ 2) (ρ + 2) (half_pos hη)
  obtain ⟨r, hr⟩ := eventually_tensorPower_estimate hL hProductLeHalf hB h₁ h₂ hε hm hh k
  have hw : 2 ≤ h * k := le_mul_of_one_le_of_le hh hkLower
  have hR := secondaryExponentRate_nonneg (m := m) (q := q) hε (by omega : 1 ≤ ρ + 2)
  have hj : Tendsto (fun n => n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, eventually_ge_atTop (h * k + 2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (2 * ((2 * m + secondaryExponentRate ε m q (ρ + 2)) * (h * k) + 1)),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos (pow_pos hη 2))).eventually_ge_atTop
      (|r| * (2 * m + 2 + β))] with n hn1 hn2 hn3 hNBound21 θ
  obtain ⟨hScaledLe, hTagCapacity, hFirstCard⟩ := div_succ_rounding_bounds hw n
  set j := n / (h * k) + 1
  obtain ⟨s, hs⟩ := exists_tensorPow_reduction (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) hScaledLe
  have hn2Right := le_of_add_le_right hn2
  have hn2Left := le_of_add_le_left hn2
  have hm1 : 1 ≤ m := hm
  have hOneLeH : 1 ≤ h := hh
  rify at hScaledLe hTagCapacity hFirstCard hn2Right hn2Left hm1 hOneLeH
  have hhk : (0 : ℝ) ≤ h * k := by positivity
  have hkj : (k * j : ℝ) ≤ 2 * n := by
    linarith [mul_le_mul_of_nonneg_right hOneLeH (mul_nonneg k.cast_nonneg j.cast_nonneg)]
  refine ((boundedExpansion_of_pullback (hn1 (n * (2 * m + 1)) (n * β) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left hTagCapacity m.cast_nonneg, mul_nonneg hR hhk]) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left hTagCapacity hR, mul_le_mul_of_nonneg_left hβ n.cast_nonneg,
        mul_nonneg m.cast_nonneg hhk]) θ) (fun _ => s) hs).right
    ((((tensorPow_mul T₁ n _).1.tensor2 (tensorPow_mul T₂ n β).1).trans (tensorPow_tensor _ _ n).2).toHeightRestricts2 le_rfl)).mono ?_
    (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hk j.cast_nonneg,
      mul_le_mul_of_nonneg_left hkj hη.le])) ?_
  · rw [neg_mul]
    refine two_div_pow_le_exp_neg (by nlinarith) ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left hScaledLe h.cast_nonneg,
      le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ h * (h * k * j))
        (one_le_pow₀ hm1 : (1 : ℝ) ≤ m ^ 2),
      mul_le_mul_of_nonneg_right hTwoCLeH n.cast_nonneg]
  · rw [mul_one, Real.exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (le_abs_self r)
        (by positivity : (0 : ℝ) ≤ j + n * (2 * m + 1) + n * β),
      mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) ≤ n) (abs_nonneg r),
      mul_le_mul_of_nonneg_right hNBound21 n.cast_nonneg, mul_nonneg hη.le n.cast_nonneg,
      Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le n.cast_nonneg)]

end AuxiliaryBounds9

end AuxiliaryTheory
