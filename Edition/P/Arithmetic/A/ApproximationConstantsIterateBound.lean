/- Reading edition
Bounds a geometric sum by an explicit polynomial in D and combines this with growth
iterates to give approximation constants bounded by six further iterations.
-/

module
public import P.Arithmetic.G.GrowthIterateCardinalityBounds
public import P.Arithmetic.R.ReducedBasisAssembly

@[expose] public section

noncomputable section

open NumberField Module
open ArithmeticCore.V.Vojta

namespace ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates

private lemma geom_sum_le_poly (d D : ℕ) (hD : 1 ≤ D) :
    1 + ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i ≤
      ((d * 2 ^ ((d + 1) * d) + 1 : ℕ) : ℝ) * (D : ℝ) ^ (d * 2 ^ ((d + 1) * d) + 1) := by
  set c := d * 2 ^ ((d + 1) * d) + 1 with hc
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hdc : d ≤ c := by
    have : d ≤ d * 2 ^ ((d + 1) * d) := Nat.le_mul_of_pos_right d (Nat.two_pow_pos _)
    omega
  have hPointwise : ∀ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i ≤ 2 ^ ((d + 1) * d) * (D : ℝ) ^ c := by
    intro i hi
    have auxiliaryBlockCompatibility : i < d := Finset.mem_range.mp hi
    rw [mul_pow, ← pow_mul]
    gcongr
    · exact one_le_two
    · omega
  calc 1 + ∑ i ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * D) ^ i
      ≤ (D : ℝ) ^ c + ∑ _i ∈ Finset.range d, 2 ^ ((d + 1) * d) * (D : ℝ) ^ c :=
        add_le_add (one_le_pow₀ hD1) (Finset.sum_le_sum hPointwise)
    _ = (c : ℝ) * (D : ℝ) ^ c := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hc]
        push_cast
        ring

private lemma geom_exponent_le_iterate {G : ℕ → ℕ} (hG : Good G) {i b d : ℕ} (hd : d ≤ G^[i] b) :
    d * 2 ^ ((d + 1) * d) + 1 ≤ G^[i + 5] b := by
  have h1 : d + 1 ≤ G^[i + 1] b := hG.add_one_le_iterate_succ hd
  have h2 : (d + 1) * d ≤ G^[i + 2] b := hG.val_prod_le_add h1 (hG.up hd (by omega))
  have h3 : 2 ^ ((d + 1) * d) ≤ G^[i + 3] b := hG.two_pow_le_growth h2
  have h4 : d * 2 ^ ((d + 1) * d) ≤ G^[i + 4] b := hG.val_prod_le_add (hG.up hd (by omega)) h3
  exact hG.add_one_le_iterate_succ h4

theorem approximation_constants_iterate {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} (K : Type) [Field K] [NumberField K]
    (hd : finrank ℚ K ≤ G^[i] b) :
    ∃ κ : ℝ, 1 ≤ κ ∧ κ ≤ (G^[i + 6] b : ℕ) * ((discr K).natAbs : ℝ) ^ G^[i + 6] b ∧ integralApproximation K κ ∧
      simultaneousDirichlet K (⌈8 * κ⌉₊ ^ finrank ℚ K) := by
  obtain ⟨θ, hθ, hH⟩ := small_primitive_element_exists K
  have hD1 : (1 : ℝ) ≤ (discr K).natAbs := one_le_abs_discr2 K
  have hD : 1 ≤ (discr K).natAbs := by exact_mod_cast hD1
  set d := finrank ℚ K
  set c := d * 2 ^ ((d + 1) * d) + 1
  have hc : c ≤ G^[i + 6] b := hG.up (geom_exponent_le_iterate hG hd) (by omega)
  refine ⟨1 + ∑ j ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * ((discr K).natAbs : ℝ)) ^ j, ?_, ?_,
    integral_approx_from_primitive power_basis_interpolation K θ _ hθ hH,
    dirichlet_approx_from_primitive power_basis_interpolation K θ _ hθ hH⟩
  · have : 0 ≤ ∑ j ∈ Finset.range d, ((2 : ℝ) ^ (d + 1) * ((discr K).natAbs : ℝ)) ^ j :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  · refine (geom_sum_le_poly d _ hD).trans ?_
    have hc' : (c : ℝ) ≤ (G^[i + 6] b : ℕ) := by exact_mod_cast hc
    gcongr

end ArithmeticCore.FrobeniusProjectiveFiltration.ReducedBasisEstimates
