/- Reading edition
Establishes arithmetic laws for valuation orders, constructs their decreasing additive
subgroups, and characterizes residue equality and relative approximation through
differences.
-/

module
public import P.Consequences.E.EntropySumProductStateDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.ValuationSubgroups
open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K] (q : HeightOneSpectrum (𝓞 K))

theorem valuation_order_zero : valuationOrder2 q (0 : K) = 0 := by
  simp [valuationOrder2]

theorem valuation_neg (x : K) : valuationOrder2 q (-x) = valuationOrder2 q x := by
  simp [valuationOrder2, Valuation.map_neg]

theorem valuation_order_sub_comm (x y : K) : valuationOrder2 q (x - y) = valuationOrder2 q (y - x) := by
  rw [← neg_sub, valuation_neg]

theorem valuation_mul4 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : valuationOrder2 q (x * y) = valuationOrder2 q x + valuationOrder2 q y := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  simp only [valuationOrder2, map_mul, WithZero.log_mul hx' hy']
  ring

theorem valuation_inv2 (x : K) : valuationOrder2 q x⁻¹ = -valuationOrder2 q x := by
  simp [valuationOrder2, map_inv₀, WithZero.log_inv]

theorem valuation_div2 {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : valuationOrder2 q (x / y) = valuationOrder2 q x - valuationOrder2 q y := by
  rw [div_eq_mul_inv, valuation_mul4 q hx (inv_ne_zero hy), valuation_inv2]
  ring

theorem min_valuation_order_le_add {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (valuationOrder2 q x) (valuationOrder2 q y) ≤ valuationOrder2 q (x + y) := by
  have hx' : q.valuation K x ≠ 0 := by simpa using hx
  have hy' : q.valuation K y ≠ 0 := by simpa using hy
  have hxy' : q.valuation K (x + y) ≠ 0 := by simpa using hxy
  have h := Valuation.map_add (q.valuation K) x y
  simp only [valuationOrder2]
  rcases le_total (q.valuation K x) (q.valuation K y) with hle | hle
  · rw [max_eq_right hle] at h
    have := (WithZero.log_le_log hxy' hy').2 h
    exact (min_le_right _ _).trans (by omega)
  · rw [max_eq_left hle] at h
    have := (WithZero.log_le_log hxy' hx').2 h
    exact (min_le_left _ _).trans (by omega)

def valuationSubgroup (n : ℤ) : AddSubgroup K where
  carrier := {x | x = 0 ∨ n ≤ valuationOrder2 q x}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro x y hx hy
    by_cases hxy : x + y = 0
    · exact Or.inl hxy
    right
    rcases hx with hx | hx
    · subst hx
      rcases hy with hy | hy
      · simp [hy] at hxy
      · simpa using hy
    rcases hy with hy | hy
    · subst hy
      simpa using hx
    by_cases hx0 : x = 0
    · subst hx0
      simpa using hy
    by_cases hy0 : y = 0
    · subst hy0
      simpa using hx
    exact (le_min hx hy).trans (min_valuation_order_le_add q hx0 hy0 hxy)
  neg_mem' := by
    intro x hx
    rcases hx with hx | hx
    · exact Or.inl (by simp [hx])
    · exact Or.inr (by rw [valuation_neg]; exact hx)

theorem mem_valuation_subgroup_iff {n : ℤ} {x : K} : x ∈ valuationSubgroup q n ↔ x = 0 ∨ n ≤ valuationOrder2 q x := Iff.rfl

theorem valuation_subgroup_antitone {n n' : ℤ} (h : n ≤ n') : valuationSubgroup q n' ≤ valuationSubgroup q n := by
  intro x hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr (h.trans hx)

theorem mul_mem_valuation_subgroup {n : ℤ} {x c : K} (hx : x ∈ valuationSubgroup q n) (hc : c ≠ 0) :
    x * c ∈ valuationSubgroup q (n + valuationOrder2 q c) := by
  rcases hx with hx | hx
  · exact Or.inl (by simp [hx])
  by_cases hx0 : x = 0
  · exact Or.inl (by simp [hx0])
  · exact Or.inr (by rw [valuation_mul4 q hx0 hc]; omega)

theorem residue_apply_eq_coset {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x : K)
    (hq : q ∈ P) : localBallFamily P n x q = {y | y - x ∈ valuationSubgroup q (n q)} := by
  ext y
  simp [localBallFamily, hq, mem_valuation_subgroup_iff, sub_eq_zero]

theorem residue_apply_eq_iff_sub_mem {P : Finset (HeightOneSpectrum (𝓞 K))} (n : HeightOneSpectrum (𝓞 K) → ℤ) (x y : K)
    (hq : q ∈ P) : localBallFamily P n x q = localBallFamily P n y q ↔ x - y ∈ valuationSubgroup q (n q) := by
  rw [residue_apply_eq_coset q n x hq, residue_apply_eq_coset q n y hq]
  constructor
  · intro h
    have hx : x ∈ {z : K | z - x ∈ valuationSubgroup q (n q)} := by simp
    rw [h] at hx
    exact hx
  · intro h
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hz
      have := (valuationSubgroup q (n q)).add_mem hz h
      simpa [sub_add_sub_cancel] using this
    · intro hz
      have := (valuationSubgroup q (n q)).sub_mem hz h
      simpa [sub_sub_sub_cancel_left] using this

theorem valuation_order_div_sub_one_ge {c₀ c₁ : K} {k : ℤ} (h₀ : c₀ ≠ 0) (h₁₀ : c₁ ≠ c₀)
    (hk : k ≤ valuationOrder2 q (c₁ - c₀)) : k - valuationOrder2 q c₀ ≤ valuationOrder2 q (c₁ / c₀ - 1) := by
  have hsub : c₁ - c₀ ≠ 0 := sub_ne_zero.2 h₁₀
  have : c₁ / c₀ - 1 = (c₁ - c₀) / c₀ := by field_simp
  rw [this, valuation_div2 q hsub h₀]
  omega

end ArithmeticResults.SumProduct2.ValuationSubgroups
