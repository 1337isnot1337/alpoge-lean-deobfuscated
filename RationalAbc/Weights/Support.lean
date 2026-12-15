import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import RationalAbc.Weights.Coordinates
import RationalAbc.Weights.Geometric
import RationalAbc.Weights.Kernel

/-!
# Building the polynomial from a weighted kernel vector

Project 11, P.M66244. Prescribe the total degree N pᵐ. A column is a
choice of the two tails of exponents and the first level zero exponent.
The remaining exponent is forced. In each frame there are two kinds of
coefficients we want to kill. Low degree rows test the first slot before
substitution. Excess rows test the degree after substituting a power e ≥ 2.

The count bounds the combined mass of all these rows. The frame and
substitution hypotheses control which matrix entries can be nonzero.
Together they give a finitely supported solution. Distinct columns encode
distinct monomials, so the resulting polynomial cannot vanish.
-/

open MvPolynomial

noncomputable section

namespace RationalAbcReading.WeightedCount.Support

-- Project 11 · P.M66244 · lines 10–48
namespace PolynomialWithSupport

variable {m : ℕ}

-- Read a multi-index as two lists, each with m + 1 entries.
def coord (l : Fin 2) (j : Fin (m + 1)) : WittCoordIdx (constantDepth 2 (m + 1)) := ⟨(l, j), j.2⟩

def exponents (b : WittMultiIndex (constantDepth 2 (m + 1))) (l : Fin 2) (j : Fin (m + 1)) : ℕ := b (coord l j)

-- The head c records level zero. The tail α records levels 1 through m.
def pack (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) : WittMultiIndex (constantDepth 2 (m + 1)) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    (![(Fin.cons c α : Fin (m + 1) → ℕ), (Fin.cons c' α' : Fin (m + 1) → ℕ)] v.1.1) ⟨v.1.2, v.2⟩

theorem exponents_pack_zero (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    exponents (pack c α c' α') 0 = Fin.cons c α := rfl

theorem exponents_pack_one (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    exponents (pack c α c' α') 1 = Fin.cons c' α' := rfl

theorem exponents_zero_zero (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    exponents b 0 0 = b ⟨(0, 0), Nat.succ_pos m⟩ := rfl

theorem ext_exponents {b b' : WittMultiIndex (constantDepth 2 (m + 1))} (h : ∀ l, exponents b l = exponents b' l) :
    b = b' := by
  ext ⟨⟨l, j⟩, hj⟩
  exact congrFun (h l) ⟨j, hj⟩

theorem eq_pack (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    b = pack (exponents b 0 0) (Fin.tail (exponents b 0))
      (exponents b 1 0) (Fin.tail (exponents b 1)) := by
  refine ext_exponents fun l => ?_
  fin_cases l
  · exact (Fin.cons_self_tail (exponents b 0)).symm
  · exact (Fin.cons_self_tail (exponents b 1)).symm

theorem pack_eq_of_heads (b : WittMultiIndex (constantDepth 2 (m + 1))) {c c' : ℕ} (hc : c = exponents b 0 0)
    (hc' : c' = exponents b 1 0) :
    pack c (Fin.tail (exponents b 0)) c' (Fin.tail (exponents b 1)) = b := by
  subst hc hc'
  exact (eq_pack b).symm

-- Project 11 · P.M66244 · lines 50–100
-- Sum over slots and levels instead of the subtype of valid coordinates.
theorem weight_sum {M : Type*} [AddCommMonoid M] (w : WittCoordIdx (constantDepth 2 (m + 1)) → M)
    (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    Finsupp.weight w b = ∑ l : Fin 2, ∑ j : Fin (m + 1), exponents b l j • w (coord l j) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } _ _ fun _ => rfl

theorem slotDegree_sum (p : ℕ) (b : WittMultiIndex (constantDepth 2 (m + 1))) (l : Fin 2) :
    slotDegree p b l = ∑ j : Fin (m + 1), exponents b l j * p ^ (j : ℕ) := by
  rw [slotDegree, weight_sum]
  fin_cases l <;> simp [coord]

-- Level zero contributes to the degree but has zero cost in the count.
theorem slotDegree_head_tail (p : ℕ) (b : WittMultiIndex (constantDepth 2 (m + 1))) (l : Fin 2) :
    slotDegree p b l = exponents b l 0 + pDegree p (Fin.tail (exponents b l)) := by
  rw [slotDegree_sum, Fin.sum_univ_succ, pDegree]
  simp [Fin.tail, mul_comm]

theorem slotDegree_pack (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    slotDegree p (pack c α c' α') 0 = c + pDegree p α ∧
      slotDegree p (pack c α c' α') 1 = c' + pDegree p α' := by
  refine ⟨?_, ?_⟩ <;>
    simp only [slotDegree_head_tail, exponents_pack_zero, exponents_pack_one, Fin.cons_zero,
      Fin.tail_cons]

theorem monomialWeight_tails (p : ℕ) (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    monomialWeight p m b = levelWeight p (Fin.tail (exponents b 0)) + levelWeight p (Fin.tail (exponents b 1)) := by
  rw [monomialWeight, weight_sum, Fin.sum_univ_two, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [levelWeight, Fin.tail, coord, mul_comm]

theorem monomialWeight_pack (p : ℕ) (c : ℕ) (α : Fin m → ℕ) (c' : ℕ) (α' : Fin m → ℕ) :
    monomialWeight p m (pack c α c' α') = levelWeight p α + levelWeight p α' := by
  rw [monomialWeight_tails, exponents_pack_zero, exponents_pack_one, Fin.tail_cons,
    Fin.tail_cons]

-- At constant depth the normalizing denominator is common to both slots.
theorem indexWeight_eq (p : ℕ) (hp : p ≠ 0) (ω : Fin 2 → ℝ) (b : WittMultiIndex (constantDepth 2 (m + 1))) :
    indexWeight p ω b = (ω 0 * slotDegree p b 0 + ω 1 * slotDegree p b 1) / (p : ℝ) ^ m := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [indexWeight, weight_sum, slotDegree_sum, slotDegree_sum, Fin.sum_univ_two]
  simp only [coordWeight, constantDepth, coord, nsmul_eq_mul]
  push_cast
  rw [add_div, Finset.mul_sum, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> field_simp <;> ring

-- A violation of the support inequality forces the first tail past the excess threshold.
theorem excess_of_failure {scaledD scaledI c s u e0 : ℕ} (hcs : c = scaledD + scaledI + s)
    (h : (e0 + 2 + 1) * c < (e0 + 2 - 1) * scaledD + (c + u)) : scaledD + (e0 + 2) * (scaledI + s) < u := by
  subst hcs
  simp only [Nat.add_succ_sub_one] at h
  nlinarith

-- Project 11 · P.M66244 · lines 102–123
section Linear
variable {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem monomial_eq_smul (a : WittMultiIndex dep) (t : K) : monomial a t = t • monomial a 1 := by
  rw [smul_monomial, smul_eq_mul, mul_one]

-- Applying f and extracting a coefficient is linear in the unknowns u.
theorem coeff_linear_combination {A : Type*}
    (f : WittCoordinatePolynomial K dep →ₗ[K] WittCoordinatePolynomial K dep)
    (u : A →₀ K) (g : A → WittMultiIndex dep)
    (b : WittMultiIndex dep) :
    (f (u.sum fun a t => monomial (g a) t)).coeff b =
      u.sum fun a t => t * (f (monomial (g a) 1)).coeff b := by
  simp only [Finsupp.sum, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [monomial_eq_smul, map_smul, coeff_smul, smul_eq_mul]

-- A surviving output term has at least one contributing input term.
theorem support_preimage (f : WittCoordinatePolynomial K dep →ₗ[K] WittCoordinatePolynomial K dep)
    (Q : WittCoordinatePolynomial K dep) {b : WittMultiIndex dep}
    (hb : b ∈ (f Q).support) : ∃ a ∈ Q.support, b ∈ (f (monomial a 1)).support := by
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum] at hb
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [monomial_eq_smul, map_smul, coeff_smul, smul_eq_mul] at hne
  exact ⟨a, ha, mem_support_iff.2 (right_ne_zero_of_mul hne)⟩

end Linear

-- Project 11 · P.M66244 · lines 125–166
-- The second head fills the remaining degree up to N pᵐ.
private def columnIndex (p N : ℕ) (x : ℕ × (Fin m → ℕ) × (Fin m → ℕ)) : WittMultiIndex (constantDepth 2 (m + 1)) :=
  pack x.1 x.2.1 (N * p ^ m - x.1 - pDegree p x.2.1 - pDegree p x.2.2) x.2.2

-- After substitution the first head already accounts for the entire original first degree.
private def excessRowIndex (p D i N : ℕ) (x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ)) :
    WittMultiIndex (constantDepth 2 (m + 1)) :=
  pack (D * p ^ m + i * p ^ m + x.1.2) x.2.1
    (N * p ^ m - (D * p ^ m + i * p ^ m + x.1.2) - pDegree p x.2.2) x.2.2

private def constraintWeight (p m D i : ℕ) {q : ℕ} (c : Fin q × (LowDegreeIndex p m D i ⊕ ExcessIndex p m D i)) : ℕ :=
  Sum.elim (fun x => levelWeight p x.1.2.1 + levelWeight p x.1.2.2) (fun x => levelWeight p x.1.2.1 + levelWeight p x.1.2.2)
    c.2

-- Each row extracts one forbidden coefficient. The right summand uses e = e₀ + 2.
private def constraintMatrix (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m D i N : ℕ) {q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (LowDegreeIndex p m D i ⊕ ExcessIndex p m D i)) (a : MonomialIndex p m N) : K :=
  Sum.elim
    (fun x => (changeFrame p K m (B' c.1) (monomial (columnIndex p N a.1) 1)).coeff (columnIndex p N x.1))
    (fun x => (substitutePower p K m (x.1.1.1 + 2) (changeFrame p K m (B' c.1)
      (monomial (columnIndex p N a.1) 1))).coeff (excessRowIndex p D i N x.1)) c.2

-- Summing over frames gives the factor q in the dimension inequality.
private theorem row_mass_lt_column_mass (count : WeightedDimensionBound) {p m q D i N : ℕ} {T : ℝ} (hp : 2 ≤ p)
    (hq : 2 ≤ q) (hT : 0 < T) (hm : 1 ≤ m) (hi : 1 ≤ i) (hBalance : HarmonicBalance q m D i N T) :
    ∑' c : Fin q × (LowDegreeIndex p m D i ⊕ ExcessIndex p m D i), weightBase p m T ^ constraintWeight p m D i c <
      ∑' a : MonomialIndex p m N, weightBase p m T ^ (levelWeight p a.1.2.1 + levelWeight p a.1.2.2) := by
  refine lt_of_eq_of_lt ?_ (count q p m D i N T hq hp hT hm hi hBalance)
  rw [ENNReal.tsum_prod', tsum_congr fun _ => Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [constraintWeight, Sum.elim_inl, Sum.elim_inr, tsum_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

-- A nonzero entry can only move weight down, even after both changes of variables.
private theorem matrix_weight_bound (hframe : FrameWeights) (hSubst : SubstitutionSupport) {p : ℕ}
    [Fact p.Prime] {K : Type} [Field K] [CharP K p] {D i N q : ℕ}
    (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K))
    (c : Fin q × (LowDegreeIndex p m D i ⊕ ExcessIndex p m D i)) (a : MonomialIndex p m N)
    (h : constraintMatrix p K m D i N B' c a ≠ 0) :
    constraintWeight p m D i c ≤ levelWeight p a.1.2.1 + levelWeight p a.1.2.2 := by
  obtain ⟨v, x | x⟩ := c
  · have hx := (hframe p K m (B' v) _ _ (mem_support_iff.2 h)).2
    simpa only [constraintWeight, Sum.elim_inl, columnIndex, monomialWeight_pack] using hx
  · obtain ⟨b, hb, hx⟩ :=
      support_preimage (substitutePower p K m (x.1.1.1 + 2)).toLinearMap _ (mem_support_iff.2 h)
    have hx' := ((hSubst p K m (x.1.1.1 + 2) b).1 _ hx).2.2.trans (hframe p K m (B' v) _ b hb).2
    simpa only [constraintWeight, Sum.elim_inr, columnIndex, excessRowIndex, monomialWeight_pack] using hx'

-- Project 11 · P.M66244 · lines 168–208
section Poly
variable {K : Type} [Field K] {p N : ℕ}

private def buildPolynomial (p N : ℕ) (u : MonomialIndex p m N →₀ K) :
    WittCoordinatePolynomial K (constantDepth 2 (m + 1)) :=
  u.sum fun a t => monomial (columnIndex p N a.1) t

-- The two tails and first head can be read back from the monomial.
private theorem columnIndex_injective :
    Function.Injective fun a : MonomialIndex p m N => columnIndex p N a.1 := by
  intro a a' h
  have h0 := congrArg (fun b => exponents b 0) h
  have h1 := congrArg (fun b => exponents b 1) h
  simp only [columnIndex, exponents_pack_zero, exponents_pack_one, Fin.cons_inj]
    at h0 h1
  exact Subtype.ext (Prod.ext h0.1 (Prod.ext h0.2 h1.2))

-- No other column contributes to this coefficient.
private theorem coeff_buildPolynomial (u : MonomialIndex p m N →₀ K) (a : MonomialIndex p m N) :
    (buildPolynomial p N u).coeff (columnIndex p N a.1) = u a := by
  rw [buildPolynomial, Finsupp.sum, coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · exact fun a' _ hne => by simp [coeff_monomial, columnIndex_injective.ne hne]
  · exact fun ha => by simp [Finsupp.notMem_support_iff.1 ha]

private theorem buildPolynomial_ne_zero {u : MonomialIndex p m N →₀ K} (hu : u ≠ 0) : buildPolynomial p N u ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, u a ≠ 0 := by simpa using DFunLike.ne_iff.1 hu
  intro h
  exact ha (by simpa [h] using (coeff_buildPolynomial u a).symm)

private theorem total_degree_of_mem_support {u : MonomialIndex p m N →₀ K} {b : WittMultiIndex (constantDepth 2 (m + 1))}
    (hb : b ∈ (buildPolynomial p N u).support) : slotDegree p b 0 + slotDegree p b 1 = N * p ^ m := by
  rw [mem_support_iff, buildPolynomial, Finsupp.sum, coeff_sum] at hb
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  obtain rfl : columnIndex p N a.1 = b := by
    by_contra hne
    exact ha (by simp [coeff_monomial, hne])
  obtain ⟨h0, h1⟩ := slotDegree_pack p a.1.1 a.1.2.1
    (N * p ^ m - a.1.1 - pDegree p a.1.2.1 - pDegree p a.1.2.2) a.1.2.2
  rw [columnIndex, h0, h1]
  -- The column bound ensures the natural subtractions in columnIndex are exact.
  have := a.2
  omega

end Poly

-- Project 11 · P.M66244 · lines 210–276
section Bounds
variable {K : Type} [Field K] {p D i N : ℕ} {Q : WittCoordinatePolynomial K (constantDepth 2 (m + 1))}

private theorem mem_exactWeight_of_slotDegrees [Fact p.Prime]
    (hiso : ∀ b ∈ Q.support, slotDegree p b 0 + slotDegree p b 1 = N * p ^ m) : Q ∈ exactWeight p _ K 1 N := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine mem_exactWeight_iff.2 fun b hb => ?_
  have h : (slotDegree p b 0 : ℝ) + slotDegree p b 1 = N * (p : ℝ) ^ m := by exact_mod_cast hiso b hb
  have hp' : (p : ℝ) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  rw [indexWeight_eq p hp, Pi.one_apply, Pi.one_apply, one_mul, one_mul, h, mul_div_cancel_right₀ _ hp']

-- A term of smaller degree would reconstruct a low degree row with nonzero coefficient.
private theorem lower_bound_of_low_rows (hiso : ∀ b ∈ Q.support, slotDegree p b 0 + slotDegree p b 1 = N * p ^ m)
    (hLow : ∀ x : LowDegreeIndex p m D i, Q.coeff (columnIndex p N x.1) = 0) :
    ∀ b ∈ Q.support, (D + i) * p ^ m ≤ slotDegree p b 0 := by
  intro b hb
  by_contra hlt
  push Not at hlt
  have hbt := hiso b hb
  rw [slotDegree_head_tail] at hlt
  have h0 := hLow ⟨(exponents b 0 0, Fin.tail (exponents b 0), Fin.tail (exponents b 1)), hlt⟩
  have hc' : N * p ^ m - exponents b 0 0 - pDegree p (Fin.tail (exponents b 0)) -
      pDegree p (Fin.tail (exponents b 1)) = exponents b 1 0 := by
    rw [slotDegree_head_tail, slotDegree_head_tail] at hbt
    omega
  rw [columnIndex, pack_eq_of_heads b rfl hc'] at h0
  exact (mem_support_iff.1 hb) h0

private theorem mem_weightAtLeast_of_slotDegree [Fact p.Prime]
    (hLow : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ slotDegree p b 0) :
    Q ∈ weightAtLeast p _ K (indicatorWeight {0}) (D + i) := by
  have hp : p.Prime := Fact.out
  refine mem_weightAtLeast_iff.2 fun b hb => ?_
  rw [indexWeight_eq p hp.ne_zero, le_div_iff₀ (pow_pos (Nat.cast_pos.2 hp.pos) m)]
  simp only [indicatorWeight, Fin.isValue, Finset.mem_singleton, ↓reduceIte, one_mul, one_ne_zero, zero_mul,
    add_zero]
  exact_mod_cast hLow b hb

-- For e = 1 the substitution hypothesis suffices. For e ≥ 2 use the excess equations.
private theorem support_of_excess_rows (hSubst : SubstitutionSupport) [Fact p.Prime] [CharP K p]
    (hiso : ∀ b ∈ Q.support, slotDegree p b 0 + slotDegree p b 1 = N * p ^ m)
    (hLow : ∀ b ∈ Q.support, (D + i) * p ^ m ≤ slotDegree p b 0)
    (hExcess : ∀ x : ExcessIndex p m D i, (substitutePower p K m (x.1.1.1 + 2) Q).coeff (excessRowIndex p D i N x.1) = 0)
    {e : ℕ} (he : 1 ≤ e) : SupportCondition p K m e ((e - 1) * (D * p ^ m)) Q := by
  intro b hb
  obtain ⟨a, ha, hb'⟩ := support_preimage (substitutePower p K m e).toLinearMap _ hb
  obtain ⟨hc, h1, -⟩ := (hSubst p K m e a).1 b hb'
  rcases Nat.lt_or_ge e 2 with heCase | heCase
  · obtain rfl : e = 1 := by omega
    simpa using (hSubst p K m 1 a).2 b hb'
  · obtain ⟨e0, rfl⟩ : ∃ e0, e = e0 + 2 := ⟨e - 2, by omega⟩
    have hlo : D * p ^ m + i * p ^ m ≤ slotDegree p a 0 := by
      rw [← add_mul]
      exact hLow a ha
    have hia := hiso a ha
    rw [← exponents_zero_zero] at hc ⊢
    -- Write the first head as the required lower bound plus a slack variable s.
    obtain ⟨s, hs⟩ : ∃ s, exponents b 0 0 = D * p ^ m + i * p ^ m + s :=
      ⟨slotDegree p a 0 - (D * p ^ m + i * p ^ m), by rw [hc]; omega⟩
    by_contra hlt
    push Not at hlt
    rw [slotDegree_head_tail p b 0] at hlt
    -- This is exactly the row indexed by e₀, s and the two surviving tails.
    have h0 := hExcess ⟨((e0, s), Fin.tail (exponents b 0), Fin.tail (exponents b 1)), excess_of_failure hs hlt⟩
    have hb1 := slotDegree_head_tail p b 1
    have hc' : N * p ^ m - (D * p ^ m + i * p ^ m + s) - pDegree p (Fin.tail (exponents b 1)) =
        exponents b 1 0 := by
      omega
    rw [excessRowIndex, pack_eq_of_heads b hs.symm hc'] at h0
    exact (mem_support_iff.1 hb) h0

end Bounds

-- Project 11 · P.M66244 · lines 278–303
end PolynomialWithSupport

open PolynomialWithSupport

theorem polynomial_of_dimension : SupportFromDimension := by
  intro count hframe hSubst p _ K _ _ m q D i N T B' hq hT hm hi hBalance
  have hp : p.Prime := Fact.out
  -- One solution u works simultaneously for all frames and all powers.
  obtain ⟨u, hu0, hu⟩ := exists_nonzero_kernel_of_weighted_lt (k := K)
    (fun a : MonomialIndex p m N => levelWeight p a.1.2.1 + levelWeight p a.1.2.2) (constraintWeight p m D i)
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)) (weightBase_lt_one hp.two_le hT)
    (row_mass_lt_column_mass count hp.two_le hq hT hm hi hBalance) (constraintMatrix p K m D i N B')
    (matrix_weight_bound hframe hSubst B')
  -- The change of frame preserves the total degree on every contributing term.
  have hiso : ∀ v, ∀ b ∈ (changeFrame p K m (B' v) (buildPolynomial p N u)).support,
      slotDegree p b 0 + slotDegree p b 1 = N * p ^ m := by
    intro v b hb
    obtain ⟨a, ha, hb⟩ := support_preimage (changeFrame p K m (B' v)).toLinearMap _ hb
    rw [(hframe p K m (B' v) a b hb).1]
    exact total_degree_of_mem_support ha
  -- Apply the two summands of the kernel equations to the corresponding coefficients.
  have hLow v := lower_bound_of_low_rows (hiso v) fun x =>
    (coeff_linear_combination (changeFrame p K m (B' v)).toLinearMap u _ _).trans (hu (v, .inl x))
  refine ⟨buildPolynomial p N u, buildPolynomial_ne_zero hu0,
    mem_exactWeight_of_slotDegrees fun b => total_degree_of_mem_support,
    fun v => ⟨mem_weightAtLeast_of_slotDegree (hLow v), fun e he => ?_⟩⟩
  refine support_of_excess_rows hSubst (hiso v) (hLow v) (fun x => ?_) he
  exact (coeff_linear_combination ((substitutePower p K m (x.1.1.1 + 2)).comp (changeFrame p K m (B' v))).toLinearMap u _
    _).trans (hu (v, .inr x))

end RationalAbcReading.WeightedCount.Support
