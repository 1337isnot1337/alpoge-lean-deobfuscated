/- Reading edition
Proves that the valuation budget of a divisor is a nonzero group homomorphism into the
value group, computes it on closures and scalar multiples, and develops effectivity and
scalar comparability of divisors.
-/

import P.SurfaceInequalities.V.ValuationDivisorHeightFramework

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

def supValuationProd (V : ValuationSubring K) (m : Scheme2 K →₀ ℤ) : V.ValueGroup := m.prod fun S k => S.1.sup V.valuation ^ k

theorem sup_valuation_ne_zero (V : ValuationSubring K) (S : Scheme2 K) : S.1.sup V.valuation ≠ 0 := by
  obtain ⟨s, hs, h0⟩ := S.2
  intro h
  have := Finset.le_sup (f := V.valuation) hs
  rw [h] at this
  exact h0 (by simpa using this)

theorem supValuationProd_ne_zero (V : ValuationSubring K) (m : Scheme2 K →₀ ℤ) : supValuationProd V m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun S _ => zpow_ne_zero _ (sup_valuation_ne_zero V S)

theorem supProduct_add (V : ValuationSubring K) (m m' : Scheme2 K →₀ ℤ) : supValuationProd V (m + m') = supValuationProd V m * supValuationProd V m' :=
  Finsupp.prod_add_index' (fun _ => zpow_zero _) fun S _ _ => zpow_add₀ (sup_valuation_ne_zero V S) _ _

theorem supProduct_nsmul (V : ValuationSubring K) (n : ℕ) (m : Scheme2 K →₀ ℤ) : supValuationProd V (n • m) = supValuationProd V m ^ n := by
  induction n with
  | zero => simp [supValuationProd]
  | succ n ih => rw [succ_nsmul, supProduct_add, ih, pow_succ]

theorem pow_left_injective2 {V : ValuationSubring K} {a b : V.ValueGroup} {n : ℕ} (hn : n ≠ 0) (h : a ^ n = b ^ n) : a = b :=
  (pow_left_inj₀ zero_le zero_le hn).mp h

theorem pow_le_pow_iff_of_ne_zero {V : ValuationSubring K} {a b : V.ValueGroup} {n : ℕ} (hn : n ≠ 0) : a ^ n ≤ b ^ n ↔ a ≤ b :=
  pow_le_pow_iff_left₀ zero_le zero_le hn

theorem generalPosition_add_mul {D D' : RationalDivisor K} {V : ValuationSubring K} {u u' : K} (h : RepresentsDivisorValuation D V u) (h' : RepresentsDivisorValuation D' V u') :
    RepresentsDivisorValuation (D + D') V (u * u') := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  obtain ⟨n', m', hn', hm', hu'⟩ := h'
  refine ⟨n * n', n' • m + n • m', Nat.mul_pos hn hn', fun S => by simp [hm, hm']; ring, ?_⟩
  change _ = supValuationProd V _
  change _ = supValuationProd V _ at hu hu'
  rw [supProduct_add, supProduct_nsmul, supProduct_nsmul, ← hu, ← hu', map_mul, mul_pow, ← pow_mul, ← pow_mul, mul_comm n' n]

theorem valuation_eq_of_realizes {D : RationalDivisor K} {V : ValuationSubring K} {u u' : K} (h : RepresentsDivisorValuation D V u) (h' : RepresentsDivisorValuation D V u') :
    V.valuation u = V.valuation u' := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  obtain ⟨n', m', hn', hm', hu'⟩ := h'
  change _ = supValuationProd V _ at hu hu'
  have e : n' • m = n • m' := by
    ext S
    have : ((n' • m) S : ℚ) = (n • m') S := by simp [hm, hm']; ring
    exact_mod_cast this
  apply pow_left_injective2 (Nat.mul_pos hn hn').ne'
  rw [pow_mul, hu, mul_comm n n', pow_mul, hu', ← supProduct_nsmul, ← supProduct_nsmul, e]

theorem realizes_of_valuation_eq {D : RationalDivisor K} {V : ValuationSubring K} {u u' : K} (h : RepresentsDivisorValuation D V u)
    (e : V.valuation u' = V.valuation u) : RepresentsDivisorValuation D V u' := by
  obtain ⟨n, m, hn, hm, hu⟩ := h
  exact ⟨n, m, hn, hm, e ▸ hu⟩

theorem ne_zero_of_realizes {D : RationalDivisor K} {V : ValuationSubring K} {u : K} (h : RepresentsDivisorValuation D V u) : u ≠ 0 := by
  obtain ⟨n, m, hn, -, hu⟩ := h
  rintro rfl
  exact supValuationProd_ne_zero V m (by rw [supValuationProd, ← hu]; simp [hn.ne'])

variable [IsAlgClosed K]

theorem exists_generalPosition (D : RationalDivisor K) (V : ValuationSubring K) : ∃ u, RepresentsDivisorValuation D V u := by
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨1, 1, 0, one_pos, by simp, by simp⟩
  | add D D' h h' => exact ⟨_, generalPosition_add_mul h.choose_spec h'.choose_spec⟩
  | single S q =>
    obtain ⟨a, ha⟩ := V.valuation_surjective (supValuationProd V (Finsupp.single S q.num))
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq a q.pos
    refine ⟨u, q.den, Finsupp.single S q.num, q.pos, fun T => ?_, by rw [← map_pow, hu, ha]; rfl⟩
    by_cases h : S = T
    · subst h; simp [Rat.den_mul_eq_num]
    · simp [h]

theorem generalPosition_iff_valuation_eq {D : RationalDivisor K} {V : ValuationSubring K} {u : K} : RepresentsDivisorValuation D V u ↔ V.valuation u = divisorValue D V :=
  ⟨fun h => valuation_eq_of_realizes h (Classical.epsilon_spec (exists_generalPosition D V)),
    realizes_of_valuation_eq (Classical.epsilon_spec (exists_generalPosition D V))⟩

theorem exists_ne_zero_valuation_eq_budget (D : RationalDivisor K) (V : ValuationSubring K) : ∃ u : K, u ≠ 0 ∧ V.valuation u = divisorValue D V :=
  let ⟨u, h⟩ := exists_generalPosition D V
  ⟨u, ne_zero_of_realizes h, generalPosition_iff_valuation_eq.mp h⟩

theorem budget_ne_zero (D : RationalDivisor K) (V : ValuationSubring K) : divisorValue D V ≠ 0 := by
  obtain ⟨u, h0, h⟩ := exists_ne_zero_valuation_eq_budget D V
  rw [← h]; simpa using h0

theorem pos2 (D : RationalDivisor K) (V : ValuationSubring K) : 0 < divisorValue D V := zero_lt_iff.mpr (budget_ne_zero D V)

theorem divisorValue_add (D D' : RationalDivisor K) (V : ValuationSubring K) : divisorValue (D + D') V = divisorValue D V * divisorValue D' V := by
  obtain ⟨u, h⟩ := exists_generalPosition D V
  obtain ⟨u', h'⟩ := exists_generalPosition D' V
  rw [← generalPosition_iff_valuation_eq.mp (generalPosition_add_mul h h'), map_mul, generalPosition_iff_valuation_eq.mp h, generalPosition_iff_valuation_eq.mp h']

theorem budget_zero (V : ValuationSubring K) : divisorValue (0 : RationalDivisor K) V = 1 := by
  have := divisorValue_add (0 : RationalDivisor K) 0 V
  rw [add_zero] at this
  exact (mul_eq_left₀ (budget_ne_zero _ V)).mp this.symm

theorem budget_neg (D : RationalDivisor K) (V : ValuationSubring K) : divisorValue (-D) V = (divisorValue D V)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← divisorValue_add, neg_add_cancel, budget_zero])

theorem budget_sub (D D' : RationalDivisor K) (V : ValuationSubring K) : divisorValue (D - D') V = divisorValue D V / divisorValue D' V := by
  rw [sub_eq_add_neg, divisorValue_add, budget_neg, div_eq_mul_inv]

theorem budget_nsmul (n : ℕ) (D : RationalDivisor K) (V : ValuationSubring K) : divisorValue ((n : ℚ) • D) V = divisorValue D V ^ n := by
  induction n with
  | zero => simp [budget_zero]
  | succ n ih => rw [Nat.cast_succ, add_smul, one_smul, divisorValue_add, ih, pow_succ]

theorem divisorValue_sum {ι : Type} (s : Finset ι) (D : ι → RationalDivisor K) (V : ValuationSubring K) :
    divisorValue (∑ i ∈ s, D i) V = ∏ i ∈ s, divisorValue (D i) V := by
  induction s using Finset.induction_on with
  | empty => simp [budget_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, divisorValue_add, ih]

theorem divisorValue_mono {σ : Type} [Fintype σ] (M : σ → RationalDivisor K) (α : σ →₀ ℕ) (V : ValuationSubring K) :
    divisorValue (mono M α) V = ∏ i, divisorValue (M i) V ^ α i := by
  simp only [mono, divisorValue_sum, budget_nsmul]

theorem budget_single (S : Scheme2 K) (V : ValuationSubring K) : divisorValue (Finsupp.single S 1) V = S.1.sup V.valuation := by
  obtain ⟨a, ha⟩ := V.valuation_surjective (S.1.sup V.valuation)
  rw [← ha]
  refine (generalPosition_iff_valuation_eq.mp ⟨1, Finsupp.single S 1, one_pos, fun T => ?_, by simp [ha]⟩).symm
  by_cases h : S = T
  · subst h; simp
  · simp [h]

omit [IsAlgClosed K] in
theorem exists_scheme_weightLevelSet_eq_single {ι : Type} [Fintype ι] {s : ι → K} (h : s ≠ 0) :
    ∃ S : Scheme2 K, S.1 = Finset.univ.image s ∧ localSelection s = Finsupp.single S 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have : ∃ a ∈ Finset.univ.image s, a ≠ 0 := ⟨s i, by simp, hi⟩
  exact ⟨⟨_, this⟩, rfl, dif_pos this⟩

theorem budget_closure_eq_sup {ι : Type} [Fintype ι] {s : ι → K} (h : s ≠ 0) (V : ValuationSubring K) :
    divisorValue (localSelection s) V = Finset.univ.sup fun i => V.valuation (s i) := by
  obtain ⟨S, h1, h2⟩ := exists_scheme_weightLevelSet_eq_single h
  rw [h2, budget_single, h1, Finset.sup_image]; rfl

theorem effective_iff_exists_valuation_le {D : RationalDivisor K} : Vojta L Ω D ↔ ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → V.valuation s ≤ divisorValue D V := by
  refine exists_congr fun s => and_congr_right fun _ => forall₂_congr fun V _ => ⟨fun h => ?_, fun h u hu => ?_⟩
  · obtain ⟨u, hu⟩ := exists_generalPosition D V
    have := (V.valuation_le_one_iff _).mpr (h u hu)
    rwa [map_div₀, generalPosition_iff_valuation_eq.mp hu, div_le_one₀ (pos2 D V)] at this
  · rwa [← V.valuation_le_one_iff, map_div₀, generalPosition_iff_valuation_eq.mp hu, div_le_one₀ (pos2 D V)]

theorem effective_zero : Vojta L Ω (0 : RationalDivisor K) := effective_iff_exists_valuation_le.mpr ⟨1, one_ne_zero, fun V _ => by simp [budget_zero]⟩

theorem effective_add {D D' : RationalDivisor K} (h : Vojta L Ω D) (h' : Vojta L Ω D') : Vojta L Ω (D + D') := by
  obtain ⟨s, h0, hs⟩ := effective_iff_exists_valuation_le.mp h
  obtain ⟨s', hsNe7, hs'⟩ := effective_iff_exists_valuation_le.mp h'
  exact effective_iff_exists_valuation_le.mpr ⟨s * s', mul_ne_zero h0 hsNe7, fun V hV => by
    rw [map_mul, divisorValue_add]; exact mul_le_mul' (hs V hV) (hs' V hV)⟩

theorem effective_qsmul_of_nonneg {q : ℚ} (hq : 0 ≤ q) {D : RationalDivisor K} (h : Vojta L Ω D) : Vojta L Ω (q • D) := by
  obtain ⟨s, h0, hs⟩ := effective_iff_exists_valuation_le.mp h
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ q.num.toNat) q.pos
  refine effective_iff_exists_valuation_le.mpr ⟨u, ?_, fun V hV => ?_⟩
  · rintro rfl
    exact pow_ne_zero _ h0 (by rw [← hu]; simp [q.den_nz])
  · have e : (q.den : ℚ) • q • D = (q.num.toNat : ℚ) • D := by
      rw [smul_smul, Rat.den_mul_eq_num]
      congr 1
      exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)).symm
    rw [← pow_le_pow_iff_of_ne_zero q.den_nz, ← map_pow, hu, ← budget_nsmul, e, budget_nsmul, map_pow]
    exact pow_le_pow_left' (hs V hV) _

omit [IsAlgClosed K] in
theorem MutuallyComparable.toMvPolynomial3 {D D' : RationalDivisor K} (h : MutuallyComparable L Ω D D') : LinearlyEquivalent L Ω D D' := ⟨1, one_ne_zero, fun V hV => by simp [h V hV]⟩

omit [IsAlgClosed K] in
theorem LinearlyEquivalent.rfl {D : RationalDivisor K} : LinearlyEquivalent L Ω D D := MutuallyComparable.toMvPolynomial3 fun _ _ => Eq.refl _

omit [IsAlgClosed K] in
theorem LinearlyEquivalent.symm {D D' : RationalDivisor K} (h : LinearlyEquivalent L Ω D D') : LinearlyEquivalent L Ω D' D := by
  obtain ⟨s, h0, hs⟩ := h
  refine ⟨s⁻¹, inv_ne_zero h0, fun V hV => ?_⟩
  rw [hs V hV, map_inv₀, inv_mul_cancel_left₀ (by simpa using h0)]

omit [IsAlgClosed K] in
theorem LinearlyEquivalent.trans {D D' D'' : RationalDivisor K} (h : LinearlyEquivalent L Ω D D') (h' : LinearlyEquivalent L Ω D' D'') : LinearlyEquivalent L Ω D D'' := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', hsNe7, hs'⟩ := h'
  exact ⟨s * s', mul_ne_zero h0 hsNe7, fun V hV => by rw [hs V hV, hs' V hV, map_mul, mul_assoc]⟩

theorem LinearlyEquivalent.add {D D' E E' : RationalDivisor K} (h : LinearlyEquivalent L Ω D D') (h' : LinearlyEquivalent L Ω E E') : LinearlyEquivalent L Ω (D + E) (D' + E') := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', hsNe7, hs'⟩ := h'
  exact ⟨s * s', mul_ne_zero h0 hsNe7, fun V hV => by
    rw [divisorValue_add, divisorValue_add, hs V hV, hs' V hV, map_mul, mul_mul_mul_comm]⟩

theorem LinearlyEquivalent.neg2 {D D' : RationalDivisor K} (h : LinearlyEquivalent L Ω D D') : LinearlyEquivalent L Ω (-D) (-D') := by
  have := h.symm.add (LinearlyEquivalent.rfl (D := -D - D'))
  convert this using 1 <;> abel

theorem LinearlyEquivalent.sub2 {D D' E E' : RationalDivisor K} (h : LinearlyEquivalent L Ω D D') (h' : LinearlyEquivalent L Ω E E') : LinearlyEquivalent L Ω (D - E) (D' - E') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg2

theorem LinearlyEquivalent.sum2 {ι : Type} (s : Finset ι) {D D' : ι → RationalDivisor K} (h : ∀ i ∈ s, LinearlyEquivalent L Ω (D i) (D' i)) :
    LinearlyEquivalent L Ω (∑ i ∈ s, D i) (∑ i ∈ s, D' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using LinearlyEquivalent.rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem LinearlyEquivalent.of_equivalent {D D' : RationalDivisor K} (h : LinearlyEquivalent L Ω D D') (h' : Vojta L Ω D') : Vojta L Ω D := by
  obtain ⟨s, h0, hs⟩ := h
  obtain ⟨s', hsNe7, hs'⟩ := effective_iff_exists_valuation_le.mp h'
  exact effective_iff_exists_valuation_le.mpr ⟨s * s', mul_ne_zero h0 hsNe7, fun V hV => by
    rw [hs V hV, map_mul]; exact mul_le_mul' le_rfl (hs' V hV)⟩

theorem LinearlyEquivalent.effective_form_sub {D D' : RationalDivisor K} (h : LinearlyEquivalent L Ω D D') : Vojta L Ω (D - D') :=
  (h.sub2 LinearlyEquivalent.rfl).of_equivalent (by simpa using effective_zero)

variable {t : Ω} {x : K} {B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ}

theorem LinearlyEquivalent.right (hB : IsIntersectionPairing L t x B) {D D' : RationalDivisor K} (h : LinearlyEquivalent L Ω D D') (E : RationalDivisor K) : B E D = B E D' := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add E E' a b => simp [a, b]
  | single S q =>
    have h1 := hB.hNonneg61 S _ h.effective_form_sub
    have h2 := hB.hNonneg61 S _ h.symm.effective_form_sub
    rw [map_sub] at h1 h2
    rw [← Finsupp.smul_single_one, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
    congr 1; linarith

theorem LinearlyEquivalent.both (hB : IsIntersectionPairing L t x B) {D D' E E' : RationalDivisor K} (h : LinearlyEquivalent L Ω D D') (h' : LinearlyEquivalent L Ω E E') :
    B D E = B D' E' := by
  rw [h'.right hB, hB.symm, h.right hB, hB.symm]

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
