import RationalAbc.UniformTransfer.Descent

/-!
# Vanishing of the substituted element gives vanishing of P

`substitution_descent` proves `SubstitutionDescent`. Its hypotheses are
0 < n, p prime with p ∤ q, the substitution of P of weight at most E for
the coordinate weights, and a compatible representative z' of the
extended point at which the homogenization to E vanishes.

The homogenizing coordinate c of z' satisfies q^I c ≡ 1 modulo p^n with
n ≥ 1, where I = exponentScale n k q J is the exponent of the homogenizing
coordinate, so c is nonzero modulo p. Multiply coordinate v of the Witt point
of z' by the Teichmüller representative of c^(-d_v), where d_v is its
coordinate degree. The homogenizing coordinate then has head one. For a
polynomial of weighted degree at most N, the value of its homogenization
to degree N at the rescaled point is c^(-N) times the value of that
homogenization at the Witt point of z' (`evalWitt_scale_homogenized`).
Apply this to the substitution of P. By the weight hypothesis it has
weighted degree at most p^(n-1) E, and by hypothesis its homogenization
vanishes at z'. So the homogenization also vanishes at the rescaled
point. Since the head is one, the homogenization can be dropped there
(`evalWitt_homogenized`).

At the rescaled point x', the truncation to length n of each substituted
variable is that of x'_l times an inverse of the truncation of
(x'_h)^(w_l), with w_l the rounded weight (`substituted_variable_truncate`).
Since z'_l ≡ z_l (z'_h)^(w_l) modulo p^n, it equals the truncation of the
Witt vector of z_l (`substitution_descent`). The truncated series inverts
(1 + tail)^m after truncation, because the tail is a Verschiebung and its
n-th power truncates to zero (`homogenizingTail_truncate`,
`one_add_pow_mul_inverse_sum`). Thus P vanishes at the integer Witt point of z.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.UniformTransfer

-- Project 11 · P.M51259 · lines 7–80
-- In characteristic p, the n-th power of a Verschiebung truncates to zero at
-- length n, and integers congruent modulo p^n have equal truncations at length n.
-- The truncated binomial series inverts (1 + m)^k when m^n = 0.
section CharacteristicP
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

theorem iterate_verschiebung_coeff_lt (x : WittVector p R) {i j : ℕ} (h : j < i) :
    ((⇑(WittVector.verschiebung (p := p) (R := R)))^[i] x).coeff j = 0 := by
  induction i generalizing j with
  | zero => exact absurd h j.not_lt_zero
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    cases j with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ j => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem verschiebung_pow_eq_iterate [CharP R p] (x : WittVector p R) (m : ℕ) :
    ∃ y : WittVector p R,
      WittVector.verschiebung x ^ m = (⇑(WittVector.verschiebung (p := p) (R := R)))^[m] y := by
  induction m with
  | zero => exact ⟨1, by simp⟩
  | succ m ih =>
    obtain ⟨y, hy⟩ := ih
    refine ⟨WittVector.frobenius y * (⇑(WittVector.frobenius (p := p) (R := R)))^[m] x, ?_⟩
    rw [pow_succ, hy]
    simpa using WittVector.iterate_verschiebung_mul y x m 1

theorem truncate_verschiebung_pow [CharP R p] (n : ℕ) (x : WittVector p R) :
    WittVector.truncate n (WittVector.verschiebung x ^ n) = 0 := by
  obtain ⟨y, hy⟩ := verschiebung_pow_eq_iterate x n
  refine TruncatedWittVector.ext fun i => ?_
  rw [hy, WittVector.coeff_truncate, iterate_verschiebung_coeff_lt y i.2]
  simp

theorem truncate_intCast_of_modEq [CharP R p] (n : ℕ) {a b : ℤ}
    (h : a ≡ b [ZMOD (p : ℤ) ^ n]) :
    WittVector.truncate n (a : WittVector p R) = WittVector.truncate n (b : WittVector p R) := by
  obtain ⟨d, hd⟩ := h.dvd
  have hp : WittVector.truncate n ((p : WittVector p R) ^ n) = 0 :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_p_pow_eq_zero p R i.2.ne]
      simp
  rw [← sub_add_cancel b a, hd]
  push_cast
  rw [map_add, map_mul, hp, zero_mul, zero_add]

end CharacteristicP

theorem one_add_pow_mul_inverse_sum {A : Type*} [CommRing A] {m : A} {n : ℕ} (hm : m ^ n = 0)
    (k : ℕ) :
    (1 + m) ^ k *
      ∑ i ∈ Finset.range n, (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A) * m ^ i = 1 := by
  obtain _ | n := n
  · have : Subsingleton A := subsingleton_of_zero_eq_one (by simpa using hm.symm)
    exact Subsingleton.elim _ _
  set a : ℕ → ℕ → A := fun k i => (((-1 : ℤ) ^ i * ((k + i - 1).choose i : ℤ) : ℤ) : A)
  have hsplit (k : ℕ) : ∑ i ∈ Finset.range (n + 1), a k i * m ^ i =
      ∑ i ∈ Finset.range n, a k (i + 1) * m ^ (i + 1) + 1 := by
    simp [Finset.sum_range_succ', a]
  have hChoose (k i : ℕ) : a k (i + 1) = a (k + 1) (i + 1) + a (k + 1) i := by
    simp only [a]
    rw [show k + 1 + (i + 1) - 1 = k + i + 1 by omega, show k + 1 + i - 1 = k + i by omega,
      show k + (i + 1) - 1 = k + i by omega, Nat.choose_succ_succ]
    push_cast
    ring
  have hShift (k : ℕ) : (1 + m) * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
      ∑ i ∈ Finset.range (n + 1), a k i * m ^ i := by
    have hshift : m * ∑ i ∈ Finset.range (n + 1), a (k + 1) i * m ^ i =
        ∑ i ∈ Finset.range n, a (k + 1) i * m ^ (i + 1) := by
      rw [Finset.mul_sum, Finset.sum_range_succ, mul_left_comm, ← pow_succ', hm, mul_zero,
        add_zero]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [add_mul, one_mul, hshift, hsplit, hsplit, add_right_comm, ← Finset.sum_add_distrib]
    exact congrArg (· + 1) (Finset.sum_congr rfl fun i _ => by rw [hChoose k i, add_mul])
  induction k with
  | zero => rw [pow_zero, one_mul, hsplit]; simp [a]
  | succ k ih => rw [pow_succ, mul_assoc, hShift, ih]

-- Project 11 · P.M69435 · lines 9–156
variable {ι φ : Type} {s : ℕ}

section Evaluation

variable {p : ℕ} [Fact p.Prime]

private theorem evalWitt_congr_truncate {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    {n : ℕ} {z w : WittFamily p ι S} (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (w l))
    (P : WittCoordinatePolynomial K (fun _ : ι => n)) : evalWitt K (fun _ : ι => n) z P = evalWitt K (fun _ : ι => n) w P := by
  unfold evalWitt
  congr 2
  funext v
  simpa [WittVector.coeff_truncate] using
    congrArg (TruncatedWittVector.coeff ⟨v.1.2, v.2⟩) (h v.1.1)

private theorem evalWitt_evalWitt {ι ι' K : Type} [CommRing K] {dep : ι → ℕ} {dep' : ι' → ℕ}
    (z : WittFamily p ι' K) (R : WittFamily p ι (WittCoordinatePolynomial K dep')) (P : WittCoordinatePolynomial K dep) :
    evalWitt K dep' z (evalWitt K dep R P) = evalWitt K dep (mapFamily (evalWitt K dep' z).toRingHom R) P := by
  change (evalWitt K dep' z).comp (aeval fun v : WittCoordIdx dep => (R v.1.1).coeff v.1.2) P = _
  rw [MvPolynomial.comp_aeval]
  simp only [evalWitt, mapFamily, WittVector.map_coeff]
  rfl

end Evaluation

section scale

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def scaleByHomogenizer (n k : ℕ) (τ : ι → ℝ) (c : K) (x : WittFamily p (ExtendedVariables ι φ s) K) :
    WittFamily p (ExtendedVariables ι φ s) K :=
  fun v => WittVector.teichmuller p (c⁻¹ ^ coordinateDegrees n k τ v) * x v

private theorem scaleByHomogenizer_coeff (n k : ℕ) (τ : ι → ℝ) (c : K) (x : WittFamily p (ExtendedVariables ι φ s) K)
    (v : ExtendedVariables ι φ s) (j : ℕ) :
    (scaleByHomogenizer n k τ c x v).coeff j = c⁻¹ ^ (coordinateDegrees n k τ v * p ^ j) * (x v).coeff j := by
  rw [scaleByHomogenizer, teichmuller_mul_coeff, ← pow_mul]

private theorem evalWitt_scale_monomial {n : ℕ} (k : ℕ) (τ : ι → ℝ) (c : K)
    (x : WittFamily p (ExtendedVariables ι φ s) K) (b : WittMultiIndex (fun _ : ExtendedVariables ι φ s => n)) (r : K) :
    evalWitt K _ (scaleByHomogenizer n k τ c x) (monomial b r) =
      c⁻¹ ^ weightedDegree p n k τ b * evalWitt K _ x (monomial b r) := by
  simp only [evalWitt, aeval_monomial, scaleByHomogenizer_coeff, mul_pow, Finsupp.prod_mul]
  have hw : (b.prod fun v e => (c⁻¹ ^ (coordinateDegrees n k τ v.1.1 * p ^ v.1.2)) ^ e) =
      c⁻¹ ^ weightedDegree p n k τ b := by
    simp only [weightedDegree, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, smul_eq_mul,
      ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hw]
  ring

private theorem evalWitt_scale_homogenized {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (c : K) (x : WittFamily p (ExtendedVariables ι φ s) K) (F : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n))
    (hF : ∀ a ∈ F.support, weightedDegree p n k τ a ≤ N) :
    evalWitt K _ (scaleByHomogenizer n k τ c x) (homogenizeToDegree p K n k hn τ N F) =
      c⁻¹ ^ N * evalWitt K _ x (homogenizeToDegree p K n k hn τ N F) := by
  rw [homogenizeToDegree, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hw : weightedDegree p n k τ (a + Finsupp.single (homogenizingCoordinate n hn) (N -
      weightedDegree p n k τ a)) = N := by
    rw [weightedDegree, map_add, ← weightedDegree, Finsupp.weight_single, smul_eq_mul]
    change _ + _ * (1 * p ^ 0) = N
    rw [pow_zero, mul_one, mul_one, Nat.add_sub_cancel' (hF a ha)]
  rw [evalWitt_scale_monomial, hw]

omit [Fact p.Prime] in
private theorem evalWitt_homogenized {n : ℕ} (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) (N : ℕ)
    (x : WittFamily p (ExtendedVariables ι φ s) K) (hx : (x homogenizingVariable).coeff 0 = 1)
    (F : WittCoordinatePolynomial K (fun _ : ExtendedVariables ι φ s => n)) :
    evalWitt K _ x (homogenizeToDegree p K n k hn τ N F) = evalWitt K _ x F := by
  conv_rhs => rw [F.as_sum]
  rw [homogenizeToDegree, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_one (F.coeff a), ← monomial_mul_monomial, map_mul, mul_one]
  simp only [evalWitt, aeval_monomial, map_one, one_mul, Finsupp.prod_single_index, pow_zero]
  change _ * (x homogenizingVariable).coeff 0 ^ _ = _
  rw [hx, one_pow, mul_one]

end scale

section CharacteristicP

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

private theorem homogenizingTail_truncate {n : ℕ} (x : WittFamily p (ExtendedVariables ι φ s) K)
    (hx : (x homogenizingVariable).coeff 0 = 1) :
    1 + WittVector.truncate n (WittVector.map (evalWitt K _ x).toRingHom
        (homogenizingTail (ι := ι) (φ := φ) (s := s) p K n)) = WittVector.truncate n (x homogenizingVariable) ∧
      WittVector.truncate n (WittVector.map (evalWitt K _ x).toRingHom
        (homogenizingTail (ι := ι) (φ := φ) (s := s) p K n)) ^ n = 0 := by
  set y : WittVector p K :=
    WittVector.mk p fun j => if j + 1 < n then (x homogenizingVariable).coeff (j + 1) else 0 with hy
  have hV : WittVector.map (evalWitt K _ x).toRingHom (homogenizingTail (ι := ι) (φ := φ) (s := s) p K n) =
      WittVector.verschiebung y := by
    ext (_ | j)
    · simp [homogenizingTail, WittVector.verschiebung_coeff_zero]
    · rw [WittVector.map_coeff, WittVector.verschiebung_coeff_succ]
      by_cases h : j + 1 < n
      · simp only [homogenizingTail, hy, WittVector.coeff_mk, Nat.succ_pos, h, and_self, ↓reduceDIte,
          ↓reduceIte]
        exact aeval_X _ _
      · simp [homogenizingTail, hy, h]
  refine ⟨?_, by rw [hV, ← map_pow, truncate_verschiebung_pow]⟩
  rw [hV, ← map_one (WittVector.truncate n), ← map_add]
  refine TruncatedWittVector.ext fun i => ?_
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_add_of_disjoint]
  · rcases i with ⟨_ | i, hi⟩
    · simp [WittVector.verschiebung_coeff_zero, hx]
    · simp [WittVector.verschiebung_coeff_succ, hy, hi, WittVector.one_coeff_eq_of_pos]
  · rintro (_ | j)
    · exact Or.inr (WittVector.verschiebung_coeff_zero _)
    · exact Or.inl (WittVector.one_coeff_eq_of_pos p K _ (Nat.succ_pos _))

private theorem substituted_variable_truncate {n : ℕ} (k : ℕ) (τ : ι → ℝ)
    (x : WittFamily p (ExtendedVariables ι φ s) K) (hx : (x homogenizingVariable).coeff 0 = 1) (l : ι) :
    ∃ b, WittVector.truncate n (WittVector.map (evalWitt K _ x).toRingHom
        (wittVariables p (fun _ : ExtendedVariables ι φ s => n) K (Sum.inl l) *
          truncatedInversePower (ι := ι) (φ := φ) (s := s) p K n (roundedWeight n k τ l))) =
      WittVector.truncate n (x (Sum.inl l)) * b ∧
      WittVector.truncate n (x homogenizingVariable) ^ roundedWeight n k τ l * b = 1 := by
  obtain ⟨h1, hmn⟩ := homogenizingTail_truncate (n := n) x hx
  refine ⟨_, ?_, h1 ▸ one_add_pow_mul_inverse_sum hmn _⟩
  rw [map_mul, map_mul]
  congr 1
  · refine TruncatedWittVector.ext fun i => ?_
    simp only [WittVector.coeff_truncate, WittVector.map_coeff, wittVariables, WittVector.coeff_mk,
      i.2, ↓reduceDIte]
    exact aeval_X _ _
  · simp only [truncatedInversePower, map_sum, map_mul, map_intCast, map_pow]

end CharacteristicP

private theorem weightedDegree_le_of_indexWeight {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 0 < n) (k : ℕ)
    (τ : ι → ℝ) (E : ℕ) (a : WittMultiIndex (fun _ : ExtendedVariables ι φ s => n))
    (h : indexWeight p (coordinateWeights n k τ) a ≤ E) : weightedDegree p n k τ a ≤ p ^ (n - 1) * E := by
  have hp : (p : ℝ) ≠ 0 := mod_cast (Fact.out : p.Prime).ne_zero
  have key : (weightedDegree p n k τ a : ℝ) = (p : ℝ) ^ (n - 1) * indexWeight p (coordinateWeights n k τ) a := by
    simp only [weightedDegree, indexWeight, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    obtain ⟨⟨l | _ | _, j⟩, hj⟩ := v <;>
    · simp only [coordinateWeights, coordinateDegrees, coordWeight]
      rw [show (p : ℝ) ^ n = p ^ (n - 1) * p by rw [← pow_succ, Nat.sub_add_cancel hn]]
      field_simp
      push_cast
      ring
  exact_mod_cast key ▸ mul_le_mul_of_nonneg_left h (by positivity)

-- Project 11 · P.M69435 · lines 158–218
theorem substitution_descent : SubstitutionDescent := by
  intro ι φ s n k hn J z u τ q p _ hpq E P hP z' hz' h0
  set K := PrimeFieldClosure p
  set I := exponentScale n k q J
  have ht : (q : ℤ) ^ I * z' homogenizingVariable ≡ 1 [ZMOD (p : ℤ) ^ n] := hz' homogenizingVariable
  set c : K := (z' homogenizingVariable : K)
  have hc : c ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff K p]
    intro hpz
    have h1 : (p : ℤ) ∣ 1 := by
      simpa using dvd_add ((dvd_pow_self (p : ℤ) hn.ne').trans ht.dvd)
        (dvd_mul_of_dvd_right hpz ((q : ℤ) ^ I))
    exact (Fact.out : p.Prime).not_dvd_one (mod_cast h1)
  set x := integerWittPoint p K z'
  set x' := scaleByHomogenizer n k τ c x
  have hx' : (x' homogenizingVariable).coeff 0 = 1 := by
    have hx0 : (x homogenizingVariable).coeff 0 = c :=
      map_intCast (WittVector.constantCoeff (p := p) (R := K)) (z' homogenizingVariable)
    rw [scaleByHomogenizer_coeff, hx0]
    simp [coordinateDegrees, homogenizingVariable, hc]
  have hF0 : evalWitt K _ x' (extendedSubstitution (s := s) (φ := φ) p K n k τ P) = 0 := by
    rw [← evalWitt_homogenized hn k τ (p ^ (n - 1) * E) x' hx',
      evalWitt_scale_homogenized hn k τ _ c x (extendedSubstitution p K n k τ P) fun a ha =>
        weightedDegree_le_of_indexWeight hn k τ E a ((Finsupp.mem_supported K _).mp hP ha)]
    exact mul_eq_zero_of_right _ h0
  rw [extendedSubstitution, evalWitt_evalWitt, evalWitt_congr_truncate (w := integerWittPoint p K z) ?_ P] at hF0
  · exact hF0
  intro l
  obtain ⟨b, hb1, hb2⟩ := substituted_variable_truncate k τ x' hx' l
  have hCongr : z' (Sum.inl l) ≡ z l * z' homogenizingVariable ^ roundedWeight n k τ l [ZMOD (p : ℤ) ^ n] := by
    have h1 : (q : ℤ) ^ (I * roundedWeight n k τ l) * z' (Sum.inl l) ≡ z l [ZMOD (p : ℤ) ^ n] :=
      hz' (Sum.inl l)
    calc z' (Sum.inl l) = z' (Sum.inl l) * 1 ^ roundedWeight n k τ l := by ring
      _ ≡ z' (Sum.inl l) * ((q : ℤ) ^ I * z' homogenizingVariable) ^ roundedWeight n k   τ l [ZMOD _] :=
        ((ht.pow _).mul_left _).symm
      _ = (q : ℤ) ^ (I * roundedWeight n k τ l) * z' (Sum.inl l) *
          z' homogenizingVariable ^ roundedWeight n k τ l := by ring
      _ ≡ z l * z' homogenizingVariable ^ roundedWeight n k τ l [ZMOD _] := h1.mul_right _
  have hxl : WittVector.truncate n (x' (Sum.inl l)) =
      WittVector.truncate n (z l : WittVector p K) *
        WittVector.truncate n (x' homogenizingVariable) ^ roundedWeight n k τ l := by
    change WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ roundedWeight n k τ l) *
        (z' (Sum.inl l) : WittVector p K)) = WittVector.truncate n (z l : WittVector p K) *
      WittVector.truncate n (WittVector.teichmuller p (c⁻¹ ^ 1) *
        (z' homogenizingVariable : WittVector p K)) ^ roundedWeight n k τ l
    rw [map_mul, map_mul, truncate_intCast_of_modEq n hCongr, Int.cast_mul, Int.cast_pow, map_mul,
      pow_one]
    simp only [map_pow]
    ring
  change WittVector.truncate n (WittVector.map _ (_ * _)) = _
  rw [hb1, hxl, mul_assoc, hb2, mul_one]
  rfl

end RationalAbcReading.UniformTransfer
