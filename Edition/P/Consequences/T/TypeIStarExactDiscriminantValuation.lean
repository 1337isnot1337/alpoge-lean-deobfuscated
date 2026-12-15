/- Reading edition
For p ≥ 5 and positive type I* index n, uses exact divisibility to show that p divides c4
and the discriminant valuation equals n + 6.
-/

module
public import P.Consequences.T.TateReductionAndConductorSpecifications

@[expose] public section

namespace ArithmeticResults.ConductorCount2

open WeierstrassCurve

section Aux8

variable {R : Type*} [CommRing R] {q x y c : R} {k l m : ℕ}

private lemma pow_add_dvd_mul (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) : q ^ (m + l) ∣ x * y :=
  pow_add q m l ▸ mul_dvd_mul hx hy

private lemma pow_dvd_mul_of_le_add (h : k ≤ m + l) (hx : q ^ m ∣ x) (hy : q ^ l ∣ y) :
    q ^ k ∣ x * y :=
  (pow_dvd_pow q h).trans (pow_add_dvd_mul hx hy)

private lemma exact_pow_dvd_add_of_pow_succ_dvd (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) (hy : q ^ (m + 1) ∣ y) :
    q ^ m ∣ x + y ∧ ¬ q ^ (m + 1) ∣ x + y :=
  ⟨dvd_add hx.1 ((pow_dvd_pow q m.le_succ).trans hy),
    fun h ↦ hx.2 (by simpa using dvd_sub h hy)⟩

private lemma exact_pow_dvd_unit_mul_iff (hc : IsUnit c) :
    (q ^ m ∣ c * x ∧ ¬ q ^ (m + 1) ∣ c * x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [hc.dvd_mul_left, hc.dvd_mul_left]

private lemma exact_pow_dvd_neg_iff :
    (q ^ m ∣ -x ∧ ¬ q ^ (m + 1) ∣ -x) ↔ (q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x) := by
  rw [dvd_neg, dvd_neg]

variable [IsDomain R]

private lemma pow_succ_dvd_pow_mul_iff (hq : Prime q) : q ^ (m + 1) ∣ q ^ m * x ↔ q ∣ x := by
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero m hq.ne_zero)]

private lemma exact_pow_dvd_mul (hq : Prime q) (hx : q ^ m ∣ x ∧ ¬ q ^ (m + 1) ∣ x)
    (hy : q ^ k ∣ y ∧ ¬ q ^ (k + 1) ∣ y) :
    q ^ (m + k) ∣ x * y ∧ ¬ q ^ (m + k + 1) ∣ x * y := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  obtain ⟨⟨v, rfl⟩, hWitness⟩ := hy
  rw [pow_succ_dvd_pow_mul_iff hq] at hu hWitness
  rw [show q ^ m * u * (q ^ k * v) = q ^ (m + k) * (u * v) by ring,
    pow_succ_dvd_pow_mul_iff hq]
  exact ⟨dvd_mul_right _ _, fun h ↦ (hq.dvd_or_dvd h).elim hu hWitness⟩

end Aux8

variable {p : ℕ} [Fact p.Prime]

private lemma is_unit_int_cast_of_not_dvd {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) : IsUnit (a : ℤ_[p]) :=
  PadicInt.isUnit_iff.2 <| le_antisymm (PadicInt.norm_le_one _)
    (not_lt.1 fun h ↦ ha ((PadicInt.norm_int_lt_one_iff_dvd a).1 h))

private lemma valuation_eq_of_exact_pow_dvd3 {x : ℤ_[p]} {m : ℕ}
    (hx : (p : ℤ_[p]) ^ m ∣ x ∧ ¬ (p : ℤ_[p]) ^ (m + 1) ∣ x) : x.valuation = m := by
  obtain ⟨⟨u, rfl⟩, hu⟩ := hx
  rw [pow_succ_dvd_pow_mul_iff PadicInt.prime_p] at hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact hu (dvd_zero _)
  suffices u.valuation = 0 by rw [PadicInt.valuation_p_pow_mul _ _ hu0, this, add_zero]
  by_contra h
  have hmem := (PadicInt.mem_span_pow_iff_le_valuation u hu0 1).2 (by omega)
  exact hu (by simpa using Ideal.mem_span_singleton.1 hmem)

theorem type_i_star_c4_and_discriminant : PositiveStarExactInvariants := by
  intro p _ hp W n hn _ ⟨⟨h1, h2, h3, h4, h6⟩, h2'⟩ hActionAux
  have hq : Prime (p : ℤ_[p]) := PadicInt.prime_p
  have hFourU : IsUnit (4 : ℤ_[p]) := by
    simpa using is_unit_int_cast_of_not_dvd (p := p) (a := 4) fun h ↦ by
      have := Int.le_of_dvd (by norm_num) h
      omega
  have hb2 : (p : ℤ_[p]) ^ 1 ∣ W.b₂ ∧ ¬ (p : ℤ_[p]) ^ (1 + 1) ∣ W.b₂ := by
    rw [b₂, add_comm]
    exact exact_pow_dvd_add_of_pow_succ_dvd ((exact_pow_dvd_unit_mul_iff hFourU).2 ⟨h2, h2'⟩)
      (by simpa using pow_dvd_pow_of_dvd h1 2)
  have hProductEstimate : (p : ℤ_[p]) ^ ((n + 5) / 2) ∣ W.b₄ :=
    dvd_add (dvd_mul_of_dvd_right h4 2) (pow_dvd_mul_of_le_add (by omega) h1 h3)
  have hLeMul : (p : ℤ_[p]) ^ (n + 3) ∣ W.b₆ := by
    rw [b₆, sq]
    exact dvd_add (pow_dvd_mul_of_le_add (by omega) h3 h3) (dvd_mul_of_dvd_right h6 4)
  have hbEightVal : (p : ℤ_[p]) ^ (n + 4) ∣ W.b₈ ∧ ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.b₈ := by
    rcases Nat.even_or_odd n with he | ho
    · have ht : ¬ (p : ℤ_[p]) ^ (n + 4 + 1) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ := by
        simpa [SatisfiesStarCondition2, Nat.not_odd_iff_even.2 he] using hActionAux
      obtain ⟨k, rfl⟩ := he
      have hd : (p : ℤ_[p]) ^ (k + k + 4) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ :=
        dvd_sub (sq W.a₄ ▸ pow_dvd_mul_of_le_add (by omega) h4 h4)
          (pow_dvd_mul_of_le_add (by omega) (dvd_mul_of_dvd_right h2 4) h6)
      rw [show W.b₈ = -(W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) +
          (W.a₁ * W.a₁ * W.a₆ - W.a₁ * W.a₃ * W.a₄ + W.a₂ * (W.a₃ * W.a₃)) by rw [b₈]; ring]
      refine exact_pow_dvd_add_of_pow_succ_dvd (exact_pow_dvd_neg_iff.2 ⟨hd, ht⟩) (dvd_add (dvd_sub ?_ ?_) ?_)
      · exact pow_dvd_mul_of_le_add (by omega) (pow_add_dvd_mul h1 h1) h6
      · exact pow_dvd_mul_of_le_add (by omega) (pow_add_dvd_mul h1 h3) h4
      · exact pow_dvd_mul_of_le_add (by omega) h2 (pow_add_dvd_mul h3 h3)
    · have ht : ¬ (p : ℤ_[p]) ^ (n + 3 + 1) ∣ W.b₆ := by
        simpa [SatisfiesStarCondition2, ho] using hActionAux
      have hsq : (p : ℤ_[p]) ^ (1 + (n + 3) + 1) ∣ W.b₄ ^ 2 := by
        rw [sq]
        exact pow_dvd_mul_of_le_add (by obtain ⟨k, rfl⟩ := ho; omega) hProductEstimate hProductEstimate
      have h := exact_pow_dvd_add_of_pow_succ_dvd (exact_pow_dvd_mul hq hb2 ⟨hLeMul, ht⟩) (dvd_neg.2 hsq)
      rw [← sub_eq_add_neg, ← b_relation, exact_pow_dvd_unit_mul_iff hFourU] at h
      rwa [show 1 + (n + 3) = n + 4 by omega] at h
  refine ⟨?_, valuation_eq_of_exact_pow_dvd3 (m := n + 6) ?_⟩
  · rw [c₄, sq]
    exact dvd_sub (dvd_mul_of_dvd_left (by simpa using hb2.1) _)
      (dvd_mul_of_dvd_right ((dvd_pow_self _ (by omega)).trans hProductEstimate) 24)
  have hMainBound := exact_pow_dvd_mul hq (exact_pow_dvd_mul hq hb2 hb2) hbEightVal
  rw [show 1 + 1 + (n + 4) = n + 6 by omega] at hMainBound
  rw [show W.Δ = -(W.b₂ * W.b₂ * W.b₈) +
      (9 * (W.b₂ * W.b₄ * W.b₆) - 8 * (W.b₄ * (W.b₄ * W.b₄)) - 27 * (W.b₆ * W.b₆)) by
    rw [Δ]; ring]
  refine exact_pow_dvd_add_of_pow_succ_dvd (exact_pow_dvd_neg_iff.2 hMainBound) (dvd_sub (dvd_sub ?_ ?_) ?_)
  · exact dvd_mul_of_dvd_right (pow_dvd_mul_of_le_add (by omega) (pow_add_dvd_mul hb2.1 hProductEstimate) hLeMul) 9
  · exact dvd_mul_of_dvd_right (pow_dvd_mul_of_le_add (by omega) hProductEstimate (pow_add_dvd_mul hProductEstimate hProductEstimate)) 8
  · exact dvd_mul_of_dvd_right (pow_dvd_mul_of_le_add (by omega) hLeMul hLeMul) 27

end ArithmeticResults.ConductorCount2
