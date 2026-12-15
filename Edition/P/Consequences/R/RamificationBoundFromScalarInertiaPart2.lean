/- Reading edition
Derives p + 1 ≤ 12 times the vanishing order of p when an inertia element fixing the
parameter acts on point coordinates by a scalar distinct from ±1.
-/

module
public import P.Consequences.I.InertiaScalarActionHypothesesPart2
public import P.Consequences.T.TorsionReductionFromScalarXCongruencePart2
public import P.Consequences.N.NormalizedTorsionProductValuationsPart2

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

private lemma projective_line_rep_ne_zero (c : Option (ZMod p)) : projectiveLineRep p c ≠ 0 := by
  intro h
  cases c with
  | none =>
    have h1 := congrFun h 1
    simp [projectiveLineRep] at h1
  | some t =>
    have h0 := congrFun h 0
    simp [projectiveLineRep] at h0

private lemma nsmul_ne_zero_of_lt_prime {a : Fin 2 → ZMod p} (ha : a ≠ 0) {k : ℕ}
    (hk : k ∈ Finset.Ico 1 p) : k • a ≠ 0 := by
  rw [Finset.mem_Ico] at hk
  have hkp : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => (Nat.le_of_dvd (by omega) hd).not_gt hk.2
  rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
  exact smul_ne_zero hkp ha

theorem ramification_bound_of_scalar_inertia (hD : InertiaScalarActionData p v P u W e ρ)
    (h : ∃ σ ∈ inertiaSubgroup2 F P, σ u = u ∧ ∃ c : ZMod p, c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
      ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0) :
    (p : ℤ) + 1 ≤ 12 * projectiveVanishingOrder v (p : F) := by
  classical
  obtain ⟨σ, hσ, -, c, hc0, hc1, hcBound3, hSigma4⟩ := h
  have hKer := reduces_to_infinity_of_x_congruence hD.good e hD.injective c hc0 hc1 hcBound3
    (fun a ha => by rw [← hSigma4 a]; exact (hσ _ ha).1)
  have hneg : ∀ c' : Option (ZMod p), projectiveVanishingOrder v (ρ c') ≤ -1 := by
    intro c'
    have hx : ∀ k ∈ Finset.Ico 1 p,
        1 < P.valuation L ((k • e (projectiveLineRep p c')).xRep 0) := by
      intro k hk
      have hNonzero : e (k • projectiveLineRep p c') ≠ 0 := by
        rw [← map_zero e]
        exact hD.injective.ne (nsmul_ne_zero_of_lt_prime (projective_line_rep_ne_zero c') hk)
      rw [← map_nsmul]
      rcases hKer _ (nsmul_ne_zero_of_lt_prime (projective_line_rep_ne_zero c') hk) with h0 | h1
      · exact absurd h0 hNonzero
      · exact h1
    have hp1 : 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.2 ⟨le_rfl, (Fact.out : p.Prime).one_lt⟩
    have hVal2 : 1 < P.valuation L (algebraMap F L (ρ c')) := by
      rw [hD.ratio, valuation_torsion_product_eq_prod_pow hD.good hx,
        Finset.one_lt_prod_iff_of_one_le (fun k hk => one_le_pow_of_one_le' (hx k hk).le 6)]
      exact ⟨1, hp1, one_lt_pow' (hx 1 hp1) (by norm_num)⟩
    have hP : projectiveVanishingOrder P (algebraMap F L (ρ c')) < 0 := by
      have h0 : (0 : ℤ) < WithZero.log (P.valuation L (algebraMap F L (ρ c'))) :=
        WithZero.lt_log_of_exp_lt (by simpa using hVal2)
      simp only [projectiveVanishingOrder]
      omega
    rw [hD.order_algebraMap_eq_ramification_mul] at hP
    have := neg_of_mul_neg_right hP (Int.natCast_nonneg _)
    omega
  have hsum : ∑ c' : Option (ZMod p), projectiveVanishingOrder v (ρ c') ≤ ∑ _c' : Option (ZMod p), (-1 : ℤ) :=
    Finset.sum_le_sum fun c' _ => hneg c'
  rw [hD.hOrderSum2, Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card] at hsum
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_neg, mul_one] at hsum
  omega

end ArithmeticResults
