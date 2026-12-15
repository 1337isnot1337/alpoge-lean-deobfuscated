/- Reading edition
Defines recursive precision and error bounds and derives a polynomial gap principle from
an abc height estimate by induction on the number of nonrational roots.
-/

module
public import P.Consequences.E.EffectiveSplitPolynomialGapPrinciple
public import P.Consequences.E.EffectiveGapPrincipleForDivisors
public import P.Consequences.E.EffectiveGapTransferByComposition
public import P.Consequences.E.EffectiveNonrationalRootDescent
public import P.Consequences.R.RationalSplittingWithHeightBounds
public import P.Consequences.N.NumberFieldAbcConstantLowerBound

@[expose] public section

noncomputable section

namespace ArithmeticResults

open NumberField IsDedekindDomain Real Module Polynomial StatementData

def stepTriple (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (descentDegreeBound s.1, descentHeightBound s.1 s.2.1, s.1 * (s.2.2 + 1))

def descentAbcPrecisionIndex : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => splitAbcPrecisionIndex s.1 s.2.1 s.2.2
  | k + 1, s => max (splitAbcPrecisionIndex s.1 s.2.1 s.2.2) (descentAbcPrecisionIndex k (stepTriple s))

def descentGapErrorBound : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => splitGapErrorBound s.1 s.2.1 s.2.2
  | k + 1, s => max (splitGapErrorBound s.1 s.2.1 s.2.2)
      (descentGapErrorBound k (stepTriple s) + gapTransferErrorBound (descentDegreeBound s.1) (descentHeightBound s.1 s.2.1) +
        degreeHeightBound (descentDegreeBound s.1) (descentHeightBound s.1 s.2.1 + s.2.1))

private theorem split_gap_of_abc_precision_le {f : ℚ[X]} (hf : f.Separable) (h0 : nonrationalRootCount f = 0)
    {s : ℕ × ℕ × ℕ} (hs : RationalPolynomialSize f s.1 s.2.1) (D : ℕ) (hD : splitAbcPrecisionIndex s.1 s.2.1 s.2.2 ≤ D)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : AbcHeightAt F (1 / ((D : ℝ) + 1)) B) :
    PolynomialHeightBound2 F f (1 / ((s.2.2 : ℝ) + 1)) (B + splitGapErrorBound s.1 s.2.1 s.2.2) := by
  obtain ⟨c, l, hc, rfl, hle, hl⟩ := split_of_no_nonrational_roots_height hf h0 hs
  refine split_gap_principle_of_abc_height hc hle hl hs s.2.2 F B (abc_height_at_mono_delta (by positivity) ?_ hB)
  have : (splitAbcPrecisionIndex s.1 s.2.1 s.2.2 : ℝ) ≤ D := by exact_mod_cast hD
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem gap_principle_of_abc_by_descent (k : ℕ) (s : ℕ × ℕ × ℕ) (f : ℚ[X]) (hf : f.Separable)
    (hk : nonrationalRootCount f ≤ k) (hs : RationalPolynomialSize f s.1 s.2.1) (F : Type) [Field F] [NumberField F] (B : ℝ)
    (hB : AbcHeightAt F (1 / ((descentAbcPrecisionIndex k s : ℝ) + 1)) B) :
    PolynomialHeightBound2 F f (1 / ((s.2.2 : ℝ) + 1)) (B + descentGapErrorBound k s) := by
  induction k generalizing s f with
  | zero => exact split_gap_of_abc_precision_le hf (Nat.le_zero.mp hk) hs _ le_rfl F B hB
  | succ k ih =>
    obtain ⟨e, H, n⟩ := s
    simp only at hs hB ⊢
    have hMaxAux2 : splitGapErrorBound e H n ≤ descentGapErrorBound (k + 1) (e, H, n) := le_max_left _ _
    have hSumBound35 : descentGapErrorBound k (stepTriple (e, H, n)) + gapTransferErrorBound (descentDegreeBound e) (descentHeightBound e H) +
        degreeHeightBound (descentDegreeBound e) (descentHeightBound e H + H) ≤ descentGapErrorBound (k + 1) (e, H, n) := le_max_right _ _
    have hLeMaxLeft : splitAbcPrecisionIndex e H n ≤ descentAbcPrecisionIndex (k + 1) (e, H, n) := le_max_left _ _
    have hLeMaxRight : descentAbcPrecisionIndex k (stepTriple (e, H, n)) ≤ descentAbcPrecisionIndex (k + 1) (e, H, n) := le_max_right _ _
    rcases Nat.eq_zero_or_pos (nonrationalRootCount f) with h0 | hpos
    · refine gap_principle_at_mono_constant ?_ (split_gap_of_abc_precision_le (s := (e, H, n)) hf h0 hs _ hLeMaxLeft F B hB)
      have : (splitGapErrorBound e H n : ℝ) ≤ descentGapErrorBound (k + 1) (e, H, n) := by exact_mod_cast hMaxAux2
      simp only at this ⊢
      linarith
    obtain ⟨p, g, G, hp1, hpf, hg, hlt, hcomp, hGNonneg, hN, hfG, hps, hgs, hGProperty⟩ := exists_bounded_root_descent hf hpos hs
    have hH : 1 ≤ H := by obtain ⟨m, hm0, hHAux10, -⟩ := hs; omega
    have hOneLeH : 1 ≤ descentHeightBound e H := hH.trans (le_descent_height_bound e H)
    have hfe : f.natDegree ≤ e := by
      obtain ⟨m, hm0, -, hZBound, -⟩ := hs
      rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at hZBound
    have hd : p.natDegree ≤ e := (natDegree_le_of_dvd hpf hf.ne_zero).trans hfe
    have hBg : AbcHeightAt F (1 / ((descentAbcPrecisionIndex k (stepTriple (e, H, n)) : ℝ) + 1)) B := by
      refine abc_height_at_mono_delta (by positivity) (one_div_le_one_div_of_le (by positivity) ?_) hB
      have : (descentAbcPrecisionIndex k (stepTriple (e, H, n)) : ℝ) ≤ descentAbcPrecisionIndex (k + 1) (e, H, n) := by
        exact_mod_cast hLeMaxRight
      linarith
    have hlg := ih (stepTriple (e, H, n)) g hg (by omega) (hgs.to_rational_polynomial_size hOneLeH) hBg
    have hε : 1 / (((stepTriple (e, H, n)).2.2 : ℝ) + 1) ≤ (1 / ((n : ℝ) + 1)) / p.natDegree := by
      have hd' : (p.natDegree : ℝ) ≤ e := by exact_mod_cast hd
      have hBasicBound : (1 : ℝ) ≤ p.natDegree := by exact_mod_cast hp1
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
      simp only [stepTriple]
      push_cast
      nlinarith
    have hLeOne : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hNegLogTwo : -log 2 ≤ B := abc_constant_lower_bound F _ B (by positivity) hB
    have hGScale := gap_principle_of_composition hp1 hcomp hGNonneg hN hps hgs hGProperty (by positivity) (Nat.cast_nonneg _) F B hNegLogTwo
      (gap_principle_at_mono_epsilon hε hlg)
    have hQParam : RationalPolynomialSize G (descentDegreeBound e) (descentHeightBound e H + H) := (hGProperty.to_rational_polynomial_size hOneLeH).mono le_rfl (by omega)
    have hfq : RationalPolynomialSize f (descentDegreeBound e) (descentHeightBound e H + H) := hs.mono (le_descent_degree_bound e) (by omega)
    have height_condition_of_normalization := gap_principle_of_dvd hGNonneg hfG hQParam hfq (by positivity) hLeOne F _
      (by have : (0 : ℝ) ≤ (descentGapErrorBound k (stepTriple (e, H, n)) : ℝ) + gapTransferErrorBound (descentDegreeBound e) (descentHeightBound e H) :=
            by positivity
          linarith) hGScale
    refine gap_principle_at_mono_constant ?_ height_condition_of_normalization
    have : ((descentGapErrorBound k (stepTriple (e, H, n)) + gapTransferErrorBound (descentDegreeBound e) (descentHeightBound e H) +
        degreeHeightBound (descentDegreeBound e) (descentHeightBound e H + H) : ℕ) : ℝ) ≤ descentGapErrorBound (k + 1) (e, H, n) := by
      exact_mod_cast hSumBound35
    push_cast at this
    linarith

end ArithmeticResults
