/- Reading edition
Bounds the squared norm of the cap coordinate by the squared norm of a reduced point plus
a T⁻⁸ error, under closeness to the generic fibre or under good combined point hypotheses.
-/

module
public import P.AuxiliaryBounds.S.SphereCapSetupData
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.CapSetup

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Data2

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}
  (D : Data2 w sc g c σ₀ Nodes Grid N AlgNumbers C p)

theorem coord_normSq_le_of_close (q : L × L) (hq : q ≠ 0) (x : w.W.M.F)
    (hd : dist (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.supportFiltration.eval2 q).center2) (D.frame4.betaScale2.toNNReal • x) ≤ g.β / sc.T ^ 9) :
    norm2 D.currentChainFiltration ^ 2 ≤ norm2 (w.restrictValue p x) ^ 2 + (norm2 (w.restrictValue p x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hξ : norm2 D.currentChainFiltration = norm2 (D.cur.D.supportFiltration.eval2 q) / ((D.cur.k : ℝ) * (D.frame4.betaScale2.toNNReal : ℝ)) := by
    rw [Data2.currentChainFiltration, ReductionData6.normFromZero_scaledReduced, ReductionData6.normFromZero_projectiveReduction _ _ hq]
  have hNormInvariant : norm2 (w.restrictValue p x) = norm2 x := (LocalExpansionData.degree_reduce _ p x).2
  rw [hξ, hNormInvariant]
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hβ : 0 < g.β := g.beta_pos
  have hBetaLeActivity : g.β ≤ D.frame4.betaScale2 := D.frame4.base_le
  have hActivityPos : 0 < D.frame4.betaScale2 := lt_of_lt_of_le hβ hBetaLeActivity
  have hActivityCoe : ((D.frame4.betaScale2.toNNReal : ℝ)) = D.frame4.betaScale2 := Real.coe_toNNReal _ hActivityPos.le
  have hk : (1 : ℝ) ≤ D.cur.k := by
    rw [D.cur.hk]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
  have hTPos : 0 < sc.T := by linarith
  have h1 : norm2 (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.supportFiltration.eval2 q).center2) ≤ norm2 (D.frame4.betaScale2.toNNReal • x) + g.β / sc.T ^ 9 := by
    unfold norm2
    have h2 := dist_triangle (((D.cur.k : ℝ≥0))⁻¹ • (D.cur.D.supportFiltration.eval2 q).center2) (D.frame4.betaScale2.toNNReal • x) 0
    linarith
  rw [MetricCone.normOf_smul, MetricCone.normOf_smul, hActivityCoe] at h1
  push_cast at h1
  have hsq : norm2 (D.cur.D.supportFiltration.eval2 q) ≤ norm2 (D.cur.D.supportFiltration.eval2 q).center2 + |(D.cur.D.supportFiltration.eval2 q).mean2| := by
    unfold norm2
    rw [← AuxiliaryTheory.PrimeCoordinates.ForwardStep.dist_centered_eq_abs_first_moment (W := w.W) (D.cur.D.supportFiltration.eval2 q)]
    have := dist_triangle (D.cur.D.supportFiltration.eval2 q) (D.cur.D.supportFiltration.eval2 q).center2 0
    rw [dist_comm (D.cur.D.supportFiltration.eval2 q) (D.cur.D.supportFiltration.eval2 q).center2] at this
    linarith
  have hF0 : 0 ≤ norm2 (D.cur.D.supportFiltration.eval2 q) := dist_nonneg
  have hm := D.cur.mean q hq
  rw [hActivityCoe]
  have hc0 : 0 ≤ norm2 (D.cur.D.supportFiltration.eval2 q).center2 := dist_nonneg
  have hNormNonneg : 0 ≤ norm2 x := dist_nonneg
  generalize norm2 (D.cur.D.supportFiltration.eval2 q) = F at hsq hF0 ⊢
  generalize norm2 (D.cur.D.supportFiltration.eval2 q).center2 = c at hsq h1 hc0
  generalize (D.cur.D.supportFiltration.eval2 q).mean2 = μ at hsq hm
  generalize norm2 x = n at h1 hNormNonneg ⊢
  generalize (D.cur.k : ℝ) = K at hk h1 hm ⊢
  generalize D.frame4.betaScale2 = A at hBetaLeActivity hActivityPos h1 ⊢
  have hK0 : 0 < K := by linarith
  have he0 : 0 < (sc.T ^ 9)⁻¹ := by positivity
  have hTPowNegEight : sc.T ^ (-8 : ℤ) = sc.T * (sc.T ^ 9)⁻¹ := by
    rw [zpow_neg, zpow_ofNat]; field_simp
  have he1 : (sc.T ^ 9)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hBetaDivLe : g.β / sc.T ^ 9 ≤ A * (sc.T ^ 9)⁻¹ := by
    rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hBetaLeActivity he0.le
  have hBetaDivT100Le : g.β / sc.T ^ 100 ≤ A * (sc.T ^ 9)⁻¹ :=
    le_trans (div_le_div_of_nonneg_left hβ.le (by positivity)
      (pow_le_pow_right₀ (by linarith) (by norm_num))) hBetaDivLe
  generalize (sc.T ^ 9)⁻¹ = e at he0 hTPowNegEight he1 hBetaDivLe hBetaDivT100Le
  have hc1 : c ≤ K * A * (n + e) := by
    have h3 : c = K * (K⁻¹ * c) := by field_simp
    rw [h3]
    have h4 : K⁻¹ * c ≤ A * (n + e) := by nlinarith
    calc K * (K⁻¹ * c) ≤ K * (A * (n + e)) := mul_le_mul_of_nonneg_left h4 hK0.le
      _ = K * A * (n + e) := by ring
  have hμ1 : |μ| ≤ K * A * e := by
    calc |μ| ≤ K * g.β / sc.T ^ 100 := hm
      _ = K * (g.β / sc.T ^ 100) := by ring
      _ ≤ K * (A * e) := mul_le_mul_of_nonneg_left hBetaDivT100Le hK0.le
      _ = K * A * e := by ring
  have hS : 0 < K * A := by positivity
  rw [div_pow, div_le_iff₀ (by positivity), hTPowNegEight]
  have hu : F ^ 2 ≤ (K * A) ^ 2 * (n + 2 * e) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hF0 (by nlinarith) 2
  have hSqBound : (n + 2 * e) ^ 2 ≤ n ^ 2 + (n + 1) * (sc.T * e) := by
    nlinarith [mul_le_mul_of_nonneg_right hT (by positivity : 0 ≤ n * e),
      mul_le_mul_of_nonneg_right hT he0.le]
  nlinarith [mul_le_mul_of_nonneg_left hSqBound (by positivity : 0 ≤ (K * A) ^ 2)]

theorem normSq_coord_le_of_good (u : 𝓞 L) (hu : ∀ v', D.frame4.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : SampleDomain → 𝓞 L) (hLoc20 : Loc V₀)
    (hpr : prob (fun o => V₀ o ≠ D.frame4.V none o + u * D.frame4.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc D.frame4.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (D.frame4.U γ)) x) :
    norm2 D.currentChainFiltration ^ 2 ≤ norm2 (w.restrictValue p x) ^ 2 + (norm2 (w.restrictValue p x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((((D.frame4.τ • u : 𝓞 L)) : L), (1 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
  exact D.coord_normSq_le_of_close _ hq x (D.cur.projection_of_avoidance u hu hh V₀ hLoc20 hpr x hx)

theorem normSq_coord_le_of_swap (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc (D.frame4.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.frame4.τ) (some (.inr ()), D.frame4.τ)) D.frame4.V x) :
    norm2 D.currentChainFiltration ^ 2 ≤ norm2 (w.restrictValue p x) ^ 2 + (norm2 (w.restrictValue p x) + 1) * sc.T ^ (-8 : ℤ) := by
  have hq : ((1 : L), (0 : L)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  exact D.coord_normSq_le_of_close _ hq x (D.cur.hSwapInvariant x hx)

end Data2

end ZeroEstimates.Field.Quantitative2.LowerBound.CapSetup
