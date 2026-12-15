/- Reading edition
Defines product compatibility of scale data and a rescaled configuration with tenth-root
growth bound, proves tenth-root power identities, and evaluates the lifted family obtained
by adding an offset coordinate.
-/

module

public import P.Zeta.G.GradedFamilyProjection
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ProductCompatibleRescaling

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def ProductCompatibility (c : ℕ) (s : InfiniteDepthScaling) (g : ExtendedGridPoint) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) : Prop :=
  ScaleConditions2 c s g ∧ (g.β * s.T) ^ c ≤ s.G ∧ q₀.Prime ∧ (q₀ : ℝ) ≤ s.T ∧ l + L ≤ g.K ∧
    Real.exp (L * g.η) ≤ q₀ * (1 - 1 / s.T) ∧ m ≤ s.n ∧ IsDecreasingProfile m a ∧ (∀ j μ, a j μ ≤ 1) ∧ g.IsBandConstant a ∧
    (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.schemeTensor i) ∧ (q₀ : ℝ) ^ m * s.T ^ c ≤ q ∧
    Real.log q ≤ s.T / 4

theorem ProductCompatibility.mono {c c' : ℕ} (h : c' ≤ c) {s : InfiniteDepthScaling} {g : ExtendedGridPoint} {q₀ l L m : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ}
    (hs : ProductCompatibility c s g q₀ l L m a q) : ProductCompatibility c' s g q₀ l L m a q := by
  obtain ⟨hR, hG, h1, h2, h3, h4, h5, hDepthExpLower, h7, hAuxBound, hGrowth, hq, hLogLt⟩ := hs
  have hT : 1 ≤ s.T := by linarith [s.hundred_le_T]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hR.2.2.2.1
  refine ⟨ScaleConditions2.mono h hR, (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ hT) h).trans hG, h1, h2, h3,
    h4, h5, hDepthExpLower, h7, hAuxBound, hGrowth, le_trans ?_ hq, hLogLt⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT h) (by positivity)

def rescaleWithAdjustedGrowth (sc : InfiniteDepthScaling) (k : ℕ) (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹) :
    InfiniteDepthScaling where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ (k + 1))⁻¹
  τ := sc.τ
  G := max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))
  lo := sc.lo
  Y := sc.Y
  bounded2 := sc.bounded2
  one_le_n := sc.one_le_n
  depthBound2 := sc.depthBound2.trans (by linarith [sc.hundred_le_T])
  hundred_le_T := by linarith [sc.hundred_le_T]
  threshold_le_half := le_max_left _ _
  tPowInvPos := by have := sc.hundred_le_T; positivity
  power_bound := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.hundred_le_T]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by omega))
  tauPos := sc.tauPos
  tauBound2 := by
    have hT : 0 < sc.T := by linarith [sc.hundred_le_T]
    refine sc.tauBound2.trans (pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hT.le) ?_ 4)
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  lambdaLe := by
    have hT : 0 < sc.T := by linarith [sc.hundred_le_T]
    have hOneLeG : 1 ≤ sc.G := by linarith [sc.hundred_le_T]
    have he0 := sc.tPowInvPos
    have hpos : 0 < ((4 * sc.T) ^ (k + 1))⁻¹ := by positivity
    have hmax : max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) ≤ sc.G := by
      refine max_le (by linarith) ?_
      calc sc.G ^ ((1 : ℝ) / 10) ≤ sc.G ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeG (by norm_num)
        _ = sc.G := Real.rpow_one _
    have hm0 : 0 ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) := le_max_of_le_left (by linarith)
    refine le_trans (pow_le_pow_left₀ (div_nonneg hm0 hpos.le) ?_ 20) sc.lambdaLe
    rw [div_le_div_iff₀ hpos he0]
    nlinarith

theorem le_rpow_tenth_of_pow_le {x G : ℝ} (hx : 0 ≤ x) (h : x ^ 10 ≤ G) : x ≤ G ^ ((1 : ℝ) / 10) := by
  have h1 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num,
    Real.rpow_one] at h1

theorem rpow_tenth_pow_ten {G : ℝ} (hG : 0 ≤ G) : (G ^ ((1 : ℝ) / 10)) ^ 10 = G := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hG, show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

def addCastVal (Q₀ q : ℕ) (z : ZMod Q₀ × ZMod q) : ZMod Q₀ := z.1 + (((z.2.val : ℤ)) : ZMod Q₀)

variable {w : ZeroEstimates.Setup2}

def shiftedProductFamily {s : InfiniteDepthScaling} {Q₀ : ℕ} [NeZero Q₀] {a : ℕ → ℝ → ℝ≥0} (J₀ : w.VanishingWeights s Q₀ a) (q : ℕ) [NeZero q] :
    StructuralData w (ZMod Q₀ × ZMod q) :=
  StructuralData.addFamily
    (StructuralData.comap2 J₀.toRationalApproximantFamily.toStructuralData (addCastVal Q₀ q) fun Z hDataZ =>
      (show Uniform2 (pair2 (fun o => (Z o).1) fun o => (Z o).2) from hDataZ).pair_add_function_of_snd (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q₀)) |>.toPaired)
    (StructuralData.comap2 (StructuralData.scaledPartitionFamily 1) Prod.fst fun Z hDataZ =>
      (show Uniform2 (pair2 (fun o => (Z o).1) fun o => (Z o).2) from hDataZ).toPaired)

theorem offCoordinateLift_apply {s : InfiniteDepthScaling} {Q₀ : ℕ} [NeZero Q₀] {a : ℕ → ℝ → ℝ≥0} (J₀ : w.VanishingWeights s Q₀ a) (q : ℕ) [NeZero q]
    (B₀ : SampleDomain → ZMod Q₀) (X : SampleDomain → ZMod q) :
    (shiftedProductFamily J₀ q).Y (pair2 B₀ X) = J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀ := by
  simp only [shiftedProductFamily, StructuralData.addFamily, StructuralData.comap2, StructuralData.scaledPartitionFamily, one_smul]
  rfl

end ZetaTheory.ProductCompatibleRescaling
