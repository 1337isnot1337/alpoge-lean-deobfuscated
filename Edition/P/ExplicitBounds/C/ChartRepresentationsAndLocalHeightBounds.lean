/- Reading edition
Defines chartwise period representations and local estimates, then formulates a global
height bound and a description of truncated counting by bad finite places.
-/

import P.ExplicitBounds.L.LogJacobianSpecializationStatements

section

noncomputable section

namespace ArithBounds.PeriodBounds

open StatementData NumberField Height Real Module MvPolynomial

def evalChart (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure _root_.ArithmeticCore.V.importedCharts.ChartPresentation (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  numCharts : ℕ
  pairing_radical_bound : ℕ
  chart2 : Fin numCharts → Fin (P.M + 1)
  s : Fin numCharts → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin numCharts → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  hDenPos6 : 0 < den
  partition : ∀ b, ∑ t with chart2 t = b, evalChart P b (r t * s t) = den
  c : Fin numCharts → Fin N → Fin pairing_radical_bound → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin numCharts → Fin pairing_radical_bound → Fin m → Fin P.n → P.K
  expand : ∀ t i, evalChart P (chart2 t) (s t) * (f i / P.x (chart2 t) ^ k) =
    ∑ a, evalChart P (chart2 t) (c t i a) * ∏ l, P.logWronskian (u t a l)
  hUSpec2 : ∀ t a l i, u t a l i ≠ 0 ∧
    ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      evalChart P (chart2 t) (s t * P.g j ^ n) * u t a l i = evalChart P (chart2 t) p ∧
      evalChart P (chart2 t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = evalChart P (chart2 t) p'

def _root_.ArithmeticCore.V.importedCharts.logPrimeNorm2 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def _root_.ArithmeticCore.V.importedCharts.IsBadPlace2 (P : Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure _root_.ArithmeticCore.V.importedCharts.LocalChartBounds {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ}
    (k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (badLocus : FinitePlace F → Prop)
    (infSelector : Fin m → InfinitePlace F → B) (finSelector : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i,
    w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (infSelector l w))
  finite : ∀ (w : FinitePlace F) i,
    w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (finSelector l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ badLocus w → ∀ l i, w (U (finSelector l w) i) = 1

def GlobalHeightBoundOfLocalChartBounds : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B]
  [Fintype ι] [Fintype κ] [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F)
  (U : B → ι → F) (badLocus : FinitePlace F → Prop) (infSelector : Fin m → InfinitePlace F → B)
  (finSelector : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 → (∀ a, J a ≠ 0) →
  (∀ a i, U a i ≠ 0) → {w | badLocus w}.Finite →
  ArithmeticCore.V.importedCharts.LocalChartBounds k R y x J U badLocus infSelector finSelector →
  logHeight y ≤ k * logHeight x + ∑ l, ArithmeticCore.V.localHeightSum J U (infSelector l) (finSelector l) +
    m * (∑ᶠ (w) (_ : badLocus w), ArithmeticCore.V.importedCharts.logPrimeNorm2 w) + (m + 2) * finrank ℚ F * log R

def TruncatedCountProperties : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F]
  (y : Fin (P.M + 1) → F),
  P.truncCount2 y = (∑ᶠ (w) (_ : ArithmeticCore.V.importedCharts.IsBadPlace2 P y w), ArithmeticCore.V.importedCharts.logPrimeNorm2 w) /
      finrank ℚ F ∧
    0 ≤ P.truncCount2 y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | ArithmeticCore.V.importedCharts.IsBadPlace2 P y w}.Finite)

end ArithBounds.PeriodBounds
