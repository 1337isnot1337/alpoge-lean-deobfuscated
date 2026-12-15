/- Reading edition
Defines evaluation in normalized coordinates, finite chart representations of forms,
logarithmic norms of finite places and coordinate models for homogeneous hypersurfaces.
-/

import P.Vojta.D.DerivationTransferStatements

section

noncomputable section
namespace ArithmeticCore.V.importedCharts
open StatementData NumberField Height Real Module MvPolynomial

def chartEval2 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure PeriodRepresentation (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  numCharts : ℕ
  pairing_radical_bound : ℕ
  chart2 : Fin numCharts → Fin (P.M + 1)
  s : Fin numCharts → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin numCharts → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with chart2 t = b, chartEval2 P b (r t * s t) = den
  c : Fin numCharts → Fin N → Fin pairing_radical_bound → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin numCharts → Fin pairing_radical_bound → Fin m → Fin P.n → P.K
  expand : ∀ t i, chartEval2 P (chart2 t) (s t) * (f i / P.x (chart2 t) ^ k) =
    ∑ a, chartEval2 P (chart2 t) (c t i a) * ∏ l, P.logJacobian2 (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    chartEval2 P (chart2 t) (s t * P.g j ^ n) * u t a l i = chartEval2 P (chart2 t) p ∧
    chartEval2 P (chart2 t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = chartEval2 P (chart2 t) p'

def logNorm2 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

structure ImportedModel {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  aeval_sum_eq_zero_iff_coeffs_eq_zero : e 0 = 0
  hCoordOrOne : ∀ b, P.x b = ι (γ b) * z (e b)
  jet_block_map_eq_top : ∀ i, ∃ b, e b = i
  base_scalar_mem_local_ring : ∀ b c, ι c ∈ P.chart2 b
  empty : ∀ j, P.g j = 1
  generic2 : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d →
      (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.shiftDerivation j (z i.succ.castSucc) = if i = j then 1 else 0

end ArithmeticCore.V.importedCharts
