/- Reading edition
Restates distance identities and convexity for interpolated geodesics, plus a flat
comparison result producing an asymptotically monotone flat valuation from triangle data
satisfying derivative conditions.
-/

module

public import P.Auxiliary.F.FlatValuationCompactnessAndHomogenizationPart2
import P.Auxiliary.T.TangentRealizationFlatStripComparisonPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

namespace GeodesicValuation
variable {P : Type} (G : GeodesicValuation P)

theorem d_geodesic_geodesic (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.interp p q r) (G.interp p q s) = |r - s| * G.d p q :=
  PlaneGeometry2.d_geodesic_geodesic G p q hr hs
theorem d_geodesic_le_weighted_sum (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.interp p q r) (G.interp p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' :=
  PlaneGeometry2.d_geodesic_le_weighted_sum G p q p' q' hr
theorem convexOn_d_geodesic (a b q : P) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.interp a b s) :=
  PlaneGeometry2.convexOn_d_geodesic G a b q
theorem exists_differentiableAt_d_geodesic (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁)
    (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.interp a b s)) r :=
  PlaneGeometry2.exists_differentiableAt_d_geodesic G a b q h0 h h1

theorem exists_flat_of_geodesic_deriv (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.interp a b r))
    (hd : HasDerivAt (fun s => G.d q (G.interp a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : EuclideanPlane) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.interp a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.PositivelyHomogeneous ∧ (∀ O, G.AsympMonotone O → F'.AsympMonotone O) ∧
      ∀ (x : LabeledTensor P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.supportLogLe N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N :=
  PlaneGeometry2.exists_flat_of_geodesic_deriv G a b q r θ hr hθ hab hq hd A B Q c hA hB hQ hc

end GeodesicValuation

end AuxiliaryTheory
