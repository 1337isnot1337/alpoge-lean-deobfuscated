/- Reading edition
Constructs a tagged matrix rank realizing hyperfilter limits of product configuration
pairings, with coordinates rescaled by square roots of prescribed logarithmic growth
rates.
-/

module

public import P.Auxiliary.A.AttachRefinementExpectationBoundsPart2
public import P.Auxiliary.L.LimitFormProductAndRowDominancePart2
import P.Auxiliary.G.GaussianLimitOfScaledPairsPart3

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
open GaussianLimit

theorem exists_euclidean_tagged_matrix_limit (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ) (he : ∀ i, 0 < e i)
    (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i))) :
    ∃ r : TaggedMatrixRank (EuclideanSpace ℝ (Fin q)) (EuclideanSpace ℝ (Fin q)), IsGaussianRank r ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ))
        (m : Matrix κ ι ℚ),
        (∀ k i, 0 ≤ (b k).c i) → (∀ k i, 0 ≤ (a k).c i) →
        Tendsto (fun j => (matrixPair 1 (fun k => (productConfig (n j) j (b k).c).up (-(b k).h))
          (fun i => (productConfig (n j) j (a i).c).up (a i).h) m).ex F 1) hyperUltrafilter
          (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
            (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hle : (hyperUltrafilter : Filter ℕ) ≤ atTop := Nat.cofinite_eq_atTop ▸ hyperfilter_le_cofinite
  have hFilterBound : VanishingRadius (hyperUltrafilter : Filter ℕ) (gaussianSequence n e) := fun c => (gaussianSequence_radius_tendsto n e c).mono_left hle
  obtain ⟨r, hr, hs⟩ := exists_eigen_rank_ultralimit F hyperUltrafilter one_pos (gaussianSequence n e) (gaussianSequence n e) hFilterBound hFilterBound fun c k =>
      ⟨_, ((tendsto_pair_ex_gaussian F he hn c k).eventually
        (eventually_le_nhds (lt_add_one _))).filter_mono hle⟩
  refine ⟨r, ⟨hs, fun b a m ξ xiPrime β β' θ hθ => ?_, fun b a m ζ ζ' β β' θ hθ => ?_, fun ξ ζ => ?_⟩,
    tendsto_ex_to_norm F he hn hle hr⟩
  · exact norm_log_convex F n e hr m hθ (fun k => isConvexCombo_self θ (b k))
      (by rintro (_ | i) <;> first | rfl | exact isConvexCombo_self θ _)
  · exact norm_log_convex F n e hr m hθ (by rintro (_ | k) <;> first | rfl | exact isConvexCombo_self θ _)
      fun i => isConvexCombo_self θ (a i)
  · exact tendsto_nhds_unique (ConvergesToForm.one2 F hr ξ ζ) ((tendsto_pair_ex_gaussian F he hn ξ ζ).mono_left hle)

end AuxiliaryTheory.PlanarValuation
