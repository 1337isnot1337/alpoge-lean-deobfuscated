/- Reading edition
Constructs reduction data from rational orbit configurations of unbounded size and applies
the construction to failure of a uniform bound.
-/

import P.AdditionalResults.P.ProjectiveDynamicsUniformityReduction
import P.AdditionalResults.P.PreperiodicOrbitsAndUltraproducts
set_option autoImplicit false

namespace DerivationHeights.IntegralChangeOfBasis
open MvPolynomial Filter BoundContext ArithmeticBackground

theorem chartData2 (σ : InfiniteDepthScaling) {M δ e : ℕ} (two : 2 ≤ δ) (n : σ.I → ℕ) (hn : Tendsto n σ.U atTop) (A : ∀ i, RationalOrbitConfiguration Qbar M δ e (n i)) :
    Nonempty (DenseDynamicalData σ) := by
  obtain ⟨δ, κ, f, F, J, a1, a2, a3, hIterTwoPowAck, hIterTwoPowAckFive, hIterAckFourSix, a7, hAckSixIterEight, hGroundDominates, b, c⟩ := FieldUltrapower.chartData2 (Q := σ.Q)
    ⟨σ.U, Germ.coeRingHom (σ.U : Filter σ.I), σ.rep, σ.coe_rep, fun _ _ => Germ.coe_eq⟩ two n hn A
  refine ⟨⟨⟨M, δ, a1, f, a2, F, a3, J, hIterTwoPowAck, hIterTwoPowAckFive, hIterAckFourSix, fun x h => a7 x fun P p => h p⟩, κ, hAckSixIterEight, hGroundDominates, fun x h => ⟨1, ?_⟩, fun G e h g => ?_⟩⟩
  · rw [one_smul]
    obtain ⟨p, q, r, s⟩ := b x ⟨h.1, fun P p => h.2.1 p, h.2.2.1, h.2.2.2⟩
    exact ⟨p, fun P a => q P a, r, s⟩
  · obtain ⟨x, ⟨p, q, r, s⟩, t⟩ := c G e h g
    exact ⟨x, ⟨p, fun P a => q P a, r, s⟩, t⟩

theorem reduce2 : AdaptedPolynomialBasis := fun h => by
  obtain ⟨N, δ, d, two, h⟩ : ∃ N δ d, 2 ≤ δ ∧ ∀ n : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : SupportingContext.ProjectiveEndomorphism K N δ),
      Module.finrank ℚ K = d ∧ (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) | f.FrameReduction x.rep}.encard := by
    by_contra! c
    refine h fun N δ d two => ?_
    choose B hB using fun d => c N δ d two
    exact ⟨(Finset.range (d + 1)).sup B, fun K _ _ f l => (hB _ K _ inferInstance f rfl).trans
      (Nat.cast_le.2 (Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))))⟩
  obtain ⟨M, hM⟩ := exists_degree_bound3 (k := Qbar) N d
  exact ⟨⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩,
    chartData2 _ (e := d + 1) two id Nat.hyperfilter_le_atTop fun n => Classical.choice (by
      obtain ⟨K, _, _, f, a, b⟩ := h n
      exact hM δ n K f.F f.hom f.hTrivialZero a b)⟩

end DerivationHeights.IntegralChangeOfBasis
