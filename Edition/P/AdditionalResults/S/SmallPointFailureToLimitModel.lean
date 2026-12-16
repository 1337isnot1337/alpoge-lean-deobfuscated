/- Reading edition
Reduces failure of the uniform projective small point bound to existence of a limit model
with a dense family of points satisfying orbit growth bounds.
-/

import P.AdditionalResults.S.SmallPointReductionFramework
import P.AdditionalResults.R.RationalOrbitModelsAndUltralimits
import P.AdditionalResults.T.TensorHeightsAndOrbitGrowth
set_option autoImplicit false

namespace IntegralBasis.IntegralChangeOfBasis
open DerivationHeights.IntegralChangeOfBasis
open MvPolynomial Filter BoundContext ArithmeticBackground

theorem chartData2 (σ : InfiniteDepthScaling) {M δ e : ℕ} (two : 2 ≤ δ) (n : σ.I → ℕ) (hn : Tendsto n σ.U atTop) (A : ∀ i, RationalOrbitConfiguration (M := M) algebraicTupleLogHeight δ e (n i)) :
    Nonempty (DenseDynamicalData σ) := by
  obtain ⟨δ, κ, f, F, J, a1, a2, a3, hIterAckFour, hIterAckFive, hAckFourSix, a7, hAckSixEight, hGroundDominates, b, c⟩ := exists_dynamical_model (Q := σ.Q)
    ⟨σ.U, Germ.coeRingHom (σ.U : Filter σ.I), σ.rep, σ.coe_rep, fun _ _ => Germ.coe_eq⟩ two n hn normalized_log_height_nonneg3 A
  refine ⟨⟨⟨M, δ, a1, f, a2, F, a3, J, hIterAckFour, hIterAckFive, hAckFourSix, fun x h => a7 x fun P p => h p⟩, κ, hAckSixEight, hGroundDominates, fun x h => ⟨1, ?_⟩, fun G e h g => ?_⟩⟩
  · rw [one_smul]
    obtain ⟨p, q, r, s⟩ := b x ⟨h.1, fun P p => h.2.1 p, h.2.2.1, h.2.2.2⟩
    exact ⟨p, fun P a => q P a, r, s⟩
  · obtain ⟨x, ⟨p, q, r, s⟩, t⟩ := c G e h g
    exact ⟨x, ⟨p, fun P a => q P a, r, s⟩, t⟩

theorem reduce2 : AdaptedPolynomialBasis := fun h => by
  obtain ⟨N, δ, d, two, h⟩ : ∃ N δ d, 2 ≤ δ ∧ ∀ n : ℕ, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : SupportingContext.ProjectiveEndomorphism K N δ),
      Module.finrank ℚ K = d ∧ (n : ℕ∞) < {x : Projectivization K (Fin (N + 1) → K) |
        Condition Height.logHeight (weightedCopies f.F) δ (1 * (n + 1)) x.rep}.encard := by
    by_contra! c
    refine h fun N δ d two => ?_
    choose B hB using fun d => c N δ d two
    refine ⟨(Finset.range (d + 1)).sup B + 1 + 1, fun K _ _ f l => ?_⟩
    have q : B (Module.finrank ℚ K) ≤ _ := Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l))
    generalize (Finset.range (d + 1)).sup B = b at q
    refine (Set.encard_le_encard fun x hx => ?_).trans ((hB _ K _ inferInstance f rfl).trans (Nat.cast_le.2 (by omega)))
    replace hx : ((b + 1 + 1 : ℕ) : ℝ) * f.canonicalHeight8 x.rep ≤ 1 := hx
    obtain ⟨C, hC⟩ := logHeight_iterate_le2 two f x.rep
    refine Condition.mono Height.logHeight_nonneg (l := b + 1) (by omega) ⟨((b + 1 : ℕ) + 1) * C, fun n =>
      (mul_le_mul_of_nonneg_left (hC n) (by positivity)).trans ?_⟩
    rw [mul_add, ← mul_assoc, ← Nat.cast_succ]
    exact add_le_add (mul_le_of_le_one_left (by positivity) hx) le_rfl
  obtain ⟨M, hM⟩ := exists_degree_bound3 (k := Qbar) N d
  exact ⟨⟨ℕ, hyperfilter ℕ, Nat.cast, tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop⟩,
    chartData2 _ (e := d + 1) two id Nat.hyperfilter_le_atTop fun n => Classical.choice (by
      obtain ⟨K, _, _, f, a, b⟩ := h n
      refine hM δ n K f.F f.hom f.hTrivialZero a _ _ Height.logHeight_nonneg (fun e L hL => ?_) b
      choose P hMulBound6 BinaryPolynomial2 using hL
      refine (absLogHeight2 P hMulBound6).imp fun C hC x => ?_
      rw [show L (DerivationHeights.IntegralChangeOfBasis.toTensor2 fun s j => e s (x j)) = _ from funext fun t => (BinaryPolynomial2 t _).symm]
      refine (hC _).trans (add_le_add (mul_le_mul_of_nonneg_left ((affine_height_tensor_le_sum _ _).trans_eq ?_) (Nat.cast_nonneg _)) le_rfl)
      rw [Finset.sum_congr rfl fun s _ => affine_height_embedding_eq_normalized (e s) x, Finset.sum_const, Finset.card_fin, ← a, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')])⟩

end IntegralBasis.IntegralChangeOfBasis
