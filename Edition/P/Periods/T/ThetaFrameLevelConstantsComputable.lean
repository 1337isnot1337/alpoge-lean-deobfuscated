/- Reading edition
Shows that four times the transported coordinate grading gives admissible frame levels
with theta frame height comparison constants, and that both constant functions are
computable, using positivity and composition of computable maps.
-/

import P.AdditionalResults.F.FoundationTriadImportBundle
import P.Periods.C.ComputableThetaFrameExponents
import P.Periods.T.ThetaLevelExtensionDegree
import P.Periods.E.EventualThetaFrameHeightBounds

namespace PeriodLatticeRealization

open Transcendence.K Matrix ArithmeticCore.AbelianHeights2

theorem frame_comparison_constants_admissible :
    diagonalLogSumBoundWith (fun g n => 4 * heightBoundConstant2 g (n + 1)) fun g n M d => thetaFrameHeightComparison g M (n + 1) * d := by
  refine fun g _ n => ⟨by unfold heightBoundConstant2 thetaFrameLevelThreshold reductionConstant; positivity, fun M hM hd => ?_⟩
  simpa only [Nat.cast_mul, Nat.cast_succ] using theta_frame_bound_of_level n.succ_ne_zero
    (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)) ((dvd_mul_right _ _).trans hd)

private theorem computable_bound_comp_mul {α : Type} [Primcodable α] {B : ℕ → ℕ → ℕ → ℕ} {g n M d : α → ℕ}
    (h : Computable fun x : ℕ × ℕ × ℕ => B x.1 x.2.1 x.2.2) (hg : Computable g) (hn : Computable n) (hM : Computable M)
    (hd : Computable d) : Computable fun x => B (g x) (M x) (n x + 1) * d x :=
  Computable2.tailComplementSum.mul (h.comp (hg.pair (hM.pair (Computable.succ.comp hn))) :) hd

theorem computable_frame_level_constant : Computable₂ fun g n => 4 * heightBoundConstant2 g (n + 1) := by
  have h := computable_coord_grading
  generalize heightBoundConstant2 = A at h
  exact Computable2.tailComplementSum.mul (.const 4) (h.comp .fst (Computable.succ.comp .snd))

theorem computable_frame_height_comparison :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => thetaFrameHeightComparison x.1 x.2.2.1 (x.2.1 + 1) * x.2.2.2 := by
  have h := computable_frame_height_comparison2
  generalize thetaFrameHeightComparison = B at h
  have a := (@Computable.snd ℕ (ℕ × ℕ) _ _).comp (@Computable.snd ℕ (ℕ × ℕ × ℕ) _ _)
  have k := computable_bound_comp_mul h (@Computable.fst ℕ (ℕ × ℕ × ℕ) _ _)
    ((@Computable.fst ℕ (ℕ × ℕ) _ _).comp (@Computable.snd ℕ (ℕ × ℕ × ℕ) _ _))
    ((@Computable.fst ℕ ℕ _ _).comp a) ((@Computable.snd ℕ ℕ _ _).comp a)
  exact k.of_eq fun _ => rfl

theorem main_bound_four : FrameRealizabilityWithLevelBound fun _ => 4 := by
  refine fun g hg => ⟨four_pos, fun M hM h₄ Ω h L _ _ i y hy => ?_⟩
  obtain ⟨k, hk, alg⟩ := eventual_frame_realizability g hg
  obtain ⟨K, _, _, _, z, rfl, rfl, -⟩ := exists_theta_level_extension hM.ne' h₄ hk.ne' Ω h L i y hy
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, -, hκ⟩ := z.hMatchesClass
  have N₀ : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mul_pos hM hk).ne'
  obtain ⟨F, _, _, _, j, w, e, c, hc⟩ := alg (M * k) (mul_pos hM hk) (dvd_mul_left _ _) z.Ω h K z.i
    (fun b => ζ ^ (∑ l, (b.1 l : ℕ) * (b.2 l : ℕ)) * z.y b) ⟨κ, funext fun b => by
      have e : thetaChar z.Ω (point2 b) = κ * z.i (z.y b) := congrFun hκ b
      rw [theta_constant_eq_phase_mul_char h.1, e, Pi.smul_apply, Function.comp, map_mul, map_pow, hζ, smul_eq_mul,
        mul_left_comm, ← zpow_natCast, ← ex_int_mul, thetaCharacteristicPhase]
      refine congrArg (fun t => κ * (ex t * z.i (z.y b))) ?_
      rw [Int.cast_natCast]
      simp only [dotProduct, hcLe2, point2, Nat.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      clear e
      generalize M * k = N at b N₀
      push_cast
      field_simp⟩
  let u (a : Fin M) : Fin (M * k) := ⟨a * k, Nat.mul_lt_mul_of_pos_right a.2 hk⟩
  have hu (b : LayeredIndex (Fin g) M) : point2 ((u ∘ b.1, u ∘ b.2) : LayeredIndex (Fin g) (M * k)) = point2 b := by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    ext l <;> simp [point2, u, mul_div_mul_right _ _ this]
  refine ⟨F, inferInstance, inferInstance, ((algebraMap K F).comp (algebraMap L K)).toAlgebra, j,
    fun f => w fun o => (u ∘ (f o).1, u ∘ (f o).2), by rw [← e]; rfl, c, funext fun f => Eq.trans ?_ (congrFun hc _)⟩
  simp only [frame_det_eq_phase_prod_mul_jet_det h, thetaCharacteristicPhase, hu]

end PeriodLatticeRealization
