/- Reading edition
Combines height rules, enlarged height transfer, projection, restriction, and level
scaling to prove the final height bound for fixed points of weight one systems.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K ArithmeticThetaSystem

variable {e C : ℕ → ℕ → ℕ} {d G : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem le_iterate_third (j : ℕ) (x : ℕ × ℕ × ℕ) : x.2.2 ≤ ((heightRecursionStep e C d G)^[j] x).2.2 := by
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih => exact le_trans (by simp only [heightRecursionStep]; omega) (ih (heightRecursionStep e C d G x))

private theorem LowHeight.mono {g k} {X : ArithmeticThetaSystem g k Γ} {D D' H H'} (h : X.LowHeight D H) (hD : D ≤ D') (hH : H ≤ H') :
    X.LowHeight D' H' := by
  obtain ⟨⟨L, _, _, i, y, a, b, c⟩, S, s, t⟩ := h
  exact ⟨⟨L, _, ‹_›, i, y, a, b.trans hD, c.trans hH⟩, S, s, t.trans hH⟩

theorem final_height_bound_of_rules : FixedHeightRules → EffectiveEnlargedHeightTransfer → DeterminingProjectionExists → ProjectionRestriction → LevelScaling → FinalHeightBound := by
  intro rules effective_enlarged_height_transfer zero restrict low e C hC G Γ X d a η i₀ hd fixed height
  have hHeight := height.1
  suffices key : ∀ j g k (Y : ArithmeticThetaSystem g k Γ) (φ : Hom Y X) b ν B, g < j → g ≤ G → φ.IsIsometricEmbedding → 0 < ν →
      ν • a - φ.real b ∈ X.periodLattice3 → X.IsNearTorsion a ((heightRecursionStep e C d G)^[j] (k, ν, B)).2.2 η from
    key _ G 1 X (.refl5 X) a 1 1 G.lt_succ_self le_rfl Hom.id_isIsometricEmbedding one_pos (by simp [Hom.refl5])
  intro j
  induction j with
  | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro g k Y φ b ν B hj hG hφ hNuPos hb
    have up := le_iterate_third (e := e) (C := C) (d := d) (G := G) j (heightRecursionStep e C d G (k, ν, B))
    rw [Function.iterate_succ_apply]
    change B + k + ν + ν ^ 2 * heightIncrementBound e C d (G + k) ≤ _ at up
    obtain ⟨f₁, h₁⟩ := (rules _ _ _ X a η fixed).2 ν _ hNuPos.ne' hb
    obtain ⟨p₁, p₂⟩ := effective_enlarged_height_transfer _ _ _ X _ _ Y φ b hφ
    have f₂ := p₁.1 f₁
    rcases eq_or_ne g 0 with rfl | g₀
    · exact ⟨ν, hNuPos, by omega, .inl (by rwa [Subsingleton.elim b 0, map_zero, sub_zero] at hb)⟩
    by_cases test : Y.IsDeterminingOrbit (evenFactorialBound e C d (G + k)) b
    · have one : 1 ≤ ν ^ 2 := Nat.one_le_pow _ _ hNuPos
      refine ⟨ν, hNuPos, by omega, .inr ⟨g, hG, k, by omega, Y, φ, b, hφ, hb, LowHeight.mono
        (low e C hC _ _ _ Y d _ b _ g₀ (by omega) i₀ hd f₂ ((p₂ i₀ f₂ _).1 (h₁ height)) test) (by nlinarith) ?_⟩⟩
      rw [← mul_assoc, mul_comm _ (_ ^ 2)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_add_self.trans up) hHeight
    obtain ⟨p, q, hp, hq, x, hx⟩ := zero _ _ _ Y (evenFactorialBound e C d (G + k)) (G + k + evenFactorialBound e C d (G + k)) b (by omega)
      (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _) f₂ test
    obtain ⟨g', hg', Y', φ', hφ', range⟩ := restrict _ _ _ Y _ p q (Nat.factorial_ne_zero _) hp hq
    obtain ⟨b', hb'⟩ := range x
    refine ih g' _ Y' (φ.comp φ') b' _ _ (by omega) (by omega) (hφ.comp hφ') (mul_pos hNuPos (Nat.factorial_pos _)) ?_
    have := add_mem (nsmul_mem hb (relationSquareBound (G + k + evenFactorialBound e C d (G + k))).factorial) (φ.real_mem_periodLattice hx)
    rw [map_sub, map_nsmul, ← hb', smul_sub, sub_add_sub_cancel, ← mul_smul, mul_comm] at this
    exact this

end PeriodLatticeRealization.ConcreteEstimates
