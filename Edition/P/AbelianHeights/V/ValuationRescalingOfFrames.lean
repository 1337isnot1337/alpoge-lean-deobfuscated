/- Reading edition
Finds constants matching field valuations at a place and bounds valuations of elements
close to integral constants. Uses these to rescale a frame so an element near one moves
closer to one.
-/

module
public import P.AbelianHeights.K.KummerLiftStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.Lift
open scoped NNReal

variable {F : Type} [Field F] [Algebra AlgebraicNumbers3 F]

private lemma exists_const_with_same_valuation {s : FinitePlace5} {v : Valuation F ℝ≥0} (hWitness : IsLocallyDiscreteExtension s v) (x : F) :
    ∃ a : AlgebraicNumbers3, s.v a = v x ∧ (a = 0 ↔ x = 0) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx], by simp [hx]⟩
  obtain ⟨K, π, hS, -, hLevel, -, hK⟩ := hWitness.level {x}
  obtain ⟨n, hn⟩ := hK x (hS (by simp)) hx
  exact ⟨π ^ n, by rw [map_zpow₀, hn], ⟨fun h => absurd h (zpow_ne_zero n hLevel), fun h => absurd h hx⟩⟩

private lemma valuation_le_one_of_sub_const_le {s : FinitePlace5} {v : Valuation F ℝ≥0} (hWitness : IsLocallyDiscreteExtension s v) {c e : AlgebraicNumbers3} (hc : s.v c ≤ 1)
    (he : s.v e ≤ 1) {x : F} (hx : v (x - algebraMap AlgebraicNumbers3 F e) ≤ s.v c) : v x ≤ 1 := by
  have : x = (x - algebraMap AlgebraicNumbers3 F e) + algebraMap AlgebraicNumbers3 F e := by ring
  rw [this]
  exact (Valuation.map_add _ _ _).trans (max_le (hx.trans hc) (by rw [hWitness.const]; exact he))

private lemma eq_one_of_mul_eq_one_of_le_one {x y : ℝ≥0} (hx : x ≤ 1) (hy : y ≤ 1) (h : x * y = 1) : x = 1 := by
  refine le_antisymm hx ?_
  by_contra hlt
  push_neg at hlt
  have : x * y ≤ x := mul_le_of_le_one_right (by positivity) hy
  rw [h] at this
  exact absurd (this.trans_lt hlt) (lt_irrefl 1)

public theorem frame_rescaling_holds : FrameRescaling := by
  classical
  intro hVal _ hConst F _ _ s v g T ψ f c r hT hψ hf hr hc hc1
  have hP := hT.place
  have hAlgMapNe : ∀ x : AlgebraicNumbers3, x ≠ 0 → algebraMap AlgebraicNumbers3 F x ≠ 0 := fun x hx => (map_ne_zero (algebraMap AlgebraicNumbers3 F)).2 hx
  obtain ⟨a, ha, ha0⟩ := exists_const_with_same_valuation hP ψ
  have haNe : a ≠ 0 := fun h => hψ (ha0.1 h)
  obtain ⟨b, hb, hbVal⟩ := exists_const_with_same_valuation hP (f - 1)
  obtain ⟨u, hwu, hu⟩ : ∃ u, f - 1 = algebraMap AlgebraicNumbers3 F b * u ∧ v u ≤ 1 := by
    by_cases h : b = 0
    · exact ⟨0, by simp [hbVal.1 h], by simp⟩
    refine ⟨(f - 1) / algebraMap AlgebraicNumbers3 F b, by rw [mul_div_cancel₀ _ (hAlgMapNe b h)], ?_⟩
    rw [map_div₀, hP.const, hb]
    exact div_self_le_one _
  have hRatioLe : v (ψ / algebraMap AlgebraicNumbers3 F a) ≤ 1 := by
    rw [map_div₀, hP.const, ha]; exact div_self_le_one _
  have hInvRatioLe : v (algebraMap AlgebraicNumbers3 F a / ψ) ≤ 1 := by
    rw [map_div₀, hP.const, ha]; exact div_self_le_one _
  obtain ⟨v', t, hv', hfr, hS⟩ := hConst F s v g T {u, ψ / algebraMap AlgebraicNumbers3 F a, algebraMap AlgebraicNumbers3 F a / ψ} c hT
    (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption) hc hc1
  obtain ⟨a0, hS0Mem, hau⟩ := hS u (by simp)
  obtain ⟨a1, hA1Mem, hRatioVal⟩ := hS (ψ / algebraMap AlgebraicNumbers3 F a) (by simp)
  obtain ⟨a2, hA2Mem, hInvRatioVal⟩ := hS (algebraMap AlgebraicNumbers3 F a / ψ) (by simp)
  have h1 := valuation_le_one_of_sub_const_le hv' hc1.le hA1Mem hRatioVal
  have h2 := valuation_le_one_of_sub_const_le hv' hc1.le hA2Mem hInvRatioVal
  have hValProdOne : v' (ψ / algebraMap AlgebraicNumbers3 F a) * v' (algebraMap AlgebraicNumbers3 F a / ψ) = 1 := by
    rw [← map_mul, show ψ / algebraMap AlgebraicNumbers3 F a * (algebraMap AlgebraicNumbers3 F a / ψ) = 1 by
      field_simp [hAlgMapNe a haNe, hψ], map_one]
  have hψ' : v' ψ = v ψ := by
    have h3 := eq_one_of_mul_eq_one_of_le_one h1 h2 hValProdOne
    rw [map_div₀, hv'.const, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 haNe)] at h3
    rw [h3, ha]
  have hValLe6 : s.v (b * a0) ≤ r := by
    rw [map_mul, hb]
    exact (mul_le_of_le_one_right (by positivity) hS0Mem : v (f - 1) * s.v a0 ≤ v (f - 1)).trans hf
  have hunit : s.v (1 + b * a0) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left, map_one]
    rw [map_one]; exact hValLe6.trans_lt hr
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (1 + b * a0) s.prime.pos
  have hKNeZero : k ≠ 0 := by
    rintro rfl
    rw [zero_pow s.prime.ne_zero] at hk
    rw [← hk, map_zero] at hunit
    exact zero_ne_one hunit
  have hK0 : (1 + b * a0) ≠ 0 := by rw [← hk]; exact pow_ne_zero _ hKNeZero
  refine ⟨v', _, k, hv', hfr, ?_, hψ', hKNeZero, ?_⟩
  · have key := (hVal AlgebraicNumbers3 F g (fun i => (T i - algebraMap AlgebraicNumbers3 F (t i)) / algebraMap AlgebraicNumbers3 F c)).1 ψ T
      (Matrix.diagonal fun _ => algebraMap AlgebraicNumbers3 F c) (by
        intro i
        simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
        have hTi : T i = c • ((T i - algebraMap AlgebraicNumbers3 F (t i)) / algebraMap AlgebraicNumbers3 F c) + algebraMap AlgebraicNumbers3 F (t i) := by
          rw [Algebra.smul_def]; field_simp [hAlgMapNe c hc]; ring
        conv_lhs => rw [hTi]
        rw [map_add, Derivation.map_algebraMap, add_zero, Derivation.map_smul, algebraMap_smul])
    rw [key, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · have hf' : f = 1 + algebraMap AlgebraicNumbers3 F b * u := by linear_combination hwu
    have hPowEq : algebraMap AlgebraicNumbers3 F k ^ s.p = algebraMap AlgebraicNumbers3 F (1 + b * a0) := by rw [← map_pow, hk]
    have hK : algebraMap AlgebraicNumbers3 F (1 + b * a0) ≠ 0 := hAlgMapNe _ hK0
    have : f / algebraMap AlgebraicNumbers3 F k ^ s.p - 1 =
        algebraMap AlgebraicNumbers3 F b * (u - algebraMap AlgebraicNumbers3 F a0) / algebraMap AlgebraicNumbers3 F (1 + b * a0) := by
      rw [hPowEq, hf']
      rw [map_add, map_one, map_mul] at hK ⊢
      field_simp
      ring
    rw [this, map_div₀, map_mul, hv'.const, hv'.const,   hunit, div_one, hb]
    exact mul_le_mul' hf hau

end ArithmeticCore.AbelianHeights2.Dual.Lift
