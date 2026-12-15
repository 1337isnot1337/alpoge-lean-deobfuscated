/- Reading edition
Finds a rational nonnegative real strictly between two given reals, proves a weighted sum
inequality under budget constraints, and derives a conclusion from approximate distances
and model existence.
-/

module
public import P.CoordinateModels.L.LatticeConstraintDistanceBounds

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.CoordinateModels
open EffectiveMixedShimuraModelForm

private theorem exists_rat_nnreal_between {x y : ℝ} (h0 : 0 ≤ x) (h : x < y) :
    ∃ t : ℝ≥0, x < t ∧ (t : ℝ) < y ∧ ∃ q : ℚ, (t : ℝ) = q := by
  obtain ⟨q, hxq, hqLt⟩ := exists_rat_btwn h
  exact ⟨⟨q, h0.trans hxq.le⟩, hxq, hqLt, q, rfl⟩

private theorem lt_weighted_sum_of_growth_bounds {ι : Type} [Fintype ι] {d e g : ι → ℝ} {T Λ C δ ρ α alpha exponent9 γ : ℝ} (hd : ∀ f, 0 ≤ d f)
    (he : ∀ f, 0 ≤ e f) (hg : ∀ f, T * ((e f - 1) * Λ - C * e f) ≤ g f) (hT : 0 < T) (hδ : 0 < δ)
    (h₁ : ∑ f, d f * e f ≤ 3 / 2) (h₂ : 1 / 2 + α + δ / 2 - 3 * ρ ≤ ∑ f, d f * (e f - 1)) (hρ : ρ ≤ δ / 20)
    (ha : alpha < α + ρ) (hb : exponent9 < 1 / 2 + ρ) (hΛ : (1 + 3 * |C|) * 4 / δ ≤ Λ) (hγ : γ ≤ T * ((alpha + exponent9) * Λ + C)) :
    γ < ∑ f, d f * g f := by
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hLambdaDelta : (1 + 3 * |C|) * 4 ≤ Λ * δ := by rwa [div_le_iff₀ hδ] at hΛ
  set S := ∑ f, d f * e f
  set E := ∑ f, d f * (e f - 1)
  have hS : C * S ≤ |C| * (3 / 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Finset.sum_nonneg fun f _ => mul_nonneg (hd f) (he f))).trans
      (mul_le_mul_of_nonneg_left h₁ (abs_nonneg C))
  have hE := mul_le_mul_of_nonneg_left h₂ hLambdaPos.le
  have hMulLe := mul_le_mul_of_nonneg_left hρ hLambdaPos.le
  have hτ : (alpha + exponent9) * Λ < (α + ρ + (1 / 2 + ρ)) * Λ := mul_lt_mul_of_pos_right (by linarith) hLambdaPos
  have key : (alpha + exponent9) * Λ + C < Λ * E - C * S := by linarith [le_abs_self C, abs_nonneg C]
  have sum : T * (Λ * E - C * S) = ∑ f, d f * (T * ((e f - 1) * Λ - C * e f)) := by
    simp only [S, E, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  calc γ ≤ T * ((alpha + exponent9) * Λ + C) := hγ
    _ < T * (Λ * E - C * S) := mul_lt_mul_of_pos_left key hT
    _ = _ := sum
    _ ≤ ∑ f, d f * g f := Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (hg f) (hd f)

theorem abc_conjecture_of_auxiliary_hypotheses {X : ExponentVector} {D : ExpressionDistance} (hA : HasUniformConstants D) (hD : ApproximatesDistance X D) (hL : ModelsExist X) : AbcWithArbitraryConstant := by
  by_contra hNonzero
  obtain ⟨R₀, δ, a, b, c, hδ, h₀⟩ := exists_error_subspace_of_not_abc hNonzero
  obtain ⟨C, hC⟩ := hA
  obtain ⟨r₀, hr₀⟩ := exists_nat_ge (20 / δ)
  have hr0Pos : (0 : ℝ) < r₀ := (by positivity : (0 : ℝ) < 20 / δ).trans_le hr₀
  have hr1 : 1 ≤ r₀ :=
    Nat.one_le_cast.1 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by exact_mod_cast hr0Pos.ne'))
  set ρ : ℝ := 1 / r₀
  have hRhoPos : 0 < ρ := by positivity
  have hρ : ρ ≤ δ / 20 := by
    rw [div_le_iff₀ hδ] at hr₀
    rw [div_le_div_iff₀ hr0Pos (by norm_num)]
    linarith
  have hlc : ∀ {u : ℕ → ℕ}, (∀ i, u i ≤ c i) → (∀ i, 0 < u i) → _ := fun hu hu0 =>
    h₀.depth_bounds_of_le_c (u := _) fun i => ⟨hu0 i, hu i⟩
  have hpos : ∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i := fun i =>
    ⟨(h₀.pos i).1, (h₀.pos i).1.trans (h₀.pos i).2, h₀.add i ▸ by have := (h₀.pos i).1; omega⟩
  have hac : ∀ i, a i ≤ c i := fun i => h₀.add i ▸ Nat.le_add_right _ _
  have hbc : ∀ i, b i ≤ c i := fun i => h₀.add i ▸ Nat.le_add_left _ _
  obtain ⟨-, hα0, hα, -⟩ := hlc hac fun i => (hpos i).1
  set α := (Place2.fin a).depth R₀
  obtain ⟨alpha, hAlphaPos, hAlphaAux7, hAlphaSpec, hqa⟩ := exists_rat_nnreal_between hα0
    (lt_min (by linarith : α < α + ρ) (by linarith : α < 3 / 5))
  obtain ⟨exponent9, hBetaPos, hBetaAux16, hBetaSpec, hqb⟩ := exists_rat_nnreal_between (by norm_num)
    (lt_min (by linarith : (1 / 2 : ℝ) < 1 / 2 + ρ) (by norm_num : (1 / 2 : ℝ) < 3 / 5))
  have hAlphaLe : alpha ≤ 3 / 5 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [min_le_right (α + ρ) (3 / 5)]
  have hBetaLe8 : exponent9 ≤ 3 / 5 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith [min_le_right (1 / 2 + ρ) (3 / 5)]
  have hBetaGt : 1 / 2 < exponent9 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    exact hBetaPos
  obtain ⟨k, T, Λ, N₀, P₀, hr, hka, hk2, hn, hT, hΛ, hθ, hph, hg, hGamma, hGammaAux11, hGammaBound, hGammaEstimate2, hF⟩ :=
    hC r₀ ((1 + 3 * |C|) * 4 / δ) alpha exponent9 hr1 hAlphaLe hBetaGt.le hBetaLe8
  subst hr hka hk2
  have hk : k.ValidParams := ⟨hθ,
    ⟨(NNReal.coe_pos.1 (hα0.trans_lt hAlphaPos)),
      hAlphaLe.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)⟩,
    ⟨hBetaGt, hBetaLe8.trans (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)⟩, hGamma, hGammaBound, hGammaEstimate2⟩
  let R := withDimension R₀ k.n
  have h : errorSubspace R δ a b c := ⟨h₀.1, h₀.2, h₀.3, h₀.4, h₀.5⟩
  have ha : (Place2.fin a).depth R < k.alpha := hAlphaPos
  obtain ⟨F, hF2, hFSpec⟩ := h.exists_power_factorization hr1
  have hτ : ∀ l, 0 < k.τ l ∧ k.τ l < 2 ∧ ∃ q : ℚ, (k.τ l : ℝ) = q := by
    have two : (3 / 5 : ℝ≥0) < 2 := by rw [← NNReal.coe_lt_coe]; push_cast; norm_num
    have hA : 0 < k.alpha ∧ k.alpha < 2 ∧ ∃ q : ℚ, (k.alpha : ℝ) = q := ⟨hk.alpha.1, hAlphaLe.trans_lt two, hAlphaSpec, hqa⟩
    have hB : 0 < k.exponent9 ∧ k.exponent9 < 2 ∧ ∃ q : ℚ, (k.exponent9 : ℝ) = q :=
      ⟨lt_trans (by norm_num) hBetaGt, hBetaLe8.trans_lt two, hBetaSpec, hqb⟩
    have h1 : (0 : ℝ≥0) < 1 ∧ (1 : ℝ≥0) < 2 ∧ ∃ q : ℚ, ((1 : ℝ≥0) : ℝ) = q := ⟨one_pos, one_lt_two, 1, by simp⟩
    have h32 : (0 : ℝ≥0) < 3 / 2 ∧ (3 / 2 : ℝ≥0) < 2 ∧ ∃ q : ℚ, ((3 / 2 : ℝ≥0) : ℝ) = q :=
      ⟨by positivity, by rw [← NNReal.coe_lt_coe]; push_cast; norm_num, 3 / 2, by push_cast; rfl⟩
    intro l
    fin_cases l
    exacts [hA, hB, hA, hB, h1, h1, h32]
  obtain ⟨W⟩ := hL R k.τ hn hτ
  have hγ : k.γ₁ < ∑ f, (Place2.fin (F.u f)).depth R * k.g (F.e f) :=
    lt_weighted_sum_of_growth_bounds (e := fun f => (F.e f : ℝ)) (fun f => (F.ok f).2.le) (fun f => Nat.cast_nonneg _)
      (fun f => hg _ (F.he f).1 (F.he f).2) hT hδ hF2 (by rw [mul_one_div]; exact hFSpec) hρ
      (lt_min_iff.1 hAlphaAux7).1 (lt_min_iff.1 hBetaAux16).1 hΛ hGammaAux11
  obtain ⟨C₁, hC1Pos, hC₁⟩ := exists_rel_bound_first_stage h hk ha F hn W hγ
  obtain ⟨C₂, hC2Pos, hC₂⟩ := exists_rel_bound_final_of_first h hk ha F hn W hC1Pos
  set η := k.twistedBlock / (2 * (1 + C₂))
  have hη : 0 < η := by positivity
  have h0 : IsAdmissibleExtension R k.τ 0 := by
    convert admissible_of_int_coords R (fun l => (hτ l).1) 0 using 1
  obtain ⟨s, hs⟩ := W.approx hD hn h0 _ (every_atom_within_bounds_and_admissible h hk ha F) hη
  have hN : 0 < s.N := div_pos s.ε_pos s.A_pos
  have hProdBound : ∀ {u : ℕ → ℕ}, (∀ i, u i ≤ c i) → (∀ i, 0 < u i) →
      ∀ᶠ p in R.indexedPrimeFilter, ¬ (p.2 : ℕ) ∣ u p.1 :=
    fun hu hu0 => (R.eventually_primes_not_dvd _ (h.depth_bounds_of_le_c fun i => ⟨hu0 i, hu i⟩).1
      (.of_forall fun i => by simp [constantLift, (hu0 i).ne'])).mono
        fun p hp hd => hp (Int.natCast_dvd_natCast.2 hd)
  obtain ⟨p, hp, hpLarge, hpGe, hb, hc⟩ := (hs.and <| ((W.hundred_le_lam.const_mul_atTop hN).eventually_ge_atTop
    (max N₀ (max P₀ 1))).and <| (W.small s.N).and <| (hProdBound hbc fun i => (hpos i).2.1).and
    (hProdBound (fun _ => le_rfl) fun i => (hpos i).2.2)).exists
  have : Fact (p.2 : ℕ).Prime := ⟨p.2.2⟩
  set N := s.N * W.σ p
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) ((le_max_right _ _).trans hpLarge)
  have hNLeP : N ≤ (p.2 : ℕ) := le_trans (by nlinarith [pow_le_pow_left₀ zero_le_one hN1 2]) hpGe
  have hFp : k.DistanceBounds D p.2 N :=
    hF p.2 N (((le_max_left _ _).trans ((le_max_right _ _).trans hpLarge)).trans hNLeP)
      ((le_max_left _ _).trans hpLarge) hpGe
  obtain ⟨ℓ, hℓ, hq⟩ := hp
  have hr : 0 ≤ η * ℓ := by positivity
  have hRelBound : ∀ q ∈ k.auxiliaryConstraintPairs F, ValuedLattice.rel (W.ev s q.1) (W.ev s q.2) ≤ η * ℓ := fun q hq' => by
    have := hq q (List.mem_cons_of_mem _ hq')
    rw [distance_zero_on_inputs h hk F hFp p.1 q hq', mul_zero, sub_zero] at this
    exact (le_abs_self _).trans this
  have hlast := hC₂ s _ hr hRelBound (hC₁ s _ hr hRelBound)
  have hEst := threshold_le_distance_of_coprime h hFp p.1 hb hc
  have := (abs_le.1 (hq _ List.mem_cons_self)).1
  have hEtaEq4 : 2 * (1 + C₂) * η = k.twistedBlock := mul_div_cancel₀ _ (by positivity)
  have hEtaMulPos : 0 < η * ℓ := by positivity
  linarith [mul_le_mul_of_nonneg_left hEst hℓ.le, congrArg (· * ℓ) hEtaEq4, mul_nonneg hC2Pos hEtaMulPos.le]

end AuxiliaryTheory.CoordinateModels
