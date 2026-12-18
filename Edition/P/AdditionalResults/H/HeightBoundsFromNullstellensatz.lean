/- Reading edition
Uses Nullstellensatz power combinations to bound the maximal valuation of a point by that
of its image under a homogeneous map, yielding height bounds for points in the defined
set.
-/

import P.AdditionalResults.U.UltraproductZeroLociAndExtremalPoints
set_option autoImplicit false

namespace DerivationHeights.Homogeneous3
open MvPolynomial IntermediateField Filter BoundContext ArithmeticBackground ENNReal
noncomputable section
variable {σ : InfiniteDepthScaling}

theorem height_ne_top_of_mem_adjoin {S : Set σ.Q} (h : ∀ a ∈ S, σ.indicatorWeight ![1, a] ≠ ⊤) {a : σ.Q} (ha : a ∈ adjoin ℚ S) : σ.indicatorWeight ![1, a] ≠ ⊤ := by
  have k : ∀ {a b c g : σ.Q}, σ.indicatorWeight ![1, a] ≠ ⊤ → σ.indicatorWeight ![1, b] ≠ ⊤ → g ≠ 0 → (∀ O : ValuationSubring σ.Q,
      O.valuation g * max 1 (O.valuation c) ≤ max 1 (O.valuation a) * max 1 (O.valuation b)) → σ.indicatorWeight ![1, c] ≠ ⊤ :=
    fun p q hvMem e => ne_top_of_le_ne_top (add_ne_top.2 ⟨p, q⟩) (σ.ultraHeight_le_add_of_valuation_bound hvMem fun O _ => e O)
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap q => simpa only [map_ratCast, eq_ratCast] using (σ.small_algebraMap (q : Qbar)).2.2
  | add a b _ _ p q =>
    exact k p q one_ne_zero fun O => by
      rw [map_one, one_mul]
      exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) ((O.valuation.map_add a b).trans (max_le
        (le_mul_of_le_of_one_le (le_max_right _ _) (le_max_left _ _)) (le_mul_of_one_le_of_le (le_max_left _ _) (le_max_right _ _))))
  | inv a _ p =>
    rcases eq_or_ne a 0 with rfl | a0
    · rwa [_root_.inv_zero]
    exact k p p a0 fun O => by
      rw [mul_max, mul_one, map_inv₀, mul_inv_cancel₀ ((map_ne_zero _).2 a0), max_comm]
      exact le_mul_of_le_of_one_le (le_refl _) (le_max_left _ _)
  | mul a b _ _ p q =>
    exact k p q one_ne_zero fun O => by
      rw [map_one, one_mul, O.valuation.map_mul]
      exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) (mul_le_mul' (le_max_right _ _) (le_max_right _ _))
theorem height_ne_top_of_mem_field (D : TaggedIndex σ) {a : σ.Q} (ha : a ∈ D.E) : σ.indicatorWeight ![1, a] ≠ ⊤ := height_ne_top_of_mem_adjoin (by
  rintro _ ⟨p, rfl⟩
  exact ne_top_of_le_ne_top (D.one.trans_ne one_ne_top) (σ.ultraHeight_le_of_coords_subset
    (fun e => one_ne_zero (congrFun e 0)) (Fin.forall_fin_two.2 ⟨⟨(p.1, 0), (D.mem p.1).2.symm⟩, p, rfl⟩))) ha
theorem val_le_of_label_map {Ω ι : Type} [Field Ω] [Fintype ι] (O : ValuationSubring Ω) {G : MvPolynomial ι Ω} {t : ℕ} (h : G.IsHomogeneous t)
    (z : ι → Ω) (w : Ω) {d} (hd : ∀ α ∈ G.support, O.valuation (G.coeff α * w) ≤ d) :
    O.valuation (aeval z G * w) ≤ maxValuation2 O z ^ t * d := by
  rw [show aeval z G = eval z G from rfl, eval_eq', Finset.sum_mul]
  refine O.valuation.map_sum_le fun α a => ?_
  rw [mul_right_comm, mul_comm, map_mul, map_prod]
  refine mul_le_mul' ?_ (hd α a)
  have e : ∑ j, α j = t := (Finsupp.degree_eq_sum α).symm.trans (by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n))
  rw [← e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun j _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (InfiniteDepthScaling.valuation_le_sup_valuation O z j) _)
theorem maxValuation_pow_le_of_pow_combination {Ω τ : Type} [Field Ω] [Fintype τ] {M δ t : ℕ} {I : Ideal (FinSuccPolynomial M Ω)} {F : Fin (M + 1) → FinSuccPolynomial M Ω}
    {G : Fin (M + 1) → Fin (M + 1) → FinSuccPolynomial M Ω} (hG : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ I ∧ ∀ j, (G i j).IsHomogeneous t)
    (c : τ → Ω) (hc : ∀ i j, ∀ α ∈ (G i j).support, ∃ u, (G i j).coeff α = c u) {z : Fin (M + 1) → Ω} (z0 : z ≠ 0) (hIdealLe12 : I ≤ defectIdeal Ω z)
    (O : ValuationSubring Ω) : maxValuation2 O z ^ δ ≤ maxValuation2 O fun p : τ × Fin (M + 1) => c p.1 * map_mem2 F z p.2 := by
  obtain ⟨k, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (z i)
  obtain ⟨l, hzl⟩ := Function.ne_iff.1 z0
  have v0 : 0 < maxValuation2 O z := (zero_lt_iff.2 ((map_ne_zero _).2 hzl)).trans_le (InfiniteDepthScaling.valuation_le_sup_valuation O z l)
  have e1 : z k ^ (t + δ) = ∑ j, aeval z (G k j) * map_mem2 F z j := by
    have : aeval z _ = 0 := hIdealLe12 (hG k).1
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, map_mem2] using this
  refine le_of_mul_le_mul_left ?_ (pow_pos v0 t)
  rw [← pow_add, show maxValuation2 O z ^ (t + δ) = O.valuation (z k ^ (t + δ)) from (congrArg (· ^ _) e).trans (map_pow _ _ _).symm, e1]
  exact O.valuation.map_sum_le fun j _ => val_le_of_label_map O ((hG k).2 j) z _ fun α a => let ⟨u, hu⟩ := hc k j α a
    hu ▸ InfiniteDepthScaling.valuation_le_sup_valuation O (fun p : τ × Fin (M + 1) => c p.1 * map_mem2 F z p.2) (u, j)
theorem height_le_of_pow_combination (D : FrameReduction σ) {t : ℕ} {G : Fin (D.M + 1) → Fin (D.M + 1) → FinSuccPolynomial D.M σ.Q}
    (hG : ∀ i, X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t) {τ : Type} [Fintype τ] {c : τ → σ.Q}
    (c0 : c ≠ 0) (hc : ∀ i j, ∀ α ∈ (G i j).support, ∃ u, (G i j).coeff α = c u) {x} (hx : x ∈ D.P) : σ.indicatorWeight x ≤ σ.indicatorWeight c := by
  obtain ⟨z, z0, hIdealLe12, hz⟩ := exists_zero_maximizing_scale_invariant D hx (fun _ => algebraicTupleLogHeight) fun _ _ z => affineHeight_smul3 z
  obtain ⟨C, hC⟩ := σ.eventually_height_le_of_valuations z (fun p : τ × Fin (D.M + 1) => c p.1 * map_mem2 D.F z p.2) z0 D.δ 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one]
    exact maxValuation_pow_le_of_pow_combination hG c hc z0 hIdealLe12 O
  have := σ.mul_ultralimit_le_of_eventually_le_add (f := fun i => algebraicTupleLogHeight fun j => σ.rep (x j) i) (g := fun i => algebraicTupleLogHeight fun j => σ.rep (c j) i) (C := C)
    zero_le_one zero_le_one (by
      filter_upwards [hC, hz, eventually_all.2 fun p : τ × Fin (D.M + 1) => σ.represents_real_smul (c p.1) (map_mem2 D.F z p.2), σ.eventually_rep_ne_zero_of_ne_zero c0,
        σ.eventually_rep_ne_zero_of_ne_zero (mt (D.nd z hIdealLe12) z0)] with i h1 h2 h3 h4 h5
      rw [funext h3, affineHeight_mul_outer h4 h5, Nat.cast_one] at h1
      linarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ D.δ by exact_mod_cast D.two) (normalized_log_height_nonneg3 fun j => σ.rep (z j) i),
        h2.1, h2.2])
  rwa [ofReal_one, one_mul, one_mul] at this

theorem hb : ResidueBox := fun σ D => by
  obtain ⟨t, G, h⟩ := (boundedProjectorRealization_holds σ D.toFrameReduction).2.2 D.E D.coefficientDescent_holds
  exact ⟨_, σ.ultraHeight_ne_top_of_coords (fun u : Σ p : Fin (D.M + 1) × Fin (D.M + 1), (G p.1 p.2).support =>
    (G u.1.1 u.1.2).coeff u.2) fun u => height_ne_top_of_mem_field D (((h _).2 _).2 _), fun x => height_le_of_pow_combination D.toFrameReduction (fun i => ⟨(h i).1, fun j => ((h i).2 j).1⟩)
      (fun e => one_ne_zero (congrFun e none)) fun i j α a => ⟨some ⟨(i, j), α, a⟩, rfl⟩⟩

end
end DerivationHeights.Homogeneous3
