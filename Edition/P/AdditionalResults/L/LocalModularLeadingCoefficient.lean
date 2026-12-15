/- Reading edition
Establishes local integrality of a normalized modular leading coefficient after division
by factors measuring congruences with nearby vanishing points.
-/

module
public import P.AdditionalResults.L.LocalDivisibilityOnLatticeFrames

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Real Filter Topology Polynomial Asymptotics
open scoped MatrixGroups Classical

namespace LargeGaloisImages.A
noncomputable section

theorem eq_one_or_neg_one_of_sign {p : ℕ} [Fact p.Prime] (M : ModMatrix p) (h : ∀ a, a ≠ 0 → M *ᵥ a = a ∨ M *ᵥ a = -a) : M = 1 ∨ M = -1 := by
  have a := h ![1, 0] (by simp)
  have b := h ![0, 1] (by simp)
  have c := h ![1, 1] (by simp)
  simp only [← Matrix.ext_iff, funext_iff, Fin.forall_fin_two, mulVec, dotProduct, Fin.sum_univ_two] at a b c ⊢
  simp at a b c ⊢
  grind

theorem hecke_reduction_lift : Loc := by
  intro O p A _ f _ h6 hf P s m δ μ ρ hProductNonneg2 Ps cm inj hs lim
  have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  obtain ⟨alpha_add_three_le_two_pow_I_two, one_le_second_constant, -⟩ := inverses_mem_of_six_level_inv_mem h6
  have hProd5 : ∀ Q ∈ insert P s, CongruentModPlace O p Q P := Finset.forall_mem_insert .. |>.2
    ⟨⟨by simp, by simp, by simp⟩, fun Q q => (hs Q q).1⟩
  have hInitialBound4 : ∀ Q ∈ insert P s, Q.c₄ ∈ O := fun Q q => mem_of_sub_mem_nonunits hProductNonneg2 (hProd5 Q q).1
  have v6 : ∀ Q ∈ insert P s, Q.c₆ ∈ O := fun Q q => eval_mem_of_generators_mem (θ := 0) c6_mem_generated_ring (hInitialBound4 Q q) (zero_mem _)
  have PT := Finset.mem_insert_self P s
  obtain ⟨u, u0, hu⟩ := exists_unit_combination (O := O) (κ := {a : Fin 2 → ZMod p // a ≠ 0})
    (ι := {e : (Fin 2 → ZMod p) → Fin 2 → ZMod p // (∀ a, a ≠ 0 → e a ≠ 0) ∧ ∃ a, a ≠ 0 ∧ e a ≠ a ∧ e a ≠ -a})
    (fun e a => P.x p (e.1 a) - P.x p a) (fun e a => sub_mem (thetaVar2 h6 hProductNonneg2 (e.2.1 a a.2)) (thetaVar2 h6 hProductNonneg2 a.2))
    fun e => let ⟨a, h, k⟩ := e.2.2; ⟨⟨a, h⟩, torsion_x_sub_not_mem_nonunits h6 hProductNonneg2 (e.2.1 a h) h k.1 k.2⟩
  let Φ : SL(2, ℤ) → (SixthRootPoint → ℂ) × (SixthRootPoint → ℂ) := fun g => (fun R => ∑ a, u a * R.x p (inverseTorsionAction g a.1), fun R => f (g • R.τ))
  have hΦ : ∀ g g', inverseTorsionAction (N := p) g = inverseTorsionAction g' → Φ g = Φ g' := fun g g' e => by
    refine Prod.ext (by simp only [Φ, e]) (funext fun R => ?_)
    have := (hf (g' * g⁻¹)⁻¹).1 (Matrix.ext_iff_mulVec.2 fun a => by
      rw [one_mulVec]
      exact (inverse_torsion_action_mul g' g⁻¹ a).trans (by rw [← e, ← inverse_torsion_action_mul, mul_inv_cancel, inverse_torsion_action_one])) (g' • R.τ)
    simpa [smul_smul, Φ] using this
  have ac : ∀ g k, (Φ g).map (· ∘ act2 k) (· ∘ act2 k) = Φ (g * k) := fun g k =>
    Prod.ext (funext fun R => by simp only [Φ, Prod.map, Function.comp, x_modular_action, inverse_torsion_action_mul])
      (funext fun R => congrArg f (smul_smul g k R.τ))
  obtain ⟨S, s1, s2⟩ := exists_finite_orbit_factor Φ hΦ (fun k x => x.map (· ∘ act2 k) (· ∘ act2 k)) ac
  have neg : Φ (-1) = Φ 1 := by
    have : act2 (-1) = id := funext fun R => by
      cases R
      simp only [act2, ModularGroup.SL_neg_smul, one_smul]
      simp [recursiveStep.automorphyFactor]
    simpa [this] using (ac 1 (-1)).symm
  have hom : ∀ g, Hom O p 1 (Φ g).1 := fun g => by
    convert Hom.sum2 (s := Finset.univ) fun a _ =>
      Hom.mul (k := 0) ⟨_, constant_mem_expansion_ring (u0 a), (mul_one _).symm⟩ (hom_torsion_x h6 (inverse_torsion_action_ne_zero g a.2)) using 1
    funext R; simp [Φ]
  obtain ⟨⟨n, R, r1, r2⟩, pr⟩ := orbit_polynomial_and_interpolation (O := O) (N := p) s2 Prod.fst
    (fun x h => let ⟨g, e⟩ := (s1 x).1 h; e ▸ hom g) (fun _ _ _ => rfl) ((s1 _).2 ⟨1, rfl⟩)
  obtain ⟨F, f1, f2⟩ := pr Prod.snd (fun x h => by
    obtain ⟨g, rfl⟩ := (s1 x).1 h
    obtain ⟨β, a, b⟩ := (hf g).2
    exact mem_of_integral_fourier_expansion b a) fun _ _ _ => rfl
  obtain ⟨D, d1, d2⟩ := pr (fun _ => 1) (fun _ _ => one_mem _) fun _ _ _ => rfl
  have exists_valuation_lt_one : ∀ Q ∈ insert P s, ∀ g, (Φ g).1 Q ∈ O := fun Q q g =>
    sum_mem fun a _ => mul_mem (u0 a) (thetaVar2 h6 (hInitialBound4 Q q) (inverse_torsion_action_ne_zero g a.2))
  have un : ∀ Q ∈ insert P s, ∏ x ∈ S.erase (Φ 1), (-(Φ 1).1 P + x.1 Q) ∉ O.nonunits := fun Q q => by
    refine Finset.prod_induction _ (· ∉ O.nonunits) (fun _ _ => mul_not_mem_nonunits2) one_not_mem_nonunits fun x h => ?_
    obtain ⟨ne, h⟩ := Finset.mem_erase.1 h
    obtain ⟨g, rfl⟩ := (s1 x).1 h
    refine not_mem_nonunits_of_sub (hu ⟨inverseTorsionAction g, fun a => inverse_torsion_action_ne_zero g, not_not.1 fun k => ne ?_⟩) ?_
    · rcases eq_one_or_neg_one_of_sign (reduceMod p (g⁻¹).1) fun a h => not_not.1 fun e => k ⟨a, h, not_or.1 e⟩ with e | e
      · exact hΦ _ _ (funext fun a => by rw [inverse_torsion_action_one, inverseTorsionAction, e, one_mulVec])
      · refine (hΦ _ _ (funext fun a => ?_)).trans neg
        rw [inverseTorsionAction, inverseTorsionAction, e]; congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp [reduceMod]
    · convert sum_mem fun a (_ : a ∈ Finset.univ) => mul_mem_nonunits2 (u0 a) ((hProd5 Q q).2.2 _ (inverse_torsion_action_ne_zero g a.2)) using 1
      simp only [Φ, inverse_torsion_action_one, mul_sub, Finset.sum_sub_distrib]; ring
  have height_bound_of_offdiag := fun F h Q => generated_tendsto_chart (F := F) (hom 1) h Q
  have shiftedTeich := fun Q q => exists_valuation_lt_one Q q 1
  have weightedDirectionalDerivative : ∀ R, NonzeroInvariants R → F R = f R.τ * D R := fun R r => by rw [f2 R r, d2 R r]; simp [Φ]
  have hRelation3 := fun Q q => nonexceptional_of_nonCM (cm Q q)
  have PairsIntegrally : D P ∉ O.nonunits := by rw [d2 P (hRelation3 P PT), Pi.one_apply, one_mul]; exact un P PT
  set θ := (Φ 1).1
  let hFirstTerm : SixthRootPoint → SixthRootPoint → ℂ := fun Q => SixthRootPoint.c₄ ^ 2 + SixthRootPoint.c₄ * (fun _ => Q.c₄) + fun _ => Q.c₄ ^ 2
  let hLeMulL : SixthRootPoint → SixthRootPoint → ℂ := fun Q => SixthRootPoint.c₆ + fun _ => Q.c₆
  have hMul2 : ∀ Q ∈ insert P s, hFirstTerm Q ∈ invariantSubring2 O θ := fun Q q =>
    add_mem (add_mem (pow_mem c4_mem_generated_ring 2) (mul_mem c4_mem_generated_ring (constant_mem_generated_ring (hInitialBound4 Q q)))) (constant_mem_generated_ring (pow_mem (hInitialBound4 Q q) 2))
  have hKeyAux : ∀ Q ∈ insert P s, hLeMulL Q ∈ invariantSubring2 O θ := fun Q q => add_mem c6_mem_generated_ring (constant_mem_generated_ring (v6 Q q))
  have hEstimate12 : ∀ Q R : SixthRootPoint, modularJ R.τ - modularJ Q.τ = (R.c₄ - Q.c₄) * hFirstTerm Q R := fun Q R => by simp [j_eq_c4_cube, hFirstTerm]; ring
  have hSix2 : ∀ Q R : SixthRootPoint, modularJ R.τ - modularJ Q.τ = (R.c₆ - Q.c₆) * hLeMulL Q R := fun Q R => by
    simp only [hLeMulL, Pi.add_apply]; linear_combination j_sub_1728_eq_c6_sq R - j_sub_1728_eq_c6_sq Q
  have hLeMul3 : (2 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff_or, alpha_add_three_le_two_pow_I_two]
  have hLeU : (3 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff_or, one_le_second_constant]
  obtain ⟨c, κ, ν, c1, c2, finiteness_branch_of_auxiliary_results, slotLabels, widthFactor, hPowerLower2, hLowerBound6, hC8Le⟩ : ∃ (c : SixthRootPoint → ℂ) (κ : SixthRootPoint → SixthRootPoint → ℂ) (ν : ℂ), c ∈ invariantSubring2 O θ ∧
      (∀ Q ∈ insert P s, κ Q ∈ invariantSubring2 O θ) ∧ (∀ Q R : SixthRootPoint, modularJ R.τ - modularJ Q.τ = (c R - c Q) * κ Q R) ∧
      (∀ Q ∈ insert P s, (DivisibleNear O θ c P Q fun R => R.c₄ - Q.c₄) ∧ DivisibleNear O θ c P Q fun R => R.c₆ - Q.c₆) ∧
      Set.InjOn c (insert P s : Finset SixthRootPoint) ∧ ν ∈ O ∧ modularJ P.τ * (modularJ P.τ - 1728) = κ P P * ν ∧
      ∀ Q ∈ s, (c Q - c P) / δ Q ∈ O := by
    by_cases h : P.c₄ ∈ O.nonunits
    · have b : P.c₆ ∉ O.nonunits := fun b => mul_not_mem_nonunits2 (mul_not_mem_nonunits2 (mul_not_mem_nonunits2 hLeMul3 hLeMul3) hLeU) (mul_not_mem_nonunits2 (mul_not_mem_nonunits2 (mul_not_mem_nonunits2 hLeMul3 hLeMul3) hLeU) (mul_not_mem_nonunits2 (mul_not_mem_nonunits2 hLeMul3 hLeMul3) hLeU)) (by
        convert sub_mem (mul_mem_nonunits2 (pow_mem hProductNonneg2 2) h) (mul_mem_nonunits2 (v6 P PT) b) using 1
        linear_combination j_eq_c4_cube P - j_sub_1728_eq_c6_sq P)
      have k : ∀ Q ∈ insert P s, ∀ R ∈ insert P s, hLeMulL Q R ∉ O.nonunits := fun Q q R r => not_mem_nonunits_of_sub (mul_not_mem_nonunits2 hLeMul3 b) (by
        convert add_mem (hProd5 Q q).2.1 (hProd5 R r).2.1 using 1; simp only [hLeMulL, Pi.add_apply]; ring)
      refine ⟨_, hFirstTerm, P.c₄ * P.c₆ ^ 2 * 3⁻¹, c4_mem_generated_ring, hMul2, hEstimate12, fun Q q => ⟨⟨1, one_mem _, 1, one_mem _, one_not_mem_nonunits, by simp⟩,
        _, hKeyAux Q q, _, hMul2 Q q, k Q q P PT, fun R _ => by rw [← hEstimate12, hSix2, mul_comm]⟩, fun Q q R r e => inj q r (Prod.ext e ?_),
        mul_mem (mul_mem hProductNonneg2 (pow_mem (v6 P PT) 2)) one_le_second_constant, by rw [j_sub_1728_eq_c6_sq, j_eq_c4_cube]; simp [hFirstTerm]; ring, fun Q q => (hs Q q).2.2.2.1⟩
      have := (hSix2 R Q).symm.trans (hEstimate12 R Q)
      rw [e, sub_self, zero_mul] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (ne_zero_and_inv_mem_of_not_nonunit2 (k R r Q q)).1)
    · have k : ∀ Q ∈ insert P s, ∀ R ∈ insert P s, hFirstTerm Q R ∉ O.nonunits := fun Q q R r => not_mem_nonunits_of_sub (mul_not_mem_nonunits2 hLeU (mul_not_mem_nonunits2 h h)) (by
        convert add_mem (mul_mem_nonunits2 (add_mem (add_mem (hInitialBound4 Q q) (hInitialBound4 R r)) hProductNonneg2) (hProd5 Q q).1)
          (mul_mem_nonunits2 (add_mem (add_mem (hInitialBound4 R r) hProductNonneg2) hProductNonneg2) (hProd5 R r).1) using 1
        simp only [hFirstTerm, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring)
      refine ⟨_, hLeMulL, P.c₄ ^ 3 * P.c₆ * 2⁻¹, c6_mem_generated_ring, hKeyAux, hSix2, fun Q q => ⟨⟨_, hMul2 Q q, _, hKeyAux Q q, k Q q P PT,
        fun R _ => by rw [← hSix2, hEstimate12, mul_comm]⟩, 1, one_mem _, 1, one_mem _, one_not_mem_nonunits, by simp⟩,
        fun Q q R r e => inj q r (Prod.ext ?_ e), mul_mem (mul_mem (pow_mem hProductNonneg2 3) (v6 P PT)) alpha_add_three_le_two_pow_I_two,
        by rw [j_sub_1728_eq_c6_sq, j_eq_c4_cube]; simp [hLeMulL]; ring, fun Q q => (hs Q q).2.2.2.2⟩
      have := (hEstimate12 R Q).symm.trans (hSix2 R Q)
      rw [e, sub_self, zero_mul] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (ne_zero_and_inv_mem_of_not_nonunit2 (k R r Q q)).1)
  have coordForm := (hf 1).2.choose_spec.2.1
  simp only [one_smul] at coordForm
  have ev : ∀ Q ∈ insert P s, ∀ᶠ R in map (transport5 Q) (𝓝[≠] Q.τ), NonzeroInvariants R ∧ modularJ R.τ ≠ modularJ Q.τ := fun Q q =>
    (((height_bound_of_offdiag _ c4_mem_generated_ring Q).eventually_ne (hRelation3 Q q).1).and ((height_bound_of_offdiag _ c6_mem_generated_ring Q).eventually_ne (hRelation3 Q q).2)).and (j_ne_and_isBigO_of_order coordForm (hRelation3 Q q)).1
  have nb : ∀ Q : SixthRootPoint, (map (transport5 Q) (𝓝[≠] Q.τ)).NeBot := fun Q => inferInstance
  replace lim : Tendsto (fun R : SixthRootPoint => f R.τ / (modularJ R.τ - modularJ P.τ) ^ μ) (map (transport5 P) (𝓝[≠] P.τ)) (𝓝 ρ) := lim
  obtain ⟨G, g1, H, g2, hComp10, hComp11⟩ := exists_product_factorization (P := P) (insert P s) _ nb c1 height_bound_of_offdiag
    (fun Q q => (ev Q q).mono fun R r => ⟨r.1, fun e => r.2 (sub_eq_zero.1 (by rw [finiteness_branch_of_auxiliary_results, e, sub_self, zero_mul]))⟩) widthFactor
    (fun Q q F => difference_divisible_of_generators le_rfl (hInitialBound4 Q q) (shiftedTeich Q q) (slotLabels Q q).1 (slotLabels Q q).2 (by
      have a : ∀ n, DivisibleNear O θ c P Q fun Z => ∑ i ∈ Finset.range n, (R i Z - R i Q) * (-θ Z) ^ i := fun n => by
        induction n with
        | zero => exact coordWeight_zero (by simp)
        | succ n ih =>
          exact ih.of_linear_combination (difference_divisible_of_generators base_ring_le_generated_ring (hInitialBound4 Q q) (shiftedTeich Q q) (slotLabels Q q).1 (slotLabels Q q).2 (coordWeight_zero (by simp)) (r1 n))
            (one_mem _) (pow_mem (neg_mem theta_mem_generated_ring) n) (one_mem _) one_not_mem_nonunits fun Z _ => by simp [Finset.sum_range_succ, mul_comm]
      refine (a n).of_linear_combination (a n) (one_mem _) (zero_mem _) (G := ∏ x ∈ S.erase (Φ 1), (-θ + fun _ => x.1 Q))
        (prod_mem fun x h => add_mem (neg_mem theta_mem_generated_ring) (constant_mem_generated_ring (by
          obtain ⟨g, rfl⟩ := (s1 x).1 (Finset.mem_of_mem_erase h); exact exists_valuation_lt_one Q q g)))
        (by simpa using un Q q) fun Z z => ?_
      have b1 := r2 Z z (-θ Z)
      have b2 := r2 Q (hRelation3 Q q) (-θ Z)
      rw [← Finset.mul_prod_erase _ _ ((s1 _).2 ⟨1, rfl⟩)] at b1 b2
      simp only [sub_mul, Finset.sum_sub_distrib, ← b1, ← b2, Finset.prod_apply, Pi.add_apply, Pi.neg_apply,
        Pi.one_apply, Pi.zero_apply]
      ring)) _ (fun Q => if Q = P then μ else m Q) rfl F f1 fun Q q => by
      have a : (fun R : SixthRootPoint => f R.τ) =O[map (transport5 Q) (𝓝[≠] Q.τ)]
          fun R => (modularJ R.τ - modularJ Q.τ) ^ (if Q = P then μ else m Q) := by
        split_ifs with e
        · subst e
          refine ((lim.isBigO_one ℂ).mul (isBigO_refl (fun R : SixthRootPoint => (modularJ R.τ - modularJ Q.τ) ^ μ) _)).congr'
            ((ev Q q).mono fun R r => div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.2 r.2))) (by simp)
        · exact isBigO_map.2 ((j_ne_and_isBigO_of_order coordForm (hRelation3 Q q)).2 _ (hs Q ((Finset.mem_insert.1 q).resolve_left e)).2.1)
      simp only [finiteness_branch_of_auxiliary_results Q] at a
      refine ((a.trans (((isBigO_refl _ _).mul ((height_bound_of_offdiag _ (c2 Q q) Q).isBigO_one ℂ)).pow _)).mul
        ((height_bound_of_offdiag _ d1 Q).isBigO_one ℂ)).congr' ((ev Q q).mono fun R r => (weightedDirectionalDerivative R r.1).symm) (by simp)
  have scaleChain : ∀ Q ∈ s, (if Q = P then μ else m Q) = m Q := fun Q q => if_neg fun e : Q = P => Ps (e ▸ q)
  have fin : G P * D P * κ P P ^ μ * ρ = (∏ Q ∈ s, (c P - c Q) ^ m Q) * H P := by
    refine tendsto_nhds_unique ((((height_bound_of_offdiag _ g1 P).mul (height_bound_of_offdiag _ d1 P)).mul ((height_bound_of_offdiag _ (c2 P PT) P).pow μ)).mul lim)
      (((tendsto_finsetProd s fun Q _ => ((height_bound_of_offdiag _ c1 P).sub_const (c Q)).pow (m Q)).mul (height_bound_of_offdiag _ g2 P)).congr' ?_)
    filter_upwards [ev P PT] with R r
    have a := hComp11 R r.1
    rw [Finset.prod_insert Ps, if_pos rfl, Finset.prod_congr rfl fun Q q => by rw [scaleChain Q q], weightedDirectionalDerivative R r.1] at a
    rw [← mul_div_assoc, eq_div_iff (pow_ne_zero _ (sub_ne_zero.2 r.2)), finiteness_branch_of_auxiliary_results, mul_pow]
    linear_combination -κ P R ^ μ * a
  obtain ⟨n0, i0⟩ := ne_zero_and_inv_mem_of_not_nonunit2 (mul_not_mem_nonunits2 hComp10 PairsIntegrally)
  convert mul_mem (mul_mem (mul_mem (pow_mem hPowerLower2 μ) (eval_mem_of_generators_mem g2 hProductNonneg2 (shiftedTeich P PT))) i0)
    (prod_mem fun Q q => pow_mem (neg_mem (hC8Le Q q)) (m Q)) using 1
  simp only [← neg_div, neg_sub, div_pow, Finset.prod_div_distrib, hLowerBound6, mul_pow, ← mul_div_assoc]
  congr 1
  refine mul_left_cancel₀ n0 ?_
  linear_combination ν ^ μ * fin - ν ^ μ * H P * (∏ Q ∈ s, (c P - c Q) ^ m Q) * mul_inv_cancel₀ n0
end
end LargeGaloisImages.A
