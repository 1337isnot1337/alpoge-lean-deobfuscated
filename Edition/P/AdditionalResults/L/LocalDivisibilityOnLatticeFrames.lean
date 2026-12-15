/- Reading edition
Extends divisibility from coordinate differences to generated functions and factors
products of local coordinate powers using vanishing estimates and continuity.
-/

module
public import P.AdditionalResults.T.TorsionCoordinateReductionAndOrbits

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Real Filter Topology Polynomial Asymptotics
open scoped MatrixGroups Classical

namespace LargeGaloisImages.A
noncomputable section
variable {O : ValuationSubring ℂ} {a b : ℂ} {θ c F G : SixthRootPoint → ℂ} {P Q : SixthRootPoint}

theorem mul_mem_nonunits2 (ha : a ∈ O) (hb : b ∈ O.nonunits) : a * b ∈ O.nonunits := by
  rw [O.mem_nonunits_iff] at hb ⊢
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans_lt hb
theorem mul_not_mem_nonunits2 (ha : a ∉ O.nonunits) (hb : b ∉ O.nonunits) : a * b ∉ O.nonunits := by
  rw [O.mem_nonunits_iff, not_lt] at ha hb ⊢
  rw [map_mul]; exact one_le_mul ha hb
theorem one_not_mem_nonunits : (1 : ℂ) ∉ O.nonunits := by simp [O.mem_nonunits_iff]
theorem ne_zero_and_inv_mem_of_not_nonunit2 (ha : a ∉ O.nonunits) : a ≠ 0 ∧ a⁻¹ ∈ O := by rwa [O.mem_nonunits_iff_or, not_or, not_not] at ha
theorem not_mem_nonunits_of_sub (ha : a ∉ O.nonunits) (hb : b - a ∈ O.nonunits) : b ∉ O.nonunits :=
  fun h => ha (by simpa using sub_mem h hb)
theorem mem_of_sub_mem_nonunits (ha : a ∈ O) (hb : b - a ∈ O.nonunits) : b ∈ O := by simpa using add_mem (O.nonunits_subset hb) ha

theorem exists_unit_combination {ι κ : Type} [Finite ι] [Fintype κ] (d : ι → κ → ℂ) (h1 : ∀ i a, d i a ∈ O)
    (h2 : ∀ i, ∃ a, d i a ∉ O.nonunits) : ∃ u : κ → ℂ, (∀ a, u a ∈ O) ∧ ∀ i, ∑ a, u a * d i a ∉ O.nonunits := by
  have hControl5 : ∀ x : O, IsLocalRing.residue O x = 0 ↔ (x : ℂ) ∈ O.nonunits := fun x =>
    (IsLocalRing.residue_eq_zero_iff x).trans O.coe_mem_nonunits_iff.symm
  have : Infinite (IsLocalRing.ResidueField O) := ⟨fun fin => by
    have := Fintype.ofFinite (IsLocalRing.ResidueField O)
    have l : 1 < Fintype.card (IsLocalRing.ResidueField O) := Fintype.one_lt_card
    have e := FiniteField.pow_card (K := IsLocalRing.ResidueField O)
    generalize Fintype.card (IsLocalRing.ResidueField O) = n at l e
    have dg : (X + C 1 : ℂ[X]).degree < n := by rw [degree_X_add_C]; exact_mod_cast l
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (X ^ n - (X + C 1) : ℂ[X]) (by
      rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]; exact_mod_cast (by omega))
    have m := root_mem_of_monic2 (O := O) (monic_X_pow_sub dg) (fun i => by
      simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_X, coeff_C]
      refine sub_mem ?_ (add_mem ?_ ?_) <;> split_ifs <;> simp) hz
    have q : (⟨z, m⟩ : O) ^ n = ⟨z, m⟩ + 1 := Subtype.ext (by simpa [sub_eq_zero] using hz)
    have := congrArg (IsLocalRing.residue O) q
    rw [map_pow, e, map_add, map_one] at this
    simp at this⟩
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i => Fintype.linearCombination (IsLocalRing.ResidueField O) fun a => IsLocalRing.residue O ⟨_, h1 i a⟩)
    fun i => let ⟨a, h⟩ := h2 i; ⟨Pi.single a 1, by simpa using mt (hControl5 ⟨_, h1 i a⟩).1 h⟩
  choose u hu using fun a => IsLocalRing.residue_surjective (x a)
  refine ⟨fun a => u a, fun a => (u a).2, fun i h => hx i ?_⟩
  have := (hControl5 (∑ a, u a * ⟨_, h1 i a⟩)).2 (by simpa using h)
  simpa [hu, Fintype.linearCombination_apply] using this

theorem eval_mem_of_generators_mem (h : F ∈ invariantSubring2 O θ) (h4 : P.c₄ ∈ O) (ht : θ P ∈ O) : F P ∈ O := by
  induction h using Subring.closure_induction with
  | mem F h =>
    rcases h with ⟨c, h, rfl⟩ | rfl | rfl | rfl
    exacts [h, h4, mem_of_pow_mem3 two_ne_zero (by rw [← j_sub_1728_eq_c6_sq, j_eq_c4_cube]; exact sub_mem (pow_mem h4 3) (ofNat_mem O 1728)), ht]
  | zero => exact zero_mem _
  | one => exact one_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | neg _ _ a => exact neg_mem a
  | mul _ _ _ _ a b => exact mul_mem a b

variable (O θ c P Q) in
def DivisibleNear (F : SixthRootPoint → ℂ) : Prop := ∃ G ∈ invariantSubring2 O θ, ∃ F' ∈ invariantSubring2 O θ, G P ∉ O.nonunits ∧ ∀ R, NonzeroInvariants R → G R * F R = (c R - c Q) * F' R
theorem DivisibleNear.of_linear_combination {F₁ F₂ A₁ A₂ : SixthRootPoint → ℂ} (h₁ : DivisibleNear O θ c P Q F₁) (h₂ : DivisibleNear O θ c P Q F₂) (a₁ : A₁ ∈ invariantSubring2 O θ)
    (a₂ : A₂ ∈ invariantSubring2 O θ) (g : G ∈ invariantSubring2 O θ) (u : G P ∉ O.nonunits)
    (e : ∀ R, NonzeroInvariants R → G R * F R = A₁ R * F₁ R + A₂ R * F₂ R) : DivisibleNear O θ c P Q F := by
  obtain ⟨G₁, p1, H₁, p2, hStep16, hSucc⟩ := h₁
  obtain ⟨G₂, hFirstProduct, H₂, hSecondProduct, hDeltaLe4, fourCoordinateTensor⟩ := h₂
  refine ⟨G₁ * G₂ * G, mul_mem (mul_mem p1 hFirstProduct) g, A₁ * G₂ * H₁ + A₂ * G₁ * H₂,
    add_mem (mul_mem (mul_mem a₁ hFirstProduct) p2) (mul_mem (mul_mem a₂ p1) hSecondProduct), mul_not_mem_nonunits2 (mul_not_mem_nonunits2 hStep16 hDeltaLe4) u, fun R r => ?_⟩
  simp only [Pi.mul_apply, Pi.add_apply]
  linear_combination G₁ R * G₂ R * e R r + A₁ R * G₂ R * hSucc R r + A₂ R * G₁ R * fourCoordinateTensor R r
theorem coordWeight_zero (e : ∀ R, F R = 0) : DivisibleNear O θ c P Q F := ⟨1, one_mem _, 0, zero_mem _, one_not_mem_nonunits, by simp [e]⟩
theorem difference_divisible_of_generators {θ' : SixthRootPoint → ℂ} (l : invariantSubring2 O θ' ≤ invariantSubring2 O θ) (hInitialBound4 : Q.c₄ ∈ O) (shiftedTeich : θ Q ∈ O)
    (h4 : DivisibleNear O θ c P Q fun R => R.c₄ - Q.c₄) (h6 : DivisibleNear O θ c P Q fun R => R.c₆ - Q.c₆)
    (ht : DivisibleNear O θ c P Q fun R => θ' R - θ' Q) (h : F ∈ invariantSubring2 O θ') : DivisibleNear O θ c P Q fun R => F R - F Q := by
  induction h using Subring.closure_induction with
  | mem F h =>
    rcases h with ⟨c, h, rfl⟩ | rfl | rfl | rfl
    exacts [coordWeight_zero (by simp), h4, h6, ht]
  | zero => exact coordWeight_zero (by simp)
  | one => exact coordWeight_zero (by simp)
  | add _ _ _ _ a b => exact a.of_linear_combination b (one_mem _) (one_mem _) (one_mem _) one_not_mem_nonunits fun R _ => by simp; ring
  | neg _ _ a => exact a.of_linear_combination a (neg_mem (one_mem _)) (zero_mem _) (one_mem _) one_not_mem_nonunits fun R _ => by simp; ring
  | mul _ _ p q a b => exact a.of_linear_combination b (constant_mem_generated_ring (eval_mem_of_generators_mem (l q) hInitialBound4 shiftedTeich)) (l p) (one_mem _) one_not_mem_nonunits fun R _ => by simp; ring

theorem exists_product_factorization (T : Finset SixthRootPoint) (l : SixthRootPoint → Filter SixthRootPoint) (ne : ∀ Q, (l Q).NeBot) (hc : c ∈ invariantSubring2 O θ)
    (height_bound_of_offdiag : ∀ F ∈ invariantSubring2 O θ, ∀ Q, Tendsto F (l Q) (𝓝 (F Q))) (ev : ∀ Q ∈ T, ∀ᶠ R in l Q, NonzeroInvariants R ∧ c R ≠ c Q)
    (inj : Set.InjOn c T) (coordWeight : ∀ Q ∈ T, ∀ F ∈ invariantSubring2 O θ, DivisibleNear O θ c P Q fun R => F R - F Q) (k : ℕ) :
    ∀ n : SixthRootPoint → ℕ, ∑ Q ∈ T, n Q = k → ∀ F ∈ invariantSubring2 O θ, (∀ Q ∈ T, F =O[l Q] fun R => (c R - c Q) ^ n Q) →
      ∃ G ∈ invariantSubring2 O θ, ∃ F' ∈ invariantSubring2 O θ, G P ∉ O.nonunits ∧
        ∀ R, NonzeroInvariants R → G R * F R = (∏ Q ∈ T, (c R - c Q) ^ n Q) * F' R := by
  induction k with
  | zero =>
    refine fun n h F m _ => ⟨1, one_mem _, F, m, one_not_mem_nonunits, fun R _ => ?_⟩
    rw [Finset.prod_eq_one fun Q q => by rw [Finset.sum_eq_zero_iff.1 h Q q, pow_zero]]; rfl
  | succ k ih =>
    intro n h F m o
    obtain ⟨Q, q, n0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne k.succ_ne_zero)
    obtain ⟨n, rfl⟩ : ∃ n' : SixthRootPoint → ℕ, n = fun R => n' R + if R = Q then 1 else 0 :=
      ⟨fun R => n R - if R = Q then 1 else 0, funext fun R => by beta_reduce; split_ifs with e <;> subst_vars <;> omega⟩
    have := ne Q
    have z : F Q = 0 := tendsto_nhds_unique (height_bound_of_offdiag F m Q) ((o Q q).trans_tendsto (by
      simpa using ((height_bound_of_offdiag c hc Q).sub_const (c Q)).pow (n Q + 1)))
    obtain ⟨G, g1, H, g2, hComp10, hComp11⟩ := coordWeight Q q F m
    simp only [z, sub_zero] at hComp11
    obtain ⟨G', p1, H', p2, hStep16, hSucc⟩ := ih n (by simpa [Finset.sum_add_distrib, q] using h) H g2 fun Q' q' => by
      have b := (((height_bound_of_offdiag G g1 Q').isBigO_one ℂ).mul (o Q' q'))
      by_cases e : Q' = Q
      · subst e
        refine (b.mul (isBigO_refl (fun R => (c R - c Q')⁻¹) _)).congr' ?_ ?_ <;> filter_upwards [ev Q' q'] with R r <;>
          have := sub_ne_zero.2 r.2
        · rw [hComp11 R r.1]; field_simp
        · rw [if_pos rfl]; field_simp; ring
      · have n1 : c Q' - c Q ≠ 0 := sub_ne_zero.2 fun k => e (inj q' q k)
        have t := (height_bound_of_offdiag c hc Q').sub_const (c Q)
        refine (b.mul ((t.inv₀ n1).isBigO_one ℂ)).congr' ?_ (.of_forall fun R => by simp [e])
        filter_upwards [ev Q' q', t.eventually_ne n1] with R r k
        rw [hComp11 R r.1]; field_simp
    refine ⟨G' * G, mul_mem p1 g1, H', p2, mul_not_mem_nonunits2 hStep16 hComp10, fun R r => ?_⟩
    simp only [pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq', if_pos q, Pi.mul_apply]
    linear_combination G' R * hComp11 R r + (c R - c Q) * hSucc R r

def transport5 (Q : SixthRootPoint) (τ : ℍ) : SixthRootPoint := ⟨τ, Q.u * (latticeDiscriminant τ / latticeDiscriminant Q.τ) ^ ((6 : ℕ) : ℂ)⁻¹, by
  rw [mul_pow, Complex.cpow_nat_inv_pow _ (by norm_num), Q.additional_joint_input_proof, mul_div_cancel₀ _ (latticeDisc_ne_zero _)]⟩
theorem hom_tendsto_chart {N k : ℕ} [Fact (1 < N)] (h : Hom O N k F) (Q : SixthRootPoint) :
    Tendsto F (map (transport5 Q) (𝓝[≠] Q.τ)) (𝓝 (F Q)) := by
  obtain ⟨_, ⟨f, A, φ, a, b⟩, rfl⟩ := h
  have d : Continuous latticeDiscriminant := by
    rw [funext latticeDisc_eq_discriminant]; exact continuous_const.mul CuspForm.discriminant.holo'.continuous
  have e : Tendsto (fun τ => (transport5 Q τ).u) (𝓝 Q.τ) (𝓝 Q.u) := by
    have := (((d.tendsto Q.τ).div_const (latticeDiscriminant Q.τ)).cpow (tendsto_const_nhds (x := ((6 : ℕ) : ℂ)⁻¹))
      (by simp [latticeDisc_ne_zero])).const_mul Q.u
    rwa [div_self (latticeDisc_ne_zero _), Complex.one_cpow, mul_one] at this
  rw [tendsto_map'_iff]
  simp only [Function.comp_def, Pi.mul_apply, Pi.pow_apply, b, periodScale]
  exact (((a.mdifferentiable2 (zero_lt_one.trans Fact.out)).continuous.tendsto _).mul
    ((tendsto_const_nhds.div e (frame_u_ne_zero Q)).pow k)).mono_left nhdsWithin_le_nhds
theorem generated_tendsto_chart {N k : ℕ} [Fact (1 < N)] (t : Hom O N k θ) (h : F ∈ invariantSubring2 O θ) (Q : SixthRootPoint) :
    Tendsto F (map (transport5 Q) (𝓝[≠] Q.τ)) (𝓝 (F Q)) := by
  induction h using Subring.closure_induction with
  | mem F h =>
    rcases h with ⟨c, h, rfl⟩ | rfl | rfl | rfl
    exacts [tendsto_const_nhds, hom_tendsto_chart (O := O) (N := N) hom_c4 Q, hom_tendsto_chart (O := O) (N := N) hom_c6 Q, hom_tendsto_chart t Q]
  | zero => exact tendsto_const_nhds
  | one => exact tendsto_const_nhds
  | add _ _ _ _ a b => exact a.add b
  | neg _ _ a => exact a.neg
  | mul _ _ _ _ a b => exact a.mul b

theorem nonexceptional_of_nonCM (h : WithoutComplexMultiplication2 Q.τ) : NonzeroInvariants Q := by
  have k : Nat.card {g : SL(2, ℤ) // g • Q.τ = Q.τ} ≤ Nat.card ({1, -1} : Set SL(2, ℤ)) := by
    refine Nat.card_mono (s := {g : SL(2, ℤ) | g • Q.τ = Q.τ}) (Set.toFinite _) fun g e => ?_
    obtain ⟨k, hk⟩ := h g.1 ⟨by simp, by
      have := congrArg UpperHalfPlane.coe (show g • Q.τ = Q.τ from e)
      have a := automorphy_factor_ne_zero4 g Q
      rw [coe_specialLinearGroup_apply, div_eq_iff (by simpa [recursiveStep.automorphyFactor] using a)] at this
      simpa [mul_comm] using this⟩
    have d := g.2
    rw [hk, det_smul, det_one, mul_one, Fintype.card_fin, sq_eq_one_iff] at d
    rcases d with rfl | rfl
    exacts [.inl (Subtype.ext (by simpa using hk)), .inr (Subtype.ext (by simpa using hk))]
  rw [j_invariant_core_facts.2.2.2.2.2, Nat.card_coe_set_eq] at k
  have := k.trans (Set.ncard_insert_le _ _)
  rw [Set.ncard_singleton] at this
  split_ifs at this with a b
  · omega
  · omega
  exact ⟨fun e => a (by rw [j_eq_c4_cube, e]; simp), fun e => b (sub_eq_zero.1 (by rw [j_sub_1728_eq_c6_sq, e]; simp))⟩

theorem j_ne_and_isBigO_of_order {f : ℍ → ℂ} (hf : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f) (g : NonzeroInvariants Q) :
    (∀ᶠ τ in 𝓝[≠] Q.τ, modularJ τ ≠ modularJ Q.τ) ∧
      ∀ m : ℕ, m ≤ upperHalfOrder f Q.τ → f =O[𝓝[≠] Q.τ] fun τ => (modularJ τ - modularJ Q.τ) ^ m := by
  have hAnalytic2 : ∀ f : ℍ → ℂ, MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f →
      AnalyticAt ℂ (fun z => f (ofComplex z)) Q.τ := fun f h =>
    (UpperHalfPlane.mdifferentiable_iff.1 h).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds Q.τ.2)
  have t : Tendsto UpperHalfPlane.coe (𝓝[≠] Q.τ) (𝓝 Q.τ) :=
    (UpperHalfPlane.continuous_coe.tendsto _).mono_left nhdsWithin_le_nhds
  have o := j_invariant_core_facts.2.1 Q.τ
  rw [if_neg (by rw [j_eq_c4_cube]; exact pow_ne_zero _ g.1), if_neg fun e => pow_ne_zero 2 g.2 (by rw [← j_sub_1728_eq_c6_sq, e, sub_self])] at o
  obtain ⟨h, h1, h2, h3⟩ := (((hAnalytic2 _ j_invariant_core_facts.2.2.2.2.1.choose_spec.2.1).sub analyticAt_const).analyticOrderAt_eq_natCast
    (n := 1)).1 o
  replace h3 := t.eventually h3
  simp only [Pi.sub_apply, ofComplex_apply, pow_one, smul_eq_mul] at h3
  have h4 := h1.continuousAt.tendsto.comp t
  refine ⟨?_, fun m l => ?_⟩
  · filter_upwards [h3, h4.eventually_ne h2, self_mem_nhdsWithin] with τ a b c
    exact sub_ne_zero.1 (a ▸ mul_ne_zero (sub_ne_zero.2 (mt UpperHalfPlane.ext c)) b)
  obtain ⟨k, k1_2, k2⟩ := (natCast_le_analyticOrderAt (hAnalytic2 f hf)).1 l
  replace k2 := t.eventually k2
  simp only [ofComplex_apply, smul_eq_mul] at k2
  refine ((isBigO_refl (fun τ => (modularJ τ - modularJ Q.τ) ^ m) _).mul
    (((k1_2.continuousAt.tendsto.comp t).div (h4.pow m) (pow_ne_zero _ h2)).isBigO_one ℂ)).congr' ?_ (by simp)
  filter_upwards [h3, h4.eventually_ne h2, k2] with τ a b c
  simp only [Function.comp, Pi.div_apply] at b ⊢
  rw [a, c, mul_pow]; field_simp
end
end LargeGaloisImages.A
