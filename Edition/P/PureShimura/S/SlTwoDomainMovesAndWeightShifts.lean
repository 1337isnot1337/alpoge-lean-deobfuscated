/- Reading edition
Uses sl2 triples and Pell-type scalar choices to move a period point within its Hermitian
domain, shifting one weight by a Cartan reflection while keeping weights at inequivalent
embeddings unchanged.
-/

import P.PureShimura.T.TruncatedExponentialOfNilpotentAd

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.A
open Matrix PureShimura2.L PureShimura2.Lie Complex
variable {n r : ℕ} {L : LieLattice2 n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ} {J : Vec2 n ℝ}

theorem re_cast_galois_of_star_fixed (cm : IsSpecialPoint E) (σ : IsIntegralAutomorph) {a : ℂ} (m : a ∈ E) (s : star a = a) : ((σ a).re : ℂ) = σ a :=
  conj_eq_iff_re.1 ((cm.2.2 σ a m).2.symm.trans (congrArg σ s))
theorem hermitianDomain_trans {y z : Vec2 n ℝ} (a : y ∈ hermitianDomain2 L J) (b : z ∈ hermitianDomain2 L y) : z ∈ hermitianDomain2 L J := (connectedComponentIn_eq a).ge b

theorem liftArgumentPerm {e f : Fin r → Vec2 n ℂ} {c : Fin r → ℂ} (t : IsSplitGadget L E A e f c) (cm : IsSpecialPoint E) {i : Fin r} (Ne : eventuallyDivisible L (e i))
    (Nf : eventuallyDivisible L (f i)) {x l : ℂ} (x1 : x ∈ E) (scaled_C_zero_add_beta_le_C_zero_aux : star x = x) (l1 : l ∈ E) (hLReal : star l = l) (hl : l * (1 - c i * x ^ 2) = 1) :
    ∃ (g : Vec2 n ℂ →ₗ[ℂ] Vec2 n ℂ) (c' : Fin r → ℂ), IsSplitGadget L E A (g ∘ e) (g ∘ f) c' ∧ (∀ u v, g (B L u v) = B L (g u) (g v)) ∧
      (∀ v ∈ generatedLieSubmodule L e f, g v ∈ generatedLieSubmodule L e f) ∧ generatedLieSubmodule L e f ≤ generatedLieSubmodule L (g ∘ e) (g ∘ f) ∧
      g (B L (e i) (f i)) = (2 * l - 1) • B L (e i) (f i) - (2 * (x * l)) • (e i - c i • f i) ∧
      ∀ (σ : IsIntegralAutomorph) z v (a : ℂ), B L z (S σ (e i)) = 0 → B L z (S σ (f i)) = 0 → B L z (S σ v) = a • S σ v →
        B L z (S σ (g v)) = a • S σ (g v) := by
  have hf : B L (B L (e i) (f i)) (f i) = -(2 : ℂ) • f i := by rw [t.basisThreePointLimit, t.two]; simp
  obtain ⟨g, hg⟩ : ∃ g : Vec2 n ℂ →ₗ[ℂ] Vec2 n ℂ, ∀ v, g v = X L ((c i * x) • f i) (X L ((x * l) • e i) v) :=
    ⟨X L _ ∘ₗ X L _, fun _ => rfl⟩
  have hBracket5 : ∀ u v, g (B L u v) = B L (g u) (g v) := fun u v => by rw [hg, hg, hg, exp_ad_bracket (Ne.smul _), exp_ad_bracket (Nf.smul _)]
  have hPreserve : ∀ v, Support2 E v → Support2 E (g v) := fun v a =>
    by rw [hg]; exact supported_exp_ad ((t.hMem54 i).smul (mul_mem (t.hCompat7 i cm) x1)) (supported_exp_ad ((t.hMemSmul i).smul (mul_mem x1 l1)) a)
  have inj : ∀ w v, eventuallyDivisible L w → X L w v = 0 → v = 0 := fun w v N z => by
    have := exp_ad_neg_inverse (N.smul (-1)) v
    rwa [neg_one_smul, neg_neg, z, map_zero, eq_comm] at this
  have : ∀ j, ∃ s : ℂ, S powAct (g (e j)) = s • g (f j) := fun j => by
    obtain ⟨s, hs⟩ : ∃ s : ℂ, X L (x • e i) (X L ((x * l * c i) • f i) (f j)) = s • g (f j) := by
      rw [hg]
      obtain rfl | d := eq_or_ne i j
      exacts [⟨_, (hRatioLe5 rfl hf hl (t.bracket_h_e_self i)).1⟩, hGDivSub rfl hf hl Nf (t.hEq6 i j d) (t.basisThreePointLimit j i)]
    refine ⟨c j * s, ?_⟩
    rw [hg (e j), galois_exp_ad, galois_exp_ad, galoisMap_smul, galoisMap_smul, t.isFormula_set_eq, t.isFormula_set_eq, t.sf, sq_sub_mem_ideal, sq_sub_mem_ideal, star_mul', star_mul', scaled_C_zero_add_beta_le_C_zero_aux, hLReal, t.realPeriodCoords, smul_smul, smul_smul,
      mul_right_comm, mul_inv_cancel₀ (t.coe_coeff_ne_zero i), one_mul, map_smul, map_smul, hs, smul_smul]
  choose c' hc using this
  have hMemSmul := fun a : ℂ => (generatedLieSubmodule L e f).smul_mem a (e_mem_generated i)
  have hMem54 := fun a : ℂ => (generatedLieSubmodule L e f).smul_mem a (f_mem_generated i)
  refine ⟨g, c', ⟨t.two, fun j z => t.e0 j (inj _ _ (Ne.smul _) (inj _ _ (Nf.smul _) ((hg _).symm.trans z))), fun j => hPreserve _ (t.hMemSmul j),
    fun j => hPreserve _ (t.hMem54 j), hc, fun a b => ?_, fun a b d => ?_⟩, hBracket5, fun v a => Set.mem_of_eq_of_mem (hg v) (bracket_mem generated_isSubalgebra (hMem54 _) (bracket_mem generated_isSubalgebra (hMemSmul _) a)),
    fun v a => ?_, (hg _).trans (hRatioLe5 rfl hf hl (t.bracket_h_e_self i)).2, fun σ z v a hOneLeZ2 hTopGram hRatioBound => ?_⟩
  · simp only [Function.comp, ← hBracket5, t.he, map_smul]
  · simp only [Function.comp, ← hBracket5, t.hEq6 a b d, map_zero]
  · have : g _ ∈ generatedLieSubmodule L (g ∘ e) (g ∘ f) := standard_le (comap_hom_subalgebra hBracket5 generated_isSubalgebra) (fun j => ⟨e_mem_generated j, f_mem_generated j⟩)
      (bracket_mem generated_isSubalgebra (neg_mem (hMemSmul (x * l))) (bracket_mem generated_isSubalgebra (neg_mem (hMem54 (c i * x))) a))
    rwa [hg, exp_ad_neg_inverse (Ne.smul _), exp_ad_neg_inverse (Nf.smul _)] at this
  · rw [hg, galois_exp_ad, galois_exp_ad, bracket_exp_ad_of_commute (by rw [galoisMap_smul, map_smul, hTopGram, smul_zero]), bracket_exp_ad_of_commute (by rw [galoisMap_smul, map_smul, hOneLeZ2, smul_zero]), hRatioBound,
      map_smul (X L _), map_smul (X L _)]

section
variable (cm : IsSpecialPoint E) (P : RationalSlTwoFrame L J E A ⊤) (σ : IsIntegralAutomorph) (i : Fin r)
theorem hEraseSumLe (j : Fin r) : B L (S σ (B L (P.e i) (P.f i))) (S σ (P.e j)) = (A j i : ℂ) • S σ (P.e j) := by
  rw [← galoisMap_bracket, (degree_blockSum_ge P).he, galoisMap_smul, map_intCast]
theorem hMapLe2 : B L (S σ (B L (P.e i) (P.f i))) (S σ (P.f i)) = -(2 : ℂ) • S σ (P.f i) := by
  rw [← galoisMap_bracket, (degree_blockSum_ge P).basisThreePointLimit, (degree_blockSum_ge P).two, galoisMap_smul, map_neg, map_intCast]; simp
include cm
theorem hEstimate21 {y : Vec2 n ℝ} (hy : y ∈ periodPoints2 L) (a : ∀ z ∈ generatedLieSubmodule L P.e P.f, B L (permutationTags y) (S σ z) = B L (permutationTags J) (S σ z)) (m : P.μ σ i ≠ 0) :
    (P.μ σ i : ℂ) ^ 2 = 1 ∧ 0 < (σ (P.c i)).re ∧ ∀ p q : ℝ, 0 < p → p ^ 2 - 4 * (σ (P.c i)).re * q ^ 2 = 1 → ∃ y' ∈ hermitianDomain2 L y,
      permutationTags y' = permutationTags y + (P.μ σ i * I / 2) • ((p - 1 : ℂ) • S σ (B L (P.e i) (P.f i)) -
        (2 * q : ℂ) • (S σ (P.e i) - ((σ (P.c i)).re : ℂ) • S σ (P.f i))) := by
  have t := degree_blockSum_ge P
  have rc := re_cast_galois_of_star_fixed cm σ (t.hCompat7 i cm) (t.realPeriodCoords i)
  exact exists_rotated_element hy (galoisMap_bracket σ (P.e i) (P.f i)).symm (by rw [hEraseSumLe, t.two]; simp) (hMapLe2 P σ i) (by rw [(t.hMemSmul i).swapLabel cm, t.isFormula_set_eq, galoisMap_smul, rc])
    (by rw [((t.hMemSmul i).monoElt (t.hMem54 i)).swapLabel cm, t.shift2, map_neg]) (by rw [a _ (e_mem_generated i), third_joint_of_generation_and_bounds]) (by rw [a _ (f_mem_generated i), hDf2 P cm]) (galoisMap_ne_zero (t.projective_height_properties i))
    (fun z => (map_ne_zero σ).2 (t.coe_coeff_ne_zero i) (by rw [← rc, z, ofReal_zero])) m
theorem eventuallyDivisible_of_sq_eq_one (hIndexJ : J ∈ periodPoints2 L) (m1 : (P.μ σ i : ℂ) ^ 2 = 1) : eventuallyDivisible L (P.e i) ∧ eventuallyDivisible L (P.f i) := by
  have t := degree_blockSum_ge P
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans m1) with k | k
  · have a := (ad_cube_nilpotent_of_eigen_neg_I hIndexJ ((hDf2 P cm σ i).trans (by rw [k, mul_one]))).powAct σ.symm
    rw [galoisMap_symm_galoisMap] at a
    have b := (a.powAct powAct).smul (P.c i)
    rw [t.sf, smul_inv_smul₀ (t.coe_coeff_ne_zero i)] at b
    exact ⟨b, a⟩
  · have a := (ad_cube_nilpotent_of_eigen_neg_I hIndexJ ((third_joint_of_generation_and_bounds P σ i).trans (by rw [k, mul_neg_one]))).powAct σ.symm
    rw [galoisMap_symm_galoisMap] at a
    have b := (a.powAct powAct).smul (P.c i)⁻¹
    rw [t.isFormula_set_eq, inv_smul_smul₀ (t.coe_coeff_ne_zero i)] at b
    exact ⟨a, b⟩
open Classical in
theorem exists_real_solution_signs {c : ℂ} (hCompat7 : c ∈ E) (cr : star c = c) (c1 : 0 < (σ c).re) (T : Finset IsIntegralAutomorph) : ∃ x ∈ E, ∃ l ∈ E, star x = x ∧ star l = l ∧
    l * (1 - c * x ^ 2) = 1 ∧ ∀ ρ ∈ T, ∀ ε : ℝ, (ε = if Place2 E ρ σ then -1 else 1) → 0 < ε * (2 * (ρ l).re - 1) ∧
      (ε * (2 * (ρ l).re - 1)) ^ 2 - 4 * (ρ c).re * (ε * ((ρ x).re * (ρ l).re)) ^ 2 = 1 := by
  obtain ⟨θ, hThetaMem19, -, hStarFixed, hThetaSeparates, -⟩ := sum_product_of_injective_placement cm
  have rc := fun σ => re_cast_galois_of_star_fixed cm σ hCompat7 cr
  obtain ⟨x, x1, scaled_C_zero_add_beta_le_C_zero_aux, hQuad, hRest⟩ : ∃ x ∈ E, star x = x ∧ 1 < (σ c).re * (σ x).re ^ 2 ∧
      ∀ ρ ∈ T, ¬ Place2 E ρ σ → |(ρ c).re * (ρ x).re ^ 2| < 1 := by
    obtain ⟨s, q, a, b⟩ := auxiliary_bound_of_function_estimate T (fun σ => (σ θ).re) (fun σ => (σ c).re) (t₀ := (σ θ).re) c1
    have k : ∀ σ : IsIntegralAutomorph, (σ (s / (θ - q))).re = s / ((σ θ).re - q) := fun σ => by
      rw [map_div₀, map_sub, map_ratCast, map_ratCast, ← re_cast_galois_of_star_fixed cm σ hThetaMem19 hStarFixed]; norm_cast
    exact ⟨s / (θ - q), div_mem (SubfieldClass.ratCast_mem E s) (sub_mem hThetaMem19 (SubfieldClass.ratCast_mem E q)),
      by rw [star_div₀, star_sub, hStarFixed, star_ratCast, star_ratCast], by rwa [k], fun ρ m p => by
        rw [k]; exact b ρ m fun z => p (hThetaSeparates _ _ (by rw [← re_cast_galois_of_star_fixed cm ρ hThetaMem19 hStarFixed, ← re_cast_galois_of_star_fixed cm σ hThetaMem19 hStarFixed, z]))⟩
  have hXBound20 := fun σ => re_cast_galois_of_star_fixed cm σ x1 scaled_C_zero_add_beta_le_C_zero_aux
  obtain ⟨l, l1, hLReal, hl⟩ : ∃ l ∈ E, star l = l ∧ l * (1 - c * x ^ 2) = 1 := ⟨_, inv_mem (sub_mem (one_mem E)
    (mul_mem hCompat7 (pow_mem x1 2))), by rw [star_inv₀, star_sub, star_one, star_mul', star_pow, scaled_C_zero_add_beta_le_C_zero_aux, cr], inv_mul_cancel₀ fun z =>
      hQuad.ne (ofReal_injective (by push_cast; rw [rc, hXBound20, ← map_pow, ← map_mul, ← sub_eq_zero.1 z, map_one]))⟩
  refine ⟨x, x1, l, l1, scaled_C_zero_add_beta_le_C_zero_aux, hLReal, hl, fun ρ m ε e => ?_⟩
  have k : (ρ l).re * (1 - (ρ c).re * (ρ x).re ^ 2) = 1 := ofReal_injective (by
    push_cast; rw [rc, hXBound20, re_cast_galois_of_star_fixed cm ρ l1 hLReal]; simpa using congrArg ρ hl)
  rw [e]
  split_ifs with p
  · rw [← p _ hCompat7 cr, ← p _ x1 scaled_C_zero_add_beta_le_C_zero_aux] at hQuad
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
  · obtain ⟨u, v⟩ := abs_lt.1 (hRest ρ m p)
    exact ⟨by by_contra! h; nlinarith, by linear_combination 4 * (ρ l).re * k⟩
end

theorem exists_reflected_package (cm : IsSpecialPoint E) (hIndexJ : J ∈ periodPoints2 L) (P : RationalSlTwoFrame L J E A ⊤) (F : P.IsGaloisCompatible2) (σ₀ : IsIntegralAutomorph) (i : Fin r) :
    ∃ J' ∈ hermitianDomain2 L J, ∃ P' : RationalSlTwoFrame L J' E A ⊤, P'.IsGaloisCompatible2 ∧ (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧
      ∀ σ, ¬ Place2 E σ σ₀ → P'.μ σ = P.μ σ := by
  by_cases m0 : P.μ σ₀ i = 0
  · exact ⟨J, mem_connectedComponentIn hIndexJ, P, F, by simp [m0], fun _ _ => rfl⟩
  classical
  obtain ⟨θ, hThetaMem19, -, hStarFixed, hThetaSeparates, T, T1, hMulLe17⟩ := sum_product_of_injective_placement cm
  have t := degree_blockSum_ge P
  replace F : GaloisCompatibility L E P.e P.f := F
  have rc := fun σ => re_cast_galois_of_star_fixed cm σ (t.hCompat7 i cm) (t.realPeriodCoords i)
  obtain ⟨m1, c1, -⟩ := hEstimate21 cm P σ₀ i hIndexJ (fun _ _ => rfl) m0
  obtain ⟨Ne, Nf⟩ := eventuallyDivisible_of_sq_eq_one cm P σ₀ i hIndexJ m1
  obtain ⟨x, x1, l, l1, scaled_C_zero_add_beta_le_C_zero_aux, hLReal, hl, xl⟩ := exists_real_solution_signs cm σ₀ (t.hCompat7 i cm) (t.realPeriodCoords i) c1 T
  have hXBound20 := fun σ => re_cast_galois_of_star_fixed cm σ x1 scaled_C_zero_add_beta_le_C_zero_aux
  have hRoute := fun σ => re_cast_galois_of_star_fixed cm σ l1 hLReal
  obtain ⟨g, c', t', hBracket5, gamma, hData, normalizedCubic, mappedLift⟩ := liftArgumentPerm t cm Ne Nf x1 scaled_C_zero_add_beta_le_C_zero_aux l1 hLReal hl
  obtain ⟨ε, hε⟩ : ∃ ε : IsIntegralAutomorph → ℝ, ∀ σ, ε σ = if Place2 E σ σ₀ then -1 else 1 := ⟨_, fun _ => rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : IsIntegralAutomorph → Vec2 n ℂ, ∀ σ, Δ σ = (P.μ σ i * I / 2) •
    ((ε σ : ℂ) • S σ (g (B L (P.e i) (P.f i))) - S σ (B L (P.e i) (P.f i))) := ⟨_, fun _ => rfl⟩
  have hW := bracket_mem_generated (L := L) (e_mem_generated (e := P.e) (f := P.f) i) (f_mem_generated i)
  have off : ∀ σ ∈ T, ∀ T' ⊆ T, σ ∉ T' → ∀ z ∈ generatedLieSubmodule L P.e P.f, B L (permutationTags J + ∑ ρ ∈ T', Δ ρ) (S σ z) = B L (permutationTags J) (S σ z) :=
    fun σ m T' s d z w => by
      rw [map_add, LinearMap.add_apply, map_sum, LinearMap.sum_apply, Finset.sum_eq_zero, add_zero]
      intro ρ k
      have p : ¬ Place2 E ρ σ := fun p => d (hMulLe17 ρ (s k) σ m (p θ hThetaMem19 hStarFixed) ▸ k)
      simp only [hΔ, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, t.stabilizer_proj_eq_of_cond_indep F p hW w, t.stabilizer_proj_eq_of_cond_indep F p (gamma _ hW) w,
        smul_zero, sub_zero]
  have ind : ∀ T' ⊆ T, ∃ y ∈ hermitianDomain2 L J, permutationTags y = permutationTags J + ∑ σ ∈ T', Δ σ := fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨J, mem_connectedComponentIn hIndexJ, by simp⟩
    | insert σ T' d ih =>
      intro s
      obtain ⟨m, s⟩ := Finset.insert_subset_iff.1 s
      obtain ⟨y, theta_mem_projective_cone, y2⟩ := ih s
      rw [Finset.sum_insert d, add_left_comm, ← y2, hΔ, add_comm]
      by_cases z : P.μ σ i = 0
      · exact ⟨y, theta_mem_projective_cone, by simp [z]⟩
      obtain ⟨y', a, b⟩ := (hEstimate21 cm P σ i (connectedComponentIn_subset _ _ theta_mem_projective_cone) (by rw [y2]; exact off σ m T' s d) z).2.2 _ _
        (xl σ m _ (hε σ)).1 (xl σ m _ (hε σ)).2
      refine ⟨y', hermitianDomain_trans theta_mem_projective_cone a, b.trans ?_⟩
      push_cast
      simp only [normalizedCubic, map_sub, galoisMap_smul, map_mul, map_one, map_ofNat, rc, hXBound20, hRoute]
      module
  obtain ⟨y, theta_mem_projective_cone, y2⟩ := ind T subset_rfl
  have hd : ∀ σ ∈ T, ∀ j, B L (permutationTags y) (S σ (g (P.e j))) =
      (I * (P.μ σ j - if Place2 E σ σ₀ then A j i * P.μ σ i else 0 : ℤ)) • S σ (g (P.e j)) := fun σ m j => by
    have a := mappedLift σ (permutationTags J - (P.μ σ i * I / 2) • S σ (B L (P.e i) (P.f i))) (P.e j) (I * P.μ σ j - P.μ σ i * I / 2 * A j i) ?_ ?_ ?_
    · have b := congrArg (fun v => S σ (g v)) (t.he j i)
      beta_reduce at b
      rw [hBracket5, galoisMap_bracket, map_smul, galoisMap_smul, map_intCast] at b
      rw [y2, ← Finset.add_sum_erase T _ m, add_left_comm, map_add, LinearMap.add_apply,
        off σ m _ (T.erase_subset σ) (T.notMem_erase σ) _ (gamma _ (e_mem_generated j)), hΔ, hε]
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, b] at a ⊢
      split_ifs <;> push_cast <;> linear_combination (norm := module) a
    all_goals
      simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, hEraseSumLe, hMapLe2, third_joint_of_generation_and_bounds, hDf2 P cm, t.two]
      push_cast; module
  have F' : ∀ σ, ¬ Place2 E σ (.refl ℂ) → ∀ u ∈ generatedLieSubmodule L P.e P.f, ∀ v ∈ generatedLieSubmodule L P.e P.f, B L (S σ (g u)) (g v) = 0 := fun σ p u a v b =>
    (t.stabilizer_proj_eq_of_cond_indep F p (gamma u a) (gamma v b) :)
  have k := t'.mk' cm P.isActiveSlot (fun σ => (em _).imp_right fun p a b => ⟨F' σ p _ (e_mem_generated a) _ (e_mem_generated b),
    F' σ p _ (e_mem_generated a) _ (f_mem_generated b)⟩) (J := y) (μ := fun σ j => P.μ σ j - if Place2 E σ σ₀ then A j i * P.μ σ i else 0)
    (fun ρ j => ?_) fun W s h x _ => gen P s (fun σ j => h σ _ (hData (e_mem_generated j))) (mem_rationalSpan_iff_forall_functional.2 fun _ => trivial)
  · obtain ⟨P', a, b⟩ := k
    exact ⟨y, theta_mem_projective_cone, P', a, fun j => by rw [b]; exact congrArg _ (if_pos fun _ _ _ => rfl), fun σ p => by
      rw [b]; exact funext fun j => by simp only [if_neg p, sub_zero]⟩
  obtain ⟨σ, m, p⟩ := T1 ρ
  replace p := hThetaSeparates _ _ p
  have q : Place2 E ρ σ₀ ↔ Place2 E σ σ₀ := forall₃_congr fun u v w => by rw [p u v w]
  simp only [q]
  rcases p.eq_zero_of_zsmul_eq_zero cm with k | k
  · rw [(t'.hMemSmul j).congr k, weights_eq_of_agree P k]; exact hd σ m j
  · rw [(t'.hMemSmul j).conj k, weights_neg_of_conj P k]
    refine (conj_eigenvector_neg_weight (hd σ m j)).trans (congrArg (fun a : ℤ => (I * a) • _) ?_)
    simp only [Pi.neg_apply]
    split_ifs <;> ring

theorem exists_package_with_weight (cm : IsSpecialPoint E) (hIndexJ : J ∈ periodPoints2 L) (P : RationalSlTwoFrame L J E A ⊤) (F : P.IsGaloisCompatible2) (σ₀ : IsIntegralAutomorph) {μ : Fin r → ℤ} (w : wronskianDet2 A (P.μ σ₀) μ) :
    ∃ J' ∈ hermitianDomain2 L J, ∃ P' : RationalSlTwoFrame L J' E A ⊤, P'.IsGaloisCompatible2 ∧ P'.μ σ₀ = μ ∧ ∀ σ, ¬ Place2 E σ σ₀ → P'.μ σ = P.μ σ := by
  obtain ⟨m, o, rfl⟩ := w
  induction o with
  | z => exact ⟨J, mem_connectedComponentIn hIndexJ, P, F, by simp, fun _ _ => rfl⟩
  | s m i _ ih =>
    obtain ⟨y, theta_mem_projective_cone, P', a, b, c⟩ := ih
    obtain ⟨z, hOneLeZ2, P'', a', b', c'⟩ := exists_reflected_package cm (connectedComponentIn_subset _ _ theta_mem_projective_cone) P' a σ₀ i
    refine ⟨z, hermitianDomain_trans theta_mem_projective_cone hOneLeZ2, P'', a', funext fun j => ?_, fun σ p => (c' σ p).trans (c σ p)⟩
    rw [b', b, vecMul_transpose, mulVec_add, ← sub_sub]
    exact congrArg _ (dotProduct_single (A j) _ i).symm

theorem move : boundedWeightRealization := fun n L J hIndexJ E r A P cm F μ w h => by
  classical
  obtain ⟨θ, hThetaMem19, -, hStarFixed, hThetaSeparates, T, T1, hMulLe17⟩ := sum_product_of_injective_placement cm
  have ind : ∀ T' ⊆ T, ∃ y ∈ hermitianDomain2 L J, ∃ P' : RationalSlTwoFrame L y E A ⊤, P'.IsGaloisCompatible2 ∧ ∀ σ ∈ T, P'.μ σ = if σ ∈ T' then μ σ else P.μ σ :=
    fun T' => by
    induction T' using Finset.induction_on with
    | empty => exact fun _ => ⟨J, mem_connectedComponentIn hIndexJ, P, F, by simp⟩
    | insert σ T' d ih =>
      intro s
      obtain ⟨m, s⟩ := Finset.insert_subset_iff.1 s
      obtain ⟨y, theta_mem_projective_cone, P', a, b⟩ := ih s
      obtain ⟨z, hOneLeZ2, P'', a', b', c'⟩ := exists_package_with_weight cm (connectedComponentIn_subset _ _ theta_mem_projective_cone) P' a σ (μ := μ σ)
        (by rw [b σ m, if_neg d]; exact w σ)
      refine ⟨z, hermitianDomain_trans theta_mem_projective_cone hOneLeZ2, P'', a', fun ρ k => ?_⟩
      obtain rfl | e := eq_or_ne ρ σ
      · rw [b', if_pos (Finset.mem_insert_self _ _)]
      · simp only [c' ρ fun p => e (hMulLe17 ρ k σ m (p θ hThetaMem19 hStarFixed)), b ρ k, Finset.mem_insert, e, false_or]
  obtain ⟨y, theta_mem_projective_cone, P', a, b⟩ := ind T subset_rfl
  refine ⟨y, theta_mem_projective_cone, P', a, funext fun ρ => ?_⟩
  obtain ⟨σ, m, p⟩ := T1 ρ
  rcases (hThetaSeparates _ _ p).eq_zero_of_zsmul_eq_zero cm with k | k
  · rw [weights_eq_of_agree P' k, b σ m, if_pos m]
    exact neg_injective ((h σ (σ.trans powAct) fun _ _ => rfl).symm.trans (h ρ _ fun u v => congrArg star (k u v).symm))
  · rw [weights_neg_of_conj P' k, b σ m, if_pos m, h σ ρ k]

end PureShimura2.LT.A
