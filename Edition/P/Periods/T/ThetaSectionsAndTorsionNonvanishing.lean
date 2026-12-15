/- Reading edition
Develops the graded algebra of theta sections and uses rescaling to find torsion points
where finitely many multihomogeneous theta polynomials are simultaneously nonzero.
-/

import P.ExplicitBounds.T.ThetaCoordinateSeparationAndImmersion
import P.Periods.T.ThetaJetAnalyticityAndDerivativesPart2

section

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open MvPolynomial Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N k k' : ℕ}
    {F G : RealCoordinatePair ν → ℂ}

structure IsSection2 (N : ℕ) (Ω : Matrix ν ν ℂ) (k : ℕ) (F : RealCoordinatePair ν → ℂ) : Prop where
  holomorphic : IsThetaForm Ω k F
  period : ∀ l, twisted_translate k ((N : ℝ) • integerToRealPair l) F = F

omit [DecidableEq ν] in
theorem conductorExponent_eq (h : Ω.IsSymm) (a : RealCoordinatePair ν) (L : ν → ℂ) :
    (fun i => L i + a.1 i) ⬝ᵥ Ω *ᵥ (fun i => L i + a.1 i) + (fun i =>
      2 * L i + a.1 i) ⬝ᵥ complexifyVector a.2 =
      complexifyVector a.1 ⬝ᵥ periodMap Ω a + L ⬝ᵥ (Ω *ᵥ L + 2 • periodMap Ω a) := by
  have e₁ : (fun i => L i + a.1 i) = L + complexifyVector a.1 := rfl
  have e₂ : (fun i => 2 * L i + a.1 i) = L + L + complexifyVector a.1 := by
    funext i; simp [complexifyVector, two_mul]
  rw [e₁, e₂, periodMap]
  simp only [add_dotProduct, dotProduct_add, mulVec_add, two_smul,
    dot_product_mul_vec_comm_of_symm h (complexifyVector a.1) L]
  ring

omit [DecidableEq ν] in
theorem theta_coord_eq_translate (h : IsPeriodMatrix Ω) (a : RealCoordinatePair ν) (b : BoundedCoordinatePair ν N) :
    trivialAbelianVariety N Ω a b = twisted_translate 1 (boundedToRealPair b) (theta7 Ω) a := by
  simp only [trivialAbelianVariety, eventual_base_mem, of_apply, twisted_translate, jets2, theta7, thetaSeries3, Option.elim,
    one_mul, Complex.ofReal_one, ← tsum_mul_left,
    ← exp_pi_i_add]
  exact tsum_congr fun l => by rw [conductorExponent_eq h.1 (a + boundedToRealPair b) fun i => l i]

theorem extended_coord_ne_zero (h : IsPeriodMatrix Ω) (hN : Even N) (N₀ : N ≠ 0) (a : RealCoordinatePair ν) :
    trivialAbelianVariety N Ω a ≠ 0 := by
  have e : trivialAbelianVariety N Ω a = thetaCoordinates N Ω ((N : ℝ)⁻¹ • a) := funext fun b => by
    rw [theta_coord_eq_translate h, thetaCoordinates, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀)]
  exact e ▸ h.theta_coordinates_ne_zero hN N₀ _

theorem isSection_theta_const (h : IsPeriodMatrix Ω) (hN : Even N) (b : BoundedCoordinatePair ν N) :
    IsSection2 N Ω 1 fun a => trivialAbelianVariety N Ω a b := by
  simp only [theta_coord_eq_translate h]
  refine ⟨by simpa using h.theta_is_theta_form.twisted_translate h (boundedToRealPair
    b), fun l => funext fun a => ?_⟩
  obtain ⟨u, hu⟩ := smul_torsion_point_is_lattice b
  obtain ⟨j, hj⟩ := hN
  have e := translated_theta_add_lattice h (boundedToRealPair b) a ((N : ℤ) • l)
  rw [lattice_cast_zsmul, Int.cast_natCast, symplectic_smul_right,
    ← symplectic_smul_left (boundedToRealPair b), hu, symplectic_lattice_pair,
    ← exp_pi_i_int] at e
  rw [twisted_translate, e, ← mul_assoc, ← exp_pi_i_add, ← exp_pi_i_add, ← exp_pi_i_add,
    exp_pi_i_eq_of_add_two_int (t := 0)
    (j * N * (l.1 ⬝ᵥ l.2) + (u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1)), exp_pi_i_zero, one_mul]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [show (N : ℂ) = j + j by exact_mod_cast hj]
  ring

namespace IsSection2

section
omit [DecidableEq ν]

theorem const (c : ℂ) : IsSection2 N Ω 0 fun _ => c :=
  ⟨⟨fun _ => c, differentiable_const _, by simp [exp_pi_i_zero]⟩, fun l => funext fun a => by
    simp [twisted_translate, exp_pi_i_zero]⟩

theorem topPath : IsSection2 N Ω k 0 :=
  ⟨⟨fun _ => 0, differentiable_const _, by simp⟩, fun l => funext fun a => by simp [twisted_translate]⟩

theorem mul (hF : IsSection2 N Ω k F) (hG : IsSection2 N Ω k' G) :
    IsSection2 N Ω (k + k') (F * G) := by
  obtain ⟨f, f₁, f₂⟩ := hF.holomorphic
  obtain ⟨g, g₁, g₂⟩ := hG.holomorphic
  refine ⟨⟨f * g, f₁.mul g₁, fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [Pi.mul_apply, f₂, g₂, Nat.cast_add, Complex.ofReal_add, add_mul, exp_pi_i_add]
    ring
  · rw [Pi.mul_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [twisted_translate, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, exp_pi_i_add]
    ring

theorem abelianProd {α : Type} (s : Finset α) {d : α → ℕ} {F : α → RealCoordinatePair ν → ℂ} (hF : ∀ i ∈ s,
    IsSection2 N Ω (d i) (F i)) :
    IsSection2 N Ω (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  induction s using Finset.cons_induction with
  | empty => exact const 1
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact (hF i (by simp)).mul (ih fun j hj => hF j (by simp [hj]))

theorem pow (hF : IsSection2 N Ω k F) (n : ℕ) : IsSection2 N Ω (n * k) (F ^ n) := by
  simpa using abelianProd (Finset.range n) fun _ _ => hF

end

theorem add (hF : IsSection2 N Ω k F) (hG : IsSection2 N Ω k G) : IsSection2 N Ω k (F + G) :=
  ⟨hF.holomorphic.add hG.holomorphic, fun l => funext fun a => by
    rw [Pi.add_apply, ← congrFun (hF.period l) a, ← congrFun (hG.period l) a]
    simp only [twisted_translate, Pi.add_apply, mul_add]⟩

theorem eval {σ : Type} {w : σ → ℕ} {x : RealCoordinatePair ν → σ → ℂ} (hx : ∀ v,
    IsSection2 N Ω (w v) fun a => x a v)
    {Q : MvPolynomial σ ℂ} (hQ : Q.IsWeightedHomogeneous w k) :
      IsSection2 N Ω k fun a => eval (x a) Q := by
  have e : (fun a => MvPolynomial.eval (x a) Q) =
      ∑ d ∈ Q.support, (fun _ => Q.coeff d) * ∏ v ∈ d.support, (fun a => x a v) ^ d v := by
    funext a
    simp [eval_eq]
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => add) topPath fun d hd => ?_
  have := (const (Q.coeff d)).mul (abelianProd d.support fun v _ => (hx v).pow (d v))
  rwa [zero_add, show ∑ v ∈ d.support, d v * w v = k from hQ (mem_support_iff.1 hd)] at this

theorem linearFormProduct_ne_zero (h : IsPeriodMatrix Ω) {α : Type} (s : Finset α) {d : α → ℕ} {F : α →
    RealCoordinatePair ν → ℂ}
    (hF : ∀ i ∈ s, IsSection2 N Ω (d i) (F i)) (F₀ : ∀ i ∈ s, F i ≠ 0) : ∏ i ∈ s, F i ≠ 0 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hF i (by simp)).holomorphic.mul_ne_zero3 h (abelianProd s fun j hj => hF j (by simp [hj])).holomorphic (F₀ i (by
      simp))
      (ih (fun j hj => hF j (by simp [hj])) fun j hj => F₀ j (by simp [hj]))

theorem card_le_pow_two_of_fixed_squares (h : IsPeriodMatrix Ω) (hN : Even N) (N₀ : N ≠ 0) (k₀ : k ≠ 0) {α : Type}
    [Fintype α] {F : α → RealCoordinatePair ν → ℂ}
    (hF : ∀ i, IsSection2 N Ω k (F i)) (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (k * N ^ 2) ^ Fintype.card ν := by
  refine h.card_independent_theta_le (F := fun i a => F i ((N : ℝ) • a)) (by
    positivity) (fun i => ?_) (fun i l => funext fun a => ?_) ?_
  · obtain ⟨f, f₁, f₂⟩ := (hF i).holomorphic
    refine ⟨fun z => f ((N : ℂ) • z), f₁.comp (by fun_prop), fun a => ?_⟩
    simp only [f₂, period_map_smul, Prod.smul_fst, complexify_vector_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    ring
  · rw [Even.neg_one_zpow (by
      push_cast
      exact ((((Int.even_coe_nat N).2 hN).pow_of_ne_zero two_ne_zero).mul_left _).mul_right _),
        one_smul,
      ← congrFun ((hF i).period l) _]
    simp only [twisted_translate, smul_add, symplectic_smul_left, symplectic_smul_right]
    push_cast
    congr 2
    ring
  · rw [Fintype.linearIndependent_iff] at hi ⊢
    refine fun c hc => hi c (funext fun a => ?_)
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀ : (N : ℝ) ≠ 0)] using congrFun hc ((N : ℝ)⁻¹ • a)

end IsSection2

theorem isSection_eval_homogeneous (h : IsPeriodMatrix Ω) (hN : Even N) {σ : Type} (f : σ →
    BoundedCoordinatePair ν N) {Q : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) : IsSection2 N Ω k fun a => eval (trivialAbelianVariety N Ω a ∘ f) Q :=
  IsSection2.eval (w := 1) (fun v => isSection_theta_const h hN (f v)) hQ

theorem eval_mul_ne_zero_of_factors (h : IsPeriodMatrix Ω) (hN : Even N) {σ : Type} (f : σ →
    BoundedCoordinatePair ν N) {Q Q' : MvPolynomial σ ℂ}
    (hQ : Q.IsHomogeneous k) (hQ' : Q'.IsHomogeneous k') (Q₀ : ∃ a, eval (trivialAbelianVariety N Ω a ∘ f) Q ≠ 0)
    (Q₁ : ∃ a, eval (trivialAbelianVariety N Ω a ∘ f) Q' ≠ 0) : ∃ a, eval (trivialAbelianVariety N Ω a ∘ f) (Q * Q') ≠ 0 := by
  simpa [Function.ne_iff] using (isSection_eval_homogeneous h hN f hQ).holomorphic.mul_ne_zero3 h
    (isSection_eval_homogeneous h hN f hQ').holomorphic
    (Function.ne_iff.2 Q₀) (Function.ne_iff.2 Q₁)

end PeriodLatticeRealization

end

section

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} {N M k m : ℕ}
    {F G G' : RealCoordinatePair ν → ℂ}

structure IsFirstPeriodicTheta (m : ℕ) (Ω : Matrix ν ν ℂ) (G : RealCoordinatePair ν → ℂ) : Prop where
  holomorphic : IsThetaForm Ω 1 G
  period : ∀ l, twisted_translate 1 ((m : ℝ) • integerToRealPair l) G = G
  hTranslationInvariant : ∀ u, twisted_translate 1 (integerToRealPair (u, 0)) G = G

theorem integral_translations_commute (l l' : (ν → ℤ) × (ν → ℤ)) (G : RealCoordinatePair ν → ℂ) :
    twisted_translate 1 (integerToRealPair l) (twisted_translate 1 (integerToRealPair l') G) = twisted_translate 1
      (integerToRealPair l') (twisted_translate 1 (integerToRealPair l) G) := by
  rw [twisted_translate_comp, twisted_translate_comp, add_comm,
    symplectic_skew (integerToRealPair l), symplectic_lattice_pair,
    exp_pi_i_eq_of_add_two_int (l'.1 ⬝ᵥ l.2 - l'.2 ⬝ᵥ l.1)]
  push_cast
  ring

theorem IsFirstPeriodicTheta.snd_eq_zero_of_coeff_ne_zero [NeZero m] (hG : IsFirstPeriodicTheta m Ω G) (h : IsPeriodMatrix Ω)
    (hm : Even m) {b : BoundedCoordinatePair ν m}
    (hb : torsionFourierSum b G ≠ 0) : b.2 = 0 := by
  obtain ⟨c, hc⟩ := torsion_fourier_sum_eq_smul_theta h hm hG.holomorphic hG.period b
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hb
  funext i
  have e : twisted_translate 1 (integerToRealPair (Pi.single i 1, 0)) (torsionFourierSum b G) = torsionFourierSum b G := by
    rw [torsionFourierSum, twisted_translate_sum]
    exact Finset.sum_congr rfl fun c _ => by
      rw [signedLatticeTranslate, twisted_translate_smul, twisted_translate_smul,
        integral_translations_commute, hG.hTranslationInvariant]
  have e₁ := congrFun e w
  rw [hc] at hw e₁
  rw [twisted_translate, Pi.smul_apply, translated_theta_add_lattice h, smul_eq_mul, Pi.smul_apply,
    smul_eq_mul] at e₁
  have e₂ : expPiI ((1 : ℝ) * symplecticPairing3 (integerToRealPair (Pi.single i 1, 0)) w) * expPiI
    (-(symplecticPairing3 (integerToRealPair (Pi.single i 1, 0)) w : ℝ)) = 1 := by
    rw [← exp_pi_i_add, Complex.ofReal_one, one_mul, add_neg_cancel, exp_pi_i_zero]
  obtain ⟨z, hz⟩ :=
    is_integer_of_exp_two_pi_i_eq_one (r := symplecticPairing3 (boundedToRealPair b)
    (integerToRealPair (Pi.single i 1, 0))) (mul_right_cancel₀ hw (by
    simp only [dotProduct_zero, zpow_zero, one_mul, Pi.smul_apply, smul_eq_mul] at e₁ ⊢
    linear_combination e₁ - expPiI ((2 * symplecticPairing3 (boundedToRealPair b)
      (integerToRealPair (Pi.single i 1, 0)) : ℝ) :
      ℂ) * c * twisted_translate 1 (boundedToRealPair b) (theta7 Ω) w * e₂))
  rw [lattice_cast_single_left] at hz
  simp only [symplecticPairing3, dotProduct_zero, dotProduct_single, mul_one, zero_sub,
    boundedToRealPair] at hz
  have m₀ : (m : ℝ) ≠ 0 := NeZero.ne _
  have e₃ : ((b.2 i : ℕ) : ℝ) = m * -z := by
    field_simp at hz
    linear_combination -hz
  have e₄ : ((b.2 i : ℕ) : ℤ) = m * -z := by exact_mod_cast e₃
  exact Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e₄⟩) (b.2 i).2)

theorem IsFirstPeriodicTheta.zero_at_origin_of_grid_vanishing (hG : IsFirstPeriodicTheta m Ω G) (hG' : IsFirstPeriodicTheta m Ω G')
    (h : IsPeriodMatrix Ω) (hm : Even m)
    (m₀ : m ≠ 0) (G₀ : G ≠ 0) (hz : ∀ u v : ν → ℤ, G (fun i => u i / m, fun i => v i) = 0) :
      G' 0 = 0 := by
  have := NeZero.mk m₀
  have m₁ : (m : ℝ) ≠ 0 := NeZero.ne _
  have card : (Fintype.card (BoundedCoordinatePair ν m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((sum_torsion_fourier_sum (m := m) (F := G)).trans_ne (smul_ne_zero card G₀))
  obtain ⟨c, hc⟩ := torsion_fourier_sum_eq_smul_theta h hm hG.holomorphic hG.period b
  have hP : ∀ u : ν → ℤ, torsionFourierSum b G (fun i => u i / m, 0) = 0 := fun u => by
    rw [torsionFourierSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun d _ => ?_
    have e : ((fun i => u i / m, 0) : RealCoordinatePair ν) + integerToRealPair (integerRepresentatives d) =
        (fun i => (((u + (m : ℤ) • (integerRepresentatives d).1) i : ℤ) : ℝ) / m, fun i =>
          ((integerRepresentatives d).2 i : ℝ)) := by
      ext i
      · simp only [integerToRealPair, Prod.fst_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        field_simp
      · simp [integerToRealPair]
    simp only [signedLatticeTranslate, twisted_translate, Pi.smul_apply, e, hz, mul_zero, smul_zero]
  refine (smul_eq_zero.1 ((congrFun (sum_torsion_fourier_sum (m := m) (F := G')) 0).symm.trans
    ?_)).resolve_left card
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun b' _ => by_contra fun hb' => hb' ?_
  obtain ⟨c', hc'⟩ := torsion_fourier_sum_eq_smul_theta h hm hG'.holomorphic hG'.period b'
  have e : ((fun i => ((integerRepresentatives b').1 - (integerRepresentatives b).1) i / m,
    0) : RealCoordinatePair ν) + boundedToRealPair b = 0 + boundedToRealPair b' := by
    ext i
    · simp [boundedToRealPair, integerRepresentatives, sub_div]
    · simp [boundedToRealPair, hG.snd_eq_zero_of_coeff_ne_zero h hm hb, hG'.snd_eq_zero_of_coeff_ne_zero h hm (Function.ne_iff.2 ⟨0,
        hb'⟩)]
  have e' := hP ((integerRepresentatives b').1 - (integerRepresentatives b).1)
  rw [hc] at hb e'
  rw [Pi.smul_apply, twisted_translate, e, smul_eq_zero_iff_right (left_ne_zero_of_smul hb),
    mul_eq_zero_iff_left (exp_pi_i_ne_zero _)] at e'
  rw [hc', Pi.smul_apply, twisted_translate, e', mul_zero, smul_zero]

omit [DecidableEq ν] in
theorem IsSection2.rescale_first_periodic_theta (hF : IsSection2 N Ω k F) (N₀ : N ≠ 0) (k₀ : k ≠ 0) :
    IsFirstPeriodicTheta (k * N ^ 2) ((k * N ^ 2 : ℂ) • Ω) fun a =>
      F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) := by
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₁ : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have key : ∀ (y : RealCoordinatePair ν) l,
    ((N : ℝ) • y.1, (k * N : ℝ)⁻¹ • y.2) = (N : ℝ) • integerToRealPair l →
      (twisted_translate 1 y fun a => F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2)) = fun a =>
        F ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) :=
    fun y l e => funext fun a => by
      rw [← congrFun (hF.period l) _, ← e]
      simp only [twisted_translate, symplecticPairing3, Prod.fst_add, Prod.snd_add, smul_add,
        Prod.mk_add_mk, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      push_cast
      congr 2
      field_simp
  obtain ⟨f, f₁, f₂⟩ := hF.holomorphic
  refine ⟨⟨fun z => f ((k * N : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩,
    fun l => key _ (((k * N ^ 2 : ℕ) : ℤ) • l.1, l.2) ?_, fun u => key _ (u, 0) ?_⟩
  · have e : periodMap Ω ((N : ℝ) • a.1, (k * N : ℝ)⁻¹ • a.2) = (k * N : ℂ)⁻¹ • periodMap
      ((k * N ^ 2 : ℂ) • Ω) a := by
      simp only [periodMap, complexify_vector_smul, mulVec_smul, smul_mulVec, smul_add, smul_smul]
      push_cast
      congr 2
      field_simp
    simp only [f₂, e, complexify_vector_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · ext i
    · simp [integerToRealPair]
    · simp only [integerToRealPair, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
  · ext i <;> simp [integerToRealPair]

theorem IsSection2.exists_nonzero_torsion_eval (hF : IsSection2 N Ω k F) (h : IsPeriodMatrix Ω) (hN : Even N)
    (M₀ : M ≠ 0) (hM : N * k ∣ M)
    (F₀ : F ≠ 0) : ∃ l, F (torsion_of_smooth_case M l) ≠ 0 := by
  obtain ⟨j, rfl⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have k₀ : k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul M₀)
  have N₂ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have k₂ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have j₂ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul M₀)
  have h' : IsPeriodMatrix ((k * N ^ 2 : ℂ) • Ω) := ⟨h.1.smul _, by
    convert h.2.smul (a := (k * N ^ 2 : ℝ)) (by positivity) using 1
    ext u v
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, ← Complex.im_ofReal_mul]
    push_cast
    rfl⟩
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (extended_coord_ne_zero h hN N₀ 0)
  have hF' := (isSection_theta_const h hN b).pow k
  rw [mul_one] at hF'
  by_contra! hz
  have e := (hF.rescale_first_periodic_theta N₀ k₀).zero_at_origin_of_grid_vanishing (hF'.rescale_first_periodic_theta N₀ k₀) h'
    ((hN.pow_of_ne_zero two_ne_zero).mul_left _) (by positivity)
    (fun e => F₀ (funext fun a => by
      simpa only [smul_inv_smul₀ N₂, inv_smul_smul₀ (mul_ne_zero k₂ N₂), Pi.zero_apply] using
        congrFun e ((N : ℝ)⁻¹ • a.1, (k * N : ℝ) • a.2)))
    fun u v => (congrArg F (by
      ext i <;> simp only [torsion_of_smooth_case, integerToRealPair, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul] <;> push_cast <;>
        field_simp)).trans (hz ((j : ℤ) • (u, v)))
  simp only [Prod.fst_zero, Prod.snd_zero, smul_zero, Pi.pow_apply] at e
  exact pow_ne_zero k hb e

theorem IsSection2.exists_nonzero_factorial_grid_eval (hF : IsSection2 N Ω k F) (h : IsPeriodMatrix Ω) (hN : Even N)
    (M₀ : M ≠ 0) {K : ℕ}
    (hM : N * K.factorial ∣ M) (hk : k ≤ K) (F₀ : F ≠ 0) : ∃ l, F (torsion_of_smooth_case M l) ≠ 0 := by
  obtain rfl | k₀ := k.eq_zero_or_pos
  · obtain ⟨b, hb⟩ :=
      Function.ne_iff.1 (extended_coord_ne_zero h hN (left_ne_zero_of_mul (ne_zero_of_dvd_ne_zero M₀ hM)) 0)
    have hb' := isSection_theta_const h hN b
    exact ((hF.mul hb').exists_nonzero_torsion_eval h hN M₀ ((mul_dvd_mul_left N (one_dvd _)).trans hM)
      (hF.holomorphic.mul_ne_zero3 h hb'.holomorphic F₀ (Function.ne_iff.2 ⟨0, hb⟩))).imp fun l =>
        left_ne_zero_of_mul
  · exact hF.exists_nonzero_torsion_eval h hN M₀ ((mul_dvd_mul_left N (Nat.dvd_factorial k₀ hk)).trans hM) F₀

end PeriodLatticeRealization

end

section

open ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open MvPolynomial

variable {ν ρ : Type} [Fintype ν] [DecidableEq ν] [DecidableEq ρ] {Ω : Matrix ν ν ℂ} {N : ℕ}

theorem is_section_of_multihomogeneous_eval (h : IsPeriodMatrix Ω) (hN : Even N)
    {H : MvPolynomial (ρ × BoundedCoordinatePair ν N) ℂ} {d : ρ → ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (a : ρ → RealCoordinatePair ν) (i : ρ) :
    IsSection2 N Ω (d i) fun t => eval (fun v => trivialAbelianVariety N Ω (Function.update a i t v.1) v.2) H := by
  refine IsSection2.eval (w := fun v => (Pi.single v.1 1 : ρ → ℕ) i) (fun v => ?_) fun e he => ?_
  · by_cases hWitness : v.1 = i
    · simpa [hWitness] using isSection_theta_const h hN v.2
    · simpa [hWitness, Ne.symm hWitness] using IsSection2.const _
  · simp [← hH he, Finsupp.weight_apply, Finsupp.sum]

omit [Fintype ν] [DecidableEq ν] in
theorem multidegree_le_total_degree {H : MvPolynomial (ρ × BoundedCoordinatePair ν N) ℂ} {d : ρ →
    ℕ}
    (hH : H.IsWeightedHomogeneous (fun v => Pi.single v.1 1) d) (H₀ : H ≠ 0) (i : ρ) :
      d i ≤ H.totalDegree := by
  obtain ⟨e, he⟩ := exists_coeff_ne_zero H₀
  refine le_trans ?_ (le_totalDegree (mem_support_iff.2 he))
  simp only [← hH he, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
    Pi.single_apply]
  exact Finset.sum_le_sum fun v _ => by split_ifs <;> simp

theorem simultaneous_torsion_nonvanishing : TorsionEvaluationDensity := by
  intro g N M k r Ω S h hN M₀ hM hk hS
  choose! d hd using fun H m => (hS H m).1
  have key : ∀ s : Finset (Fin r), ∃ l : Fin r → _, ∀ H ∈ S, ∃ a : Fin r → RealCoordinatePair (Fin g),
      (∀ i ∈ s, a i = torsion_of_smooth_case M (l i)) ∧ eval (fun v => trivialAbelianVariety N Ω (a v.1) v.2) H ≠ 0 := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun H m => (hS H m).2.imp fun a ha => ⟨by simp, ha⟩⟩
    | insert i s hi ih =>
      obtain ⟨l, hl⟩ := ih
      choose! a ha ha' using hl
      have sec := fun H m => is_section_of_multihomogeneous_eval h hN (hd H m) (a H) i
      obtain ⟨t, ht⟩ := (IsSection2.abelianProd S sec).exists_nonzero_factorial_grid_eval h hN M₀ hM
        ((Finset.sum_le_sum fun H m => multidegree_le_total_degree (hd H m)
          (fun e => ha' H m (by rw [e, map_zero])) i).trans hk)
        (IsSection2.linearFormProduct_ne_zero h S sec fun H m => Function.ne_iff.2 ⟨a H i, by
          simpa using ha' H m⟩)
      rw [Finset.prod_apply, Finset.prod_ne_zero_iff] at ht
      refine ⟨Function.update l i t, fun H m => ⟨_, fun j hj => ?_, ht H m⟩⟩
      by_cases e : j = i
      · simp [e]
      · simp [e, ha H m j (Finset.mem_of_mem_insert_of_ne hj e)]
  obtain ⟨l, hl⟩ := key Finset.univ
  refine ⟨l, fun H m => ?_⟩
  obtain ⟨a, ha, ha'⟩ := hl H m
  simpa only [ha _ (Finset.mem_univ _)] using ha'

end PeriodLatticeRealization

end
