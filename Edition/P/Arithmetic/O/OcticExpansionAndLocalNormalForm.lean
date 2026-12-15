/- Reading edition
Expands a perturbed eighth power with a fourth-power correction and derives a local normal
form under valuation and ground relation hypotheses.
-/

import P.Arithmetic.I.IndependentReductionCoefficients

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

theorem octic_fourth_power_expansion {B : Type} [CommRing B] (m e f v s t : B) (h : 2 = m ^ 4 * (e * f) ^ 8) : ∃ w,
    (v * (1 + t) + e * s) ^ 8 + (e * f) ^ 8 * (v * (1 + t) + e * s) ^ 4 =
      e ^ 8 * (s ^ 8 + f ^ 8 * v ^ 4 * (1 + m ^ 4 * v ^ 4) * t ^ 4) + v ^ 8 * t ^ 8 + (v ^ 8 + (e * f) ^ 8 * v ^ 4) +
        e ^ 8 * (e * f * w) := by
  obtain ⟨r1, h1⟩ := add_eighth_mod_two_mul_right (v * (1 + t)) (e * s)
  obtain ⟨r2, h2⟩ := add_eighth_mod_four v (v * t)
  obtain ⟨hImageEq2, evalFour, h3⟩ : ∃ hImageEq2 evalFour, (v * (1 + t) + e * s) ^ 4 = v ^ 4 * t ^ 4 + v ^ 4 + e * hImageEq2 + 2 * evalFour :=
    ⟨s * (2 * v * (1 + t) + e * s) * ((v * (1 + t) + e * s) ^ 2 + (v * (1 + t)) ^ 2),
      v ^ 4 * (2 * t + 3 * t ^ 2 + 2 * t ^ 3), by ring⟩
  exact ⟨m ^ 4 * f ^ 7 * s * r1 + m ^ 8 * f ^ 8 * (e * f) ^ 7 * r2 + m ^ 4 * f ^ 8 * (e * f) ^ 7 * evalFour + f ^ 7 * hImageEq2, by
    linear_combination h1 + h2 + (e * f) ^ 8 * h3 +
      (e * s * r1 + v ^ 8 * t ^ 4 + (2 + m ^ 4 * (e * f) ^ 8) * r2 + (e * f) ^ 8 * evalFour) * h⟩

theorem CharTwoValuedField.one2 {κ : Type} [Field κ] {G : CharTwoValuedField κ} {t e f c n k₀ s d y y' u u' : κ} (ht : t ∉ G.C) (hf : f ∈ G.C)
    (hc : c ∈ G.C) (hn : n ∈ G.C) (hk₀ : k₀ ∈ G.C) (hs : G.H t 1 s) (hy : G.H t 3 y) (hy' : G.H t 3 y')
    (hu : G.H t 3 u) (hu' : G.H t 3 u') (hEq6 : e * f = 0) (productNorm : d ^ 2 = (c ^ 2 * (1 + t) + e * s) * (1 + t))
    (e1 : (s * (1 + t) + f * d * (t + n * (1 + t))) ^ 4 * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * y + y')
    (e2 : (s ^ 8 + k₀ * t ^ 4) * ((t + n * (1 + t)) * (1 + n * (1 + t))) = t ^ 7 * u + u') :
    ∃ k ∈ G.C, ∃ k' ∈ G.C, (s + f * c * (t + n * (1 + t))) ^ 4 = k * t * (t + (n + n ^ 2) * (1 + t) ^ 2) + k' * (1 + t) ^ 4 ∧
      y = k * (1 + (n + n ^ 2) ^ 2 * t ^ 2) + k' * t * (t + (n + n ^ 2) * (1 + t) ^ 2) ∧
      k₀ = k ^ 2 ∧ k ^ 2 * (n + n ^ 2) ^ 3 = 0 := by
  have two := G.two
  have e3 : f * d = f * c * (1 + t) := G.eq_of_sq_eq (by linear_combination f ^ 2 * productNorm + f * s * (1 + t) * hEq6)
  rw [show (t + n * (1 + t)) * (1 + n * (1 + t)) = t + (n + n ^ 2) * (1 + t) ^ 2 by ring] at e1 e2
  have hm : n + n ^ 2 ∈ G.C := add_mem hn (pow_mem hn 2)
  generalize n + n ^ 2 = m at *
  obtain ⟨k, hk, k', hk', hEstimate12, hRelBound⟩ := CharTwoValuedField.exists_constant_decomposition_of_quartic (x := (s + f * c * (t + n * (1 + t))) ^ 4) ht hm (by hh) hy hy'
    (by rw [← e1, e3]; ring)
  refine ⟨k, hk, k', hk', hEstimate12, hRelBound, ?_⟩
  obtain ⟨a, ha, b, hb, hSix2⟩ : ∃ a ∈ G.C, ∃ b ∈ G.C, s ^ 4 = k * t * (t + m * (1 + t) ^ 2) + a * t ^ 4 + b :=
    ⟨k' + (f * c * (1 + n)) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) (add_mem (one_mem _) hn)) 4),
      k' + (f * c * n) ^ 4, add_mem hk' (pow_mem (mul_mem (mul_mem hf hc) hn) 4), by c2 two, hEstimate12⟩
  have hw : k ^ 2 * (m + m ^ 3) + k₀ * m ∈ G.C :=
    add_mem (mul_mem (pow_mem hk 2) (add_mem hm (pow_mem hm 3))) (mul_mem hk₀ hm)
  obtain ⟨b1, b2, -⟩ := CharTwoValuedField.quadratic_coeffs_eq_zero ht hw (add_mem (pow_mem hk 2) hk₀) hw (CharTwoValuedField.eq_zero_of_fourth_pow_mul_eq
    (y := u + a ^ 2 * t * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 + m ^ 3 * t))
    (y' := u' + b ^ 2 * (t + m * (1 + t) ^ 2) + k ^ 2 * (m ^ 2 * t ^ 3 + m ^ 3 * t ^ 2)) ht (by hh) (by hh) (by hh)
    (by rw [show s ^ 8 = (s ^ 4) ^ 2 by ring, hSix2] at e2; c2 two, e2))
  exact ⟨by c2 two, b2, by c2 two, b1 + m * b2⟩
theorem CharTwoValuedField.valuation_mul_perturbed_t_eq_one {κ : Type} [Field κ] {G : CharTwoValuedField κ} {t m : κ} (hm : m ∈ G.C) (d : G.D) (h : G.v d (1 + t) < 1) :
    G.v d (t * (t + m * (1 + t) ^ 2)) = 1 := by
  have h1 : G.v d t ≤ 1 := by simpa using Valuation.map_sub_le _ h.le (map_one (G.v d)).le
  rw [show t * (t + m * (1 + t) ^ 2) = 1 + (1 + t) * ((1 + t) * (1 + m * t)) by c2 G.two, G.two]
  refine Valuation.map_one_add_of_lt _ ?_
  rw [map_mul, map_mul]
  refine mul_lt_one_of_lt_of_le h (mul_le_one' h.le (Valuation.map_add_le _ (map_one _).le ?_))
  rw [map_mul]; exact mul_le_one' (G.const d m hm) h1

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "T" => encoding_of_combined_input K t
theorem NormalForm2.one2 {C : CurveData K t} {μ φ a δ n : nuUnitBall K t} (N : NormalForm2 C μ φ a δ) (hφ : o153732 φ < 1) (ha : ¬ o153732 a < 1) (hn : IsConstant n)
    (hσ : o153732 (μ * a - n * (1 + T)) < 1) (h : n = 0 ∧ o153732 μ < 1 ∨ o153732 n = 1 ∧ o153732 (1 + n) = 1) : o153732 μ < 1 ∧ ∃ v c g s, IsConstant v ∧
      IsConstant c ∧ IsConstant g ∧ o153732 v = 1 ∧ a = (v - φ * (c + g)) * T + (v - φ * g) + φ * s ∧ o153732 (s ^ 2 - v * T) < 1 := by
  have ga := N.ga
  have gp := C.gp
  have hMuAux := N.hMuAux
  obtain ⟨v, intCast_mulVec_eq, -, ho⟩ := C.exists_single_reduction_coeff (f := 1 + T) (by gg) (fun R v => by
    rw [map_add, map_one]; exact CharTwoValuedField.one_add_t_ne_zero (R.reduced_theta_diff_mem_constants v)) ga
  obtain ⟨e, f, s, ce, cf, equalityExponent, hFactorEq2, rfl, hf⟩ : ∃ e f s, IsConstant e ∧ IsConstant f ∧ HasLevel 1 s ∧ a - v * (1 + T) = e * s ∧ φ = e * f ∧
      (f = 1 ∨ o153732 f < 1 ∧ ¬ o153732 s < 1) := by
    rcases le_or_gt (o153732 (a - v * (1 + T))) (o153732 φ) with b | b
    · obtain ⟨s, hNegS, -, equalityExponent⟩ := N.hLiftId.exists_factor_of_le b
      exact ⟨φ, 1, s, N.hLiftId, IsConstant.one2, equalityExponent 1 (by gg), hNegS, (mul_one _).symm, Or.inl rfl⟩
    · obtain ⟨e, ce, he⟩ := exists_constant_same_size (a - v * (1 + T))
      obtain ⟨s, hNegS, -, equalityExponent⟩ := ce.exists_factor_of_le he.ge
      obtain ⟨f, hEq6, cf, -⟩ := ce.exists_factor_of_le (b.le.trans he.ge)
      exact ⟨e, f, s, ce, cf N.hLiftId, equalityExponent 1 (by gg), hNegS, hEq6, Or.inr ⟨ce.hSteps (((congrArg o153732 hEq6.symm).trans_lt b).trans_eq he.symm),
        fun z => (ce.val_mul_lt_of_lt_one (ne_zero_of_size_pos (((val_nonneg2 _).trans_lt b).trans_eq he.symm)) z).ne ((congrArg o153732 hNegS.symm).trans he.symm)⟩⟩
  have e0 : e ≠ 0 := left_ne_zero_of_mul N.phi_ne_zero
  have scaleChain : ∀ (k : ℕ) (x w : nuUnitBall K t), x = e ^ k * (e * f * w) → o153732 x < o153732 (e ^ k) := fun k x w hx =>
    (congrArg o153732 hx).trans_lt ((ce.pow k).val_mul_lt_of_lt_one (pow_ne_zero k e0) ((size_mul_le_left _ _).trans_lt hφ))
  obtain ⟨c, cc, rfl⟩ := intCast_mulVec_eq.root4 two_pos
  obtain rfl : a = c ^ 2 * (1 + T) + e * s := by linear_combination hFactorEq2
  obtain ⟨w, hw⟩ := octic_fourth_power_expansion μ e f (c ^ 2) s T N.two
  obtain ⟨u, u', hEq10, huPrime3, e2⟩ := N.exists_cubic_residues_of_product_approx (s := (s ^ 8 + f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4) * T ^ 4) * C.p)
    (y := (c ^ 2) ^ 8 * T * C.p) (y' := ((c ^ 2) ^ 8 + (e * f) ^ 8 * (c ^ 2) ^ 4) * C.p) (ce.pow 8)
    (scaleChain 8 _ (f ^ 8 * (e * f) ^ 7 * μ ^ 2) (by ring)) (by gg) (by gg) (scaleChain 8 _ (w * C.p) (by rw [hw]; ring))
  obtain ⟨R, ⟨o, hSmul3, hs, hu, hu'⟩, y, y', hy, hy', e1⟩ := N.exists_reduction_of_quartic_approx [(1, s), (3, u), (3, u')]
    (s := (s * (1 + T) + f * δ * (T + μ * (c ^ 2 * (1 + T) + e * s))) ^ 4 * C.p) (y₀ := c ^ 8 * T * C.p)
    (y₁ := c ^ 8 * C.p) ⟨equalityExponent, hEq10, huPrime3⟩ (ce.pow 4) (scaleChain 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 2) (by ring)) (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := exists_quotient_ker_lt (K := K) (t := t) (size_pos_of_ne_zero (pow_ne_zero 4 e0))
      have two := (hψ 2).2 (scaleChain 4 _ (f ^ 4 * (e * f) ^ 3 * μ ^ 4) (by linear_combination N.two))
      rw [← hψ]
      generalize T + μ * (c ^ 2 * (1 + T) + e * s) = x
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at two ⊢
      c2 two, two)
  obtain ⟨r, hr⟩ := N.fourth_pow_error_factorization
  have hK6 : IsConstant (f ^ 8 * (c ^ 2) ^ 4 * (1 + μ ^ 4 * (c ^ 2) ^ 4)) := by cn
  have hEq6 := fun v => (map_mul _ _ _).symm.trans (R.z hφ v)
  have hNegS : ∀ v, R.ρ v μ * (R.ρ v c ^ 2 * (1 + R.T v) + R.ρ v e * R.ρ v s) = R.ρ v n * (1 + R.T v) := fun v => by
    have := R.z hσ v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    exact sub_eq_zero.1 this
  have f670928 : ∀ v, R.ρ v C.p = (R.T v + R.ρ v n * (1 + R.T v)) * (1 + R.ρ v n * (1 + R.T v)) := fun v => by
    have := R.z C.speed v
    rw [N.hx, N.hz] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [hEq6 v, zero_mul, add_zero, hNegS v] at this
    exact sub_eq_zero.1 this
  choose k hk k' hk' hEstimate12 hRelBound hSix2 hSeven using fun v => CharTwoValuedField.one2 (d := R.ρ v δ) (R.reduced_theta_diff_mem_constants v) (ReductionSystem.constant_mem cf v) (ReductionSystem.constant_mem cc v) (ReductionSystem.constant_mem hn v)
    (ReductionSystem.constant_mem hK6 v) (hs.1 v) (hy.1 v) (hy'.1 v) (hu.1 v) (hu'.1 v) (hEq6 v) (by
      have := congrArg (R.ρ v) hr
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
      rw [hEq6 v, zero_pow (by norm_num), zero_mul, zero_mul, zero_mul, zero_mul, add_zero] at this
      exact sub_eq_zero.1 (pow_eq_zero_iff four_ne_zero |>.1 this)) (by
      have := e1 v
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
      rwa [hNegS v, f670928 v] at this) (by
      have := e2 R v
      rw [map_mul, map_add, map_mul, map_pow, map_pow, f670928 v] at this
      exact this)
  have key : ∀ j, IsConstant j → (∀ v, k v = R.ρ v j) → ∃ g, IsConstant g ∧ ∀ v, k' v = R.ρ v g ^ 4 := fun j powAct hj => by
    have hs' : R.Good 1 fun v => R.ρ v s := hs
    have hGrowthT2 : R.Good 1 fun v => R.T v := hSmul3
    have o' : R.Good 0 fun _ => 1 := (ReductionSystem.Good.of_constant IsConstant.one2).congr fun v => (map_one _).symm
    have hy1 : R.Good 3 fun v => y v := hy
    obtain ⟨g, cg, hg⟩ := ReductionSystem.exists_const_of_shifted_square_growth (j := 3) (k := 4)
      (y := fun v => R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) o hSmul3 hk' 0 0 (by prove_complexity_bound o)
      (fun v d b => CharTwoValuedField.valuation_mul_perturbed_t_eq_one (add_mem (ReductionSystem.constant_mem hn v) (pow_mem (ReductionSystem.constant_mem hn v) 2)) d b)
      (ReductionSystem.Good.congr (y := fun v => y v + R.ρ v j * (1 + (R.ρ v n + R.ρ v n ^ 2) ^ 2 * R.T v ^ 2)) (by prove_complexity_bound o)
        fun v => by rw [← hj v]; c2 (R.G v).two, hRelBound v)
      (ReductionSystem.Good.congr (y := fun v => (R.ρ v s + R.ρ v f * R.ρ v c * (R.T v + R.ρ v n * (1 + R.T v))) ^ 4 +
        R.ρ v j * R.T v * (R.T v + (R.ρ v n + R.ρ v n ^ 2) * (1 + R.T v) ^ 2)) (by prove_complexity_bound o)
        fun v => by rw [← hj v]; c2 (R.G v).two, hEstimate12 v)
    obtain ⟨g', cg', rfl⟩ := cg.root4 four_pos
    exact ⟨g', cg', fun v => by rw [hg v, map_pow]⟩
  rcases hf with rfl | ⟨hf, hs1⟩
  · simp only [mul_one, map_one, one_mul, one_pow] at *
    have hNormHeight2 : o153732 (c ^ 2) = 1 := le_antisymm (size_le_one _) (le_of_not_gt fun b =>
      ha (size_add_lt ((size_mul_le_left _ _).trans_lt b) ((size_mul_le_left _ _).trans_lt hφ)))
    rcases h with ⟨rfl, hμ⟩ | ⟨h1, h2⟩
    · have hRewrite7 : ∀ v, k v = R.ρ v (c ^ 4) := fun v => (R.G v).eq_of_sq_eq (by
        rw [← hSix2 v]
        simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
        rw [R.z hμ v]; ring)
      obtain ⟨g, cg, hg⟩ := key _ (cc.pow 4) hRewrite7
      refine ⟨hμ, c ^ 2, c, g, s + c * T + g * (1 + T), intCast_mulVec_eq, cc, cg, hNormHeight2, by ring, (R.ker _).2 fun v => ?_⟩
      have := hEstimate12 v
      rw [hg v, hRewrite7 v] at this
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
      exact sub_eq_zero.2 ((R.G v).eq_of_sq_eq (by c2 (R.G v).two, this))
    · exfalso
      have b1 := R.nz hn h1 R.root
      have b2 := R.nz (IsConstant.one2.add hn) h2 R.root
      have first_index_card_le_two_pow_T := R.nz intCast_mulVec_eq hNormHeight2 R.root
      have first_construction_cost_le_size := hNegS R.root
      rw [hEq6, zero_mul, add_zero, ← mul_assoc] at first_construction_cost_le_size
      have first_size_le_two_pow_T := mul_right_cancel₀ (CharTwoValuedField.one_add_t_ne_zero (R.reduced_theta_diff_mem_constants R.root)) first_construction_cost_le_size
      have hFirstBound := hSeven R.root
      rw [← hSix2] at hFirstBound
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at b2 first_index_card_le_two_pow_T hFirstBound
      refine mul_ne_zero (pow_ne_zero 4 first_index_card_le_two_pow_T) (mul_ne_zero (pow_ne_zero 7 b2) (pow_ne_zero 3 b1)) ?_
      rw [← mul_pow (R.ρ R.root μ), first_size_le_two_pow_T] at hFirstBound
      c2 (R.G R.root).two, hFirstBound
  · have hRewrite7 : ∀ v, k v = R.ρ v 0 := fun v => (R.G v).eq_of_sq_eq (by
      rw [← hSix2 v]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
      rw [R.z hf v]; ring)
    obtain ⟨g, cg, hg⟩ := key _ IsConstant.zero18 hRewrite7
    refine (hs1 (ho e s g ce e0 hFactorEq2 cg ((R.ker _).2 fun v => ?_))).elim
    have := hEstimate12 v
    rw [hg v, hRewrite7 v, R.z hf v] at this
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this ⊢
    exact sub_eq_zero.2 ((R.G v).eq_of_sq_eq ((R.G v).eq_of_sq_eq (by linear_combination this)))

end ArithmeticCore.GaussNorm
