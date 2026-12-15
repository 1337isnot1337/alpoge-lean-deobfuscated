/- Reading edition
Combines determinant fiber counts, weighted Hecke estimates and modular transformation
bounds to control the logarithmic size of auxiliary functions in terms of both j-values
and p.
-/

module
public import P.AdditionalResults.H.HeckeOrbitProductsAndVanishingBounds
public import P.AdditionalResults.U.UniformSecondCuspOrderBound
public import P.AdditionalResults.H.HeckeLogarithmAndGrowthEstimates
public import P.AdditionalResults.L.LatticeCoefficientOrderBounds
public import P.AdditionalResults.M.ModularRatioCoreAssembly
public import P.AdditionalResults.S.SecondCuspOrderSymmetries
import all P.Consequences.A.AuxiliaryFormSizeBound
import all P.Consequences.H.HeckeProductFactorizationPart2

@[expose] public section

namespace LargeGaloisImages.E
open ArithmeticResults hiding CoeffFamily IsAdmissibleData triangularCoeff finiteProduct logTail singleLogTail exponentSum2 normalizedProduct partialProduct
  jExponent modularRatio firstCuspOrder secondCuspOrder truncatedSeries fourierTransformRow latticeCoeff summedCoeff AuxiliaryData
open UpperHalfPlane Matrix Real Function.Periodic Filter Topology Asymptotics
open scoped MatrixGroups Manifold ModularForm

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : CoeffFamily p} {F : LevelSubspace p → ModMatrix p → ℍ → ℂ} {ψ : LevelSubspace p}
  {A r n : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomicIntegers p}
  {m : LevelSubspace p → Fin r → Fin r → cyclotomicIntegers p} {R : LevelSubspace p → ℍ → ℍ → ℂ}

open Finset Module
open scoped Classical
variable {W : Sub p} {i y : ℕ} {τ w : ℍ}

theorem two_sided_orbit_hits_le (X : ModMatrix p) {K : ℝ} (h : #{A | A ∈ W ∧ A.det = X.det} ≤ K) :
    (#{z : SL(2, ZMod p) × SL(2, ZMod p) | z.1.1 * X * (z.2⁻¹).1 ∈ W} : ℝ) ≤
      Fintype.card SL(2, ZMod p) ^ 2 * (2 * K / p ^ 3 + if X = 0 then 1 else 0) := by
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have K0 := (Nat.cast_nonneg _).trans h
  split_ifs with e
  · exact (Nat.cast_le.2 (card_le_univ _)).trans (le_of_eq_of_le (by rw [Fintype.card_prod, Nat.cast_mul, sq]) (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (by positivity))))
  refine le_trans ?_ ((sum_le_card_nsmul {A | A ∈ W ∧ A.det = X.det} (fun A => (#{z : SL(2, ZMod p) × SL(2, ZMod p) |
    z.1.1 * X * (z.2⁻¹).1 = A} : ℝ)) _ fun A _ => (le_div_iff₀ (by positivity)).2 (eval2 e A).2).trans
    ((nsmul_eq_mul _ _).trans_le ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring))))
  rw [← Nat.cast_sum, Nat.cast_le]
  refine le_trans (card_le_card fun z a => ?_) card_biUnion_le
  exact mem_biUnion.2 ⟨z.1.1 * X * (z.2⁻¹).1, mem_filter.2 ⟨mem_univ _, (mem_filter.1 a).2, by
    rw [det_mul, det_mul, z.1.2, (z.2⁻¹).2, one_mul, mul_one]⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩

theorem orbit_left_mul_cancel (g u : SL(2, ZMod p)) : u.1 * doubleCosetAction ψ (g * u, 1) = doubleCosetAction ψ (g, 1) := by
  rw [doubleCosetAction, doubleCosetAction, LevelSubspace.left_right_mul_comm, LevelSubspace.left_mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, _root_.mul_inv_rev, mul_inv_cancel_left]

variable (H : IsAdmissibleData (i, y) N₀ m₀ c F) (hImPos12 : 1 ≤ y) (hy : y ≤ p ^ (4 - i)) (hψ : ψ.IsAdmissible13 (i, y))
include H hImPos12 hy hψ

omit H in
theorem sqrt_y_bounds : 1 ≤ √y ∧ √y ≤ p := ⟨le_sqrt_of_sq_le (by exact_mod_cast hImPos12), sqrt_le_iff.2 ⟨Nat.cast_nonneg _, by
  exact_mod_cast hy.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by rcases hψ.2 with a | a <;> have := a.1 <;> omega))⟩⟩

theorem orbit_hecke_exponent_le {k : ℕ} (hk : 1 ≤ k) {x : ℕ × ℕ × ℕ} (hx : x ∈ heckeRepresentatives k) :
    ((24 * summedAdjugateCoeff c (doubleCosetAction ψ) !![(x.1 : ℤ), x.2.1; 0, x.2.2]).toNat : ℝ) ≤ 48 * N₀ * Fintype.card SL(2, ZMod p) ^ 2 *
      (4 / p ^ (4 - i) * exp (-(k : ℝ) / √y) + 4 * y / p ^ 4 * exp (-(k : ℝ) / (p * (p / √y))) + 2 * y / p ^ 3 *
        (if p ∣ k then exp (-(k : ℝ) / (p * (p / √y))) else 0) +
        2 * if p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2 then exp (-(k : ℝ) / p ^ 2) else 0) := by
  have p1 : (1 : ℝ) ≤ p := Nat.one_le_cast.2 (Fact.out : p.Prime).pos
  obtain ⟨s1, s2⟩ := sqrt_y_bounds hImPos12 hy hψ
  have z : reduceMod p (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate = 0 ↔ p ∣ x.1 ∧ p ∣ x.2.1 ∧ p ∣ x.2.2 := by
    simp [← Matrix.ext_iff, Fin.forall_fin_two, ZMod.natCast_eq_zero_iff]; tauto
  have d : (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate.det = k := by simp [← (mem_filter.1 hx).2.1, mul_comm]
  simp only [summedAdjugateCoeff, ← z]
  generalize (!![(x.1 : ℤ), x.2.1; 0, x.2.2]).adjugate = X at d
  have r := fun z => lattice_coeff_bounds H ((orbit_is_invariant_family hψ).1 z) (X := X) (by omega)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (mul_nonneg (by norm_num) (sum_nonneg fun z _ => (r z).1))]
  push_cast
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => (r z).2) (by norm_num)).trans ?_
  simp only [doubleCosetAction, wt_inv_mul_mul, ← mul_sum, sum_weight_eq (U := ψ), d, Int.cast_natCast]
  have c1 := two_sided_orbit_hits_le (reduceMod p X) ((le_div_iff₀ (by positivity)).2 (det_fiber_card_mul_prime_le _ (.inr (exists_det_ne_zero_of_schemeClass hψ).1)))
  have c2 := two_sided_orbit_hits_le (W := SubmoduleModel ψ) (reduceMod p X) (K := p ^ (4 - i) * (2 / p + if p ∣ k then 1 else 0)) (by
    rw [← show finrank (ZMod p) (SubmoduleModel ψ) = 4 - i by rw [finrank_orthogonal2 ψ, hψ.1]]
    split_ifs with e
    · exact (det_fiber_card_le_pow_finrank _ _).trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))
    · exact ((le_div_iff₀ (by positivity)).2 (det_fiber_card_mul_prime_le _ (.inl (by
        rwa [LargeGaloisImages.H.det_reduce, d, Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff])))).trans_eq (by ring))
  rw [hψ.1] at c1
  have hkPos : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have e1 : exp (-(2 * π / √y * k)) ≤ exp (-(k : ℝ) / √y) := exp_le_exp.2 (by field_simp; linarith [pi_gt_three])
  have e2 : exp (-(2 * π * √y / p ^ 2 * k)) ≤ exp (-(k : ℝ) / (p * (p / √y))) := exp_le_exp.2 (by field_simp; linarith [pi_gt_three])
  have hExpLe : exp (-(k : ℝ) / √y) ≤ exp (-(k : ℝ) / p ^ 2) := exp_le_exp.2 (by field_simp; nlinarith)
  have hTermLe : y / p ^ (4 - i) * exp (-(k : ℝ) / (p * (p / √y))) ≤ exp (-(k : ℝ) / p ^ 2) := (mul_le_of_le_one_left (exp_pos _).le
    (div_le_one_of_le₀ (by exact_mod_cast hy) (by positivity))).trans (exp_le_exp.2 (by field_simp; linarith))
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul e1 c1 (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul e2 c2 (by positivity) (by positivity)) (by positivity))) (by positivity))
    (by norm_num)).trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (add_le_add_right (show (if reduceMod p X = 0 then 1 else 0) *
      (exp (-(k : ℝ) / √y) + y / p ^ (4 - i) * exp (-(k : ℝ) / (p * (p / √y)))) ≤ _ by split_ifs <;> linarith) _) (by positivity)))
  generalize exp (-(k : ℝ) / √y) = u
  generalize exp (-(k : ℝ) / (p * (p / √y))) = v
  rcases (hψ.2.imp And.left And.left : i = 3 ∨ i = 2) with rfl | rfl <;> split_ifs <;> field_simp <;> ring

theorem posLog_norm_prod_le (hp : 37 ≤ p) (h : AuxiliaryData c m₀ N₀ (i, y) A r b β n m R) (hτ : InTruncatedFundamentalDomain τ) (hw : InTruncatedFundamentalDomain w) :
    log⁺ ‖∏ z, R (doubleCosetAction ψ z) τ w‖ ≤ Fintype.card SL(2, ZMod p) ^ 2 * (10 ^ 10 * N₀ * log p ^ 3) := by
  have hp' : (37 : ℝ) ≤ p := by exact_mod_cast hp
  have hL : 1 ≤ log (p : ℝ) := by rw [le_log_iff_exp_le (by linarith)]; linarith [exp_one_lt_d9]
  obtain ⟨s1, s2⟩ := sqrt_y_bounds hImPos12 hy hψ
  have O := orbit_is_invariant_family hψ
  choose L₀ l₀ hLatticePoints using fun z => exists_bounded_scaled_product_limit 0 c N₀ (doubleCosetAction ψ z)
  choose L₁ l₁ hu₁ using fun z => exists_bounded_second_unit_limit H hy (O.1 z)
  have q : ∀ {L : SL(2, ZMod p) × SL(2, ZMod p) → ℂ} {e : ℕ}, (∀ z, ‖L z‖ ≤ p ^ e) →
      log⁺ ‖∏ z, L z‖ ≤ Fintype.card SL(2, ZMod p) ^ 2 * (e * log p) := fun a => by
    rw [norm_prod]
    exact (posLog_prod _ _).trans ((sum_le_card_nsmul _ _ _ fun z _ => posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) (a z)).trans_eq
      (by simp [posLog_pow, log_of_nat_eq_posLog, sq]))
  rw [h.prod_eq j_invariant_core_facts.1 H O hLatticePoints hu₁ fun _ => H.scaled_second_chart_factor_smul, norm_mul, norm_mul, norm_prod (Icc 1 m₀)]
  refine (posLog_mul.trans (add_le_add (posLog_mul.trans (add_le_add (q l₀) (q l₁))) ((posLog_prod _ _).trans (sum_le_sum fun k hk =>
    (congrArg _ (norm_prod _ _)).trans_le ((posLog_prod _ _).trans (sum_le_sum fun x hx => ((congrArg _ (norm_pow _ _)).trans
    (posLog_pow _ _)).trans_le (mul_le_mul_of_nonneg_right (orbit_hecke_exponent_le H hImPos12 hy hψ (mem_Icc.1 hk).1 hx) (jHeckeLogDistance_nonneg x)))))))).trans ?_
  have hOneLe : 1 ≤ p / √y := (one_le_div (by positivity)).2 s2
  have hDivLe : p / √y ≤ p := div_le_self (by positivity) s1
  have hLogBound : ∀ b : ℝ, 1 ≤ b → b ≤ p * p → 10 ^ 5 * (20 * b ^ 2 * log (2 * b)) ≤ b ^ 2 * (6 * 10 ^ 6 * log p) := fun b u v => by
    have := log_le_log (by positivity) (show 2 * b ≤ p ^ 3 by nlinarith)
    rw [log_pow] at this
    push_cast at this
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg b)]
  have hyPos : (0 : ℝ) < y := Nat.cast_pos.2 hImPos12
  have t1 := mul_le_mul_of_nonneg_left ((weighted_hecke_pos_log_sum_le hτ hw s1 m₀).trans ((hLogBound _ s1 (by nlinarith)).trans (mul_le_mul_of_nonneg_right
    ((sq_sqrt hyPos.le).trans_le (show (y : ℝ) ≤ p ^ (4 - i) by exact_mod_cast hy)) (by positivity)))) (show 0 ≤ 4 / (p : ℝ) ^ (4 - i) by positivity)
  have t2 := mul_le_mul_of_nonneg_left ((weighted_hecke_pos_log_sum_le hτ hw (b := p * (p / √y)) (by nlinarith) m₀).trans (hLogBound _ (by nlinarith) (by gcongr)))
    (show 0 ≤ 4 * y / (p : ℝ) ^ 4 by positivity)
  have hTermBound := mul_le_mul_of_nonneg_left ((sum_exp_posLog_of_dvd_le hτ hw hL hOneLe m₀).trans (mul_le_mul_of_nonneg_left (hLogBound _ hOneLe (by nlinarith))
    (by positivity))) (show 0 ≤ 2 * y / (p : ℝ) ^ 3 by positivity)
  have t := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (t1.trans_eq (c := 24 * 10 ^ 6 * log p) (by field_simp; ring))
    (t2.trans_eq (c := 24 * 10 ^ 6 * log p) (by rw [mul_pow, div_pow, sq_sqrt hyPos.le]; field_simp; ring)))
    (hTermBound.trans_eq (c := 72 * 10 ^ 6 * log p ^ 2) (by rw [div_pow, sq_sqrt hyPos.le]; field_simp; ring)))
    (mul_le_mul_of_nonneg_left (sum_exp_posLog_divisible_le (p := p) hτ hw m₀) two_pos.le))
    (show 0 ≤ 48 * N₀ * (Fintype.card SL(2, ZMod p) : ℝ) ^ 2 by positivity)
  refine (add_le_add_right (le_of_eq_of_le ?_ t) _).trans ?_
  · simp only [mul_sum (Icc 1 m₀), ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp only [mul_zero, add_zero, sum_filter, mul_sum, ← sum_add_distrib] <;>
      exact sum_congr rfl fun x _ => by unfold jHeckeLogDistance; split_ifs <;> ring
  · have g : (0 : ℝ) ≤ N₀ * (Fintype.card SL(2, ZMod p) : ℝ) ^ 2 := by positivity
    push_cast
    linarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hL three_ne_zero) g, mul_le_mul_of_nonneg_left hL g,
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (show 2 ≤ 3 by omega)) g]

omit H hImPos12 hy in
theorem isBoundedAtImInfty_mul_discriminant_pow (h : AuxiliaryData c m₀ N₀ (i, y) A r b β n m R) (τ : ℍ) :
    (IsBoundedAtImInfty fun z => R ψ τ z * ModularForm.discriminant z ^ (10 ^ 8 * N₀)) ∧
      IsBoundedAtImInfty fun z => R ψ z τ * ModularForm.discriminant z ^ (10 ^ 8 * N₀) := by
  have k := fun j => HasShiftedQExpansion.isBounded_mul_disc_pow (a := 10 ^ 8 * N₀) (h.expansion j) (h.pole.trans_eq (by ring))
  simp only [h.ratio_eq_sum hψ, sum_mul]
  exact ⟨IsBigO.fun_sum fun j' _ => .fun_sum fun j _ => (IsBigO.const_mul_left (k j') _).congr_left fun z => (mul_assoc _ _ _).symm,
    IsBigO.fun_sum fun j' _ => .fun_sum fun j _ => (IsBigO.const_mul_left (k j) ((n : ℂ)⁻¹ * m ψ j j' * b j' τ)).congr_left fun z => by ring⟩

theorem size (hp : 37 ≤ p) (h : AuxiliaryData c m₀ N₀ (i, y) A r b β n m R) (τ₁ τ₂ : ℍ) :
    log ‖R ψ τ₁ τ₂‖ ≤ 10 ^ 30 * N₀ * (log⁺ ‖modularJ τ₁‖ + log⁺ ‖modularJ τ₂‖ + log p ^ 3) := by
  have O := (orbit_is_invariant_family hψ).1
  have hΔ : MDiff ModularForm.discriminant := CuspForm.discriminant.holo'
  obtain ⟨w, hw, h1⟩ := posLog_le_of_symmetric_family hp (fun g => R (doubleCosetAction ψ (g, 1)) τ₁) _ (fun g => ⟨(mdiff_auxiliary_both h (O _) τ₁).2.mul (hΔ.pow _),
    (isBoundedAtImInfty_mul_discriminant_pow (O _) h τ₁).1⟩) fun g γ z => by
      have := (h.hEquivariant _ 1 γ τ₁ z (O (g * SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ, 1))).1
      rwa [show γ.1.map ((↑) : ℤ → ZMod p) * doubleCosetAction ψ _ = _ from orbit_left_mul_cancel g (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)] at this
  obtain ⟨v, hvMem, h2⟩ := posLog_le_of_symmetric_family hp (fun k z => ∏ g, R (doubleCosetAction ψ (g, k)) z w) (10 ^ 8 * N₀ * Fintype.card SL(2, ZMod p))
    (fun k => ⟨(mdiff_finset_prod fun g _ => (mdiff_auxiliary_both h (O _) w).1).mul (hΔ.pow _),
      (IsBigO.finsetProd (s := univ) fun g _ => (isBoundedAtImInfty_mul_discriminant_pow (O (g, k)) h w).2).congr (fun z => by
        rw [prod_mul_distrib, prod_const, ← pow_mul, card_univ]) (by simp)⟩)
    fun k γ z => prod_congr rfl fun g _ => (h.hEquivariant _ γ 1 z w (O _)).2.trans (congrArg (R · z w) (LevelSubspace.right_mul_assoc _ _ _))
  have h3 := posLog_norm_prod_le H hImPos12 hy hψ hp h hvMem hw
  rw [Fintype.prod_prod_type_right] at h3
  replace h1 := h1 τ₂
  replace h2 := h2 τ₁
  rw [show doubleCosetAction ψ (1, 1) = ψ by simp [doubleCosetAction]] at h1
  have hCardPos : (0 : ℝ) < Fintype.card SL(2, ZMod p) := Nat.cast_pos.2 Fintype.card_pos
  push_cast at h1 h2
  generalize (Fintype.card SL(2, ZMod p) : ℝ) = G at *
  refine (le_max_right 0 _).trans (le_of_mul_le_mul_left (show G * G * log⁺ _ ≤ _ from ?_) (mul_pos hCardPos hCardPos))
  have g : (0 : ℝ) ≤ G * G * N₀ := by positivity
  linarith [mul_le_mul_of_nonneg_left h1 hCardPos.le, mul_nonneg g (posLog_nonneg (x := ‖modularJ τ₁‖)),
    mul_nonneg g (posLog_nonneg (x := ‖modularJ τ₂‖)), mul_nonneg g (pow_nonneg (log_natCast_nonneg p) 3)]

omit H hImPos12 hy hψ in
theorem auxiliary_result_of_weighted_input (hI : LargeGaloisImages.AuxiliaryFunctionExists) : LiftStatement := fun p _ i y hp hImPos12 hy => by
  obtain ⟨N, m₀, c, F, h0, h1, h2⟩ := hI p i y hp hImPos12 hy
  have H := fourier_family_of_subspace_conditions h0 h1 h2
  have ht : (i, y) ≠ 0 := fun e => absurd (Prod.mk.inj e).2 (by omega)
  have E := second_cusp_order_symmetries p _ _ _ c F hp ht H
  obtain ⟨r, b, β, n, m, R, h⟩ := core_assembly p _ _ _ c F _ hp ht H (fun ψ a => Fin.forall_fin_two.2 ⟨secondCuspOrder_zero_le (E ψ a).2 H hImPos12 hy a,
    (E ψ a).1.trans_le (secondCuspOrder_zero_le (E _ a.adjugate_map).2 H hImPos12 hy a.adjugate_map)⟩) le_rfl
  exact ⟨N, _, r, b, β, n, m, R, h.toCore, fun U τ₁ τ₂ a => exists_order_between_lo_and_convolve H a hImPos12 hy τ₁ τ₂ _
    (h.analyticOrder_ge_lattice_sum matrix_fourier_identities H a τ₁ τ₂) (h.vanishing_le_lattice_coeff_sum H hy (fun _ => H.scaled_second_chart_factor_smul) a τ₁ τ₂),
    fun U τ₁ τ₂ a => size H hImPos12 hy a hp h τ₁ τ₂⟩

end LargeGaloisImages.E
