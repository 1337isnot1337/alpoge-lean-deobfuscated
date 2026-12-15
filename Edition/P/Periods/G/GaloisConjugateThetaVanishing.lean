/- Reading edition
Shows that a homogeneous polynomial vanishes on theta values for Ω exactly when it
vanishes on Galois-conjugated values for Ω′. Roots of unity and proportional coordinate
vectors transport the vanishing.
-/

import P.Periods.G.GaloisConjugateThetaConstants
import P.Periods.T.ThetaTraceAndHomogeneousRelations
import P.Periods.T.ThetaRelationsFromHigherLevelValues
import P.Periods.T.ThetaLevelLiftExtensionDegree

namespace PeriodLatticeRealization

open Transcendence.K Matrix ArithmeticCore.AbelianHeights2 MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {K : Type} [Field K] {i s : K →+* ℂ} [NumberField K]

omit [NumberField K] in
private theorem exists_preimage_root_of_unity {N : ℕ} (N₀ : N ≠ 0) {ξ : K} (hξ : IsPrimitiveRoot ξ N) (s : K →+* ℂ) {u : ℂ}
    (hu : u ^ N = 1) : ∃ x, s x = u := by
  have : NeZero N := ⟨N₀⟩
  obtain ⟨j, -, hj⟩ := (hξ.map_of_injective s.injective).eq_pow_of_pow_eq_one hu
  exact ⟨ξ ^ j, by rw [map_pow, hj]⟩

private theorem isPrimitiveRoot_exp_inv_sq3 (M₀ : M ≠ 0) : IsPrimitiveRoot (ex (1 / M ^ 2)) (2 * M ^ 2) := by
  convert Complex.isPrimitiveRoot_exp (2 * M ^ 2) (by positivity) using 1
  rw [ex]
  push_cast
  congr 1
  ring

omit [NumberField K] in
private theorem LatticeDescription.mul_comp_perm {ι : Type} {y : ι → K} {v : ι → ℂ} (h : LatticeDescription s y v) (σ : ι → ι)
    (e : ι → K) : LatticeDescription s (fun c => e c * y (σ c)) fun c => s (e c) * v (σ c) := by
  obtain ⟨κ, hKappaNorm, rfl⟩ := h
  exact ⟨κ, hKappaNorm, funext fun c => by simp [mul_left_comm]⟩

private theorem homogeneous_vanishing_iff_conjugate (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (hM : twiceFactorialPeriodBound g ∣ M) (hn : n.Coprime M)
    (root : ∀ u : ℂ, u ^ (2 * M ^ 2) = 1 → ∃ x, s x = u) (h : CellAssignment Ω) (h' : CellAssignment Ω') {y : ThetaCharacteristic g M → K}
    (hy : LatticeDescription s y (scaledPhaseCorrectedTheta M n Ω 0)) (hy' : LatticeDescription s y (scaledPhaseCorrectedTheta M n Ω' 0))
    {G : MvPolynomial (ThetaCharacteristic g M) ℂ} (hG : G.IsHomogeneous k) :
    (∀ z, eval (scaledPhaseCorrectedTheta M n Ω z) G = 0) ↔ ∀ z, eval (scaledPhaseCorrectedTheta M n Ω' z) G = 0 := by
  obtain ⟨σ, ε, hε, -, -, hBound⟩ := exists_galois_permutation_thetaConstants (g := g) M₀ h₄ hn
  have ε₀ (c) : ε c ≠ 0 := ne_zero_pow M₀ (hε c ▸ one_ne_zero)
  choose e he using fun c => root (ε (σ.symm c))⁻¹ (by
    rw [inv_pow, show 2 * M ^ 2 = M * (2 * M) by ring, pow_mul, hε, one_pow, inv_one])
  have rep {W} (hW : CellAssignment W) (r : LatticeDescription s y (scaledPhaseCorrectedTheta M n W 0)) :
      LatticeDescription s (fun c => e c * y (σ.symm c)) (thetaConstant M W) := by
    convert r.mul_comp_perm σ.symm e using 1
    funext c
    rw [he, hBound _ _ _ hW, inv_mul_cancel_left₀ (ε₀ _), σ.apply_symm_apply, thetaConstant]
  have ev {W} (hW : CellAssignment W) (z) : eval (scaledPhaseCorrectedTheta M n W z) G =
      eval (thetaSeries M W z) (aeval (fun c => C (ε c) * X (σ c)) G) := by
    rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    simp only [RingHom.coe_coe, ← AlgHom.comp_apply, comp_aeval, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, ← hBound _ _ _ hW]
  simp only [ev h, ev h']
  exact theta_vanishing_iff_of_same_constants s M₀ h₄ hM (root _ (isPrimitiveRoot_exp_inv_sq3 M₀).pow_eq_one) h h' (rep h hy) (rep h' hy')
    (hG.aeval _ fun c => isHomogeneous_C_mul_X _ _)

omit [NumberField K] in
private theorem LatticeDescription.of_same_embedding {ι : Type} {x y : ι → K} {v w : ι → ℂ} (hx : LatticeDescription i x v)
    (hy : LatticeDescription i y v) (v₀ : v ≠ 0) (hw : LatticeDescription s x w) : LatticeDescription s y w := by
  obtain ⟨κ, hKappaNorm, e⟩ := hx
  obtain ⟨μ, -, e'⟩ := hy
  obtain ⟨ν, hNuMem, rfl⟩ := hw
  obtain ⟨c, hc⟩ := Function.ne_iff.1 v₀
  have x₀ : x c ≠ 0 := fun k => hc (by simp [e, k])
  have y₀ : y c ≠ 0 := fun k => hc (by simp [e', k])
  have k (d) : x d = x c / y c * y d := by
    have e₁ : κ * i (x c) = μ * i (y c) := congrFun (e.symm.trans e') c
    have e₂ : κ * i (x d) = μ * i (y d) := congrFun (e.symm.trans e') d
    rw [div_mul_eq_mul_div, eq_div_iff y₀]
    refine i.injective (mul_left_cancel₀ hKappaNorm ?_)
    rw [map_mul, map_mul]
    linear_combination i (y c) * e₂ - i (y d) * e₁
  refine ⟨ν * s (x c / y c), mul_ne_zero hNuMem ((map_ne_zero s).2 (div_ne_zero x₀ y₀)), funext fun d => ?_⟩
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  rw [k d, map_mul, mul_assoc]

theorem theta_vanishing_iff_galois_conjugate (M₀ : M ≠ 0) (hM : levelBound5 g ∣ M) {ζ : K} (hi : i ζ = ex (2 / M ^ 2))
    (hs : s ζ = ex (2 / M ^ 2) ^ n) (h : CellAssignment Ω) (h' : CellAssignment Ω') {y : ThetaCharacteristic g M → K}
    (hy : LatticeDescription i y (thetaConstant M Ω)) (hy' : LatticeDescription s y (scaledPhaseCorrectedTheta M n Ω' 0))
    {G : MvPolynomial (ThetaCharacteristic g M) K} (hG : G.IsHomogeneous k) :
    (∀ z, eval₂ i (thetaSeries M Ω z) G = 0) ↔ ∀ z, eval₂ s (scaledPhaseCorrectedTheta M n Ω' z) G = 0 := by
  obtain rfl | k₀ := eq_or_ne k 0
  · rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hG.totalDegree_le)]
    simp
  have hS : reductionConstant g ∣ M := (dvd_mul_right _ _).trans hM
  have h₄ : 4 ∣ M := ((pow_dvd_pow 2 (show 2 ≤ g + 4 by omega)).mul_right _).trans hS
  have hL := Nat.le_of_dvd (Nat.pos_of_ne_zero M₀) hS
  have N₀ : M * k ≠ 0 := mul_ne_zero M₀ k₀
  obtain ⟨_, hm⟩ := exists_bounded_extension_theta_lift hL h₄ k₀
  obtain ⟨L, _, _, _, ⟨_, j, w, _, ⟨ξ, hξ⟩, hw⟩, r₁, r₂, _⟩ := hm Ω h K i y (hy.imp fun _ k => k.2)
  dsimp only at r₁ r₂
  subst r₂
  rw [r₁] at hw
  obtain ⟨t, rfl⟩ : ∃ t : L →+* ℂ, t.comp (algebraMap K L) = s := by
    let _ := s.toAlgebra
    have : Algebra.IsAlgebraic K L := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : L →ₐ[K] ℂ).comp_algebraMap⟩
  have p : IsPrimitiveRoot ξ (2 * (M * k) ^ 2) :=
    .of_map_of_injective (hξ ▸ isPrimitiveRoot_exp_inv_sq3 N₀) j.injective
  have root (r : L →+* ℂ) (u : ℂ) (hu : u ^ (2 * (M * k) ^ 2) = 1) := exists_preimage_root_of_unity (by positivity) p r hu
  obtain ⟨η, m, hm, hj, ht⟩ := exists_primitive_root_images N₀ j t ⟨_, p.pow (by positivity) rfl⟩
  have e : ex (2 / (M * k : ℕ) ^ 2) ^ k ^ 2 = ex (2 / M ^ 2) := by
    have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    rw [ex, ex, ← Complex.exp_nat_mul]
    push_cast
    congr 1
    field_simp
  have e₁ : η ^ k ^ 2 = algebraMap K L ζ := j.injective (by rw [map_pow, hj, e]; exact hi.symm)
  have e₂ : n ≡ m [MOD M ^ 2] := by
    rw [(isPrimitiveRoot_level_sq_exp M₀).eq_orderOf,
      ← ((isPrimitiveRoot_level_sq_exp M₀).isOfFinOrder (by positivity)).pow_eq_pow_iff_modEq, ← hs, RingHom.comp_apply,
      ← e₁, map_pow, ht, pow_right_comm, e]
  rw [twisted_theta_congr_mod_level_sq M₀ e₂] at hy' ⊢
  choose φ hφ using fun b : ThetaCharacteristic g (M * k) => root j _ (theta_phase_pow_eq_one2 b)
  have hPhiEval := hw.mul_comp_perm id φ
  simp only [hφ, id, thetaNullValue, ← theta_constant_eq_phase_mul_char h.1] at hPhiEval
  obtain ⟨W, hW, hWBound⟩ := exists_conjugate_theta_point (hL.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero k₀)))
    (h₄.mul_right k) hj ht h hPhiEval
  obtain ⟨x, hx⟩ := exists_theta_relation_test_vectors M₀ h₄ k₀ η fun c => φ c * w c
  obtain ⟨x₁, x₂⟩ := hx j 1 _ (Nat.coprime_one_left _) (by rw [pow_one, hj]) h (by rw [twisted_theta_one_eq_thetaSeries h]; exact hPhiEval)
  obtain ⟨x₃, x₄⟩ := hx t m W hm ht hW hWBound
  simp only [twisted_theta_one_eq_thetaSeries h] at x₁ x₂
  have v₀ : thetaSeries M Ω 0 ≠ 0 := fun k => by
    obtain ⟨d, d₀, hd⟩ := exists_common_theta_series_factor (M := M) h 0
    refine trivialAbelianVariety_ne_zero h (even_iff_two_dvd.2 (dvd_trans ⟨2, rfl⟩ h₄)) M₀ 0 (funext fun b => ?_)
    have := hd b
    rw [show remaining_condition Ω (0 : V (Fin g)) = 0 by simpa using periodMap_smul 0 0, k] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero d₀ (ex_ne_zero2 _))
  have ev (r : L →+* ℂ) (a) : eval (r ∘ x a) (map (r.comp (algebraMap K L)) G) = 0 ↔
      eval₂ (algebraMap K L) (x a) G = 0 := by
    rw [← eval₂_eq_eval_map, ← eval₂_comp_left, map_eq_zero]
  simp only [eval₂_eq_eval_map]
  rw [x₂ _ (hG.map _), ← homogeneous_vanishing_iff_conjugate (y := algebraMap K L ∘ y) M₀ h₄ ((dvd_mul_left _ _).trans hM)
    (hm.coprime_mul_right_right) (fun u hu => root t u (by
      rw [show 2 * (M * k) ^ 2 = 2 * M ^ 2 * k ^ 2 by ring, pow_mul, hu, one_pow])) hW h'
    (x₁.of_same_embedding (y := algebraMap K L ∘ y) hy v₀ x₃) hy' (hG.map _), x₄ _ (hG.map _)]
  simp only [ev]

end PeriodLatticeRealization
