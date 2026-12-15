/- Reading edition
Proves theta value identities and that points with large imaginary part lie in the upper
half-plane, and derives rationality constraints from periodicity of functions on it.
-/

import P.Siegel.G.GaloisTorsionFieldStatements
import P.Siegel.N.NormalizedConjugateThetaExistence
set_option autoImplicit false

noncomputable section
namespace Siegel2.uniformHeightOrSubspace.R
open Matrix Complex Filter Topology Siegel2.GaloisActionOnDomainPoints
open Siegel2.AnalyticUniformization (upperHalf)
variable {g : ℕ}

theorem theta_eq_shifted (l : ℕ) (τ : CoordinateFamily g) (a : AuxVar2 g) : hShiftIndep2 (2 * l) τ a = complexEquality τ (((4 * l : ℕ) : ℂ)⁻¹ • matrixCentralizer a) := by
  rw [← theta_rational_eq2, hShiftIndep2]; congr 1; ext i; push_cast; ring
theorem eventually_mem_upperHalfPlane_comap_im : ∀ᶠ u in comap im atTop, u ∈ upperHalf := (eventually_gt_atTop (0 : ℝ)).comap im
theorem comap_im_atTop_neBot : (comap im atTop).NeBot := Filter.NeBot.comap_of_surj inferInstance im_surjective
theorem exp_asymptotic_shift_integrality {f : ℂ → ℂ} {q : ℚ} (h : hasExpAsymptotic f q) (n : ℕ) {a : ℂ} (H : ∀ u ∈ upperHalf, f u = ex a * f (u + n)) :
    ∃ w : ℤ, a + q * n = w := by
  obtain ⟨c, hc, h⟩ := h
  have := comap_im_atTop_neBot
  have h1 : Tendsto (fun u : ℂ => u + n) (comap im atTop) (comap im atTop) :=
    tendsto_comap_iff.2 (tendsto_comap.congr fun u => by simp)
  have h2 := (h.comp h1).const_mul (ex (a + q * n))
  refine exists_int_of_ex_eq_one (mul_right_cancel₀ hc ((tendsto_nhds_unique_of_eventuallyEq h2 h ?_).trans (one_mul c).symm))
  filter_upwards [eventually_mem_upperHalfPlane_comap_im] with u hu
  have := ex_ne_zero (q * n)
  rw [Function.comp, H u hu, mul_add, ex_add, ex_add]; field_simp

theorem theta_matrix_congruence_shift (l1 : coefficientNorm2) (routing_lower_bound : GramDeterminantBounds) : UnipotentMonodromyCongruence := by
  rintro g M ⟨hLevelCondition, ⟨𝒯, ⟨hM, -⟩, -⟩, -⟩ c₀ τ z R e l s₀ N s hl hParameter - - hR hECondition hScaleCondition hτ hz hN ha
  obtain ⟨N₀, hREqOneAdd⟩ : ∃ N₀, R.1 = 1 + N₀ := ⟨R.1 - 1, by abel⟩
  have hχ := ratIndicator_invariant_of_level_two l1 (N := 2) (Or.inl hR)
  rw [hREqOneAdd, add_sub_cancel_left] at hECondition hScaleCondition ⊢
  have hH : ∀ u ∈ upperHalf, ∀ n : ℕ, u + n ∈ upperHalf := fun u hu n => by simpa [upperHalf] using hu
  have it : ∀ u ∈ upperHalf, ∀ n : ℕ, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ y, complexEquality (τ u) y =
      κ * complexEquality (τ (u + (n * e : ℕ))) (y + (n : ℂ) • hMem8 N₀ *ᵥ y) := fun u hu n => by
    induction n with
    | zero => exact ⟨1, one_ne_zero, by simp⟩
    | succ n ih =>
      obtain ⟨κ, hκ, h⟩ := ih
      obtain ⟨a, -, b, -⟩ := hτ _ (hH u hu (n * e))
      obtain ⟨κ', hκ', h'⟩ := theta_transform_exists_scalar l1 routing_lower_bound R a hχ
      refine ⟨κ * κ', mul_ne_zero hκ hκ', fun y => ?_⟩
      rw [h, h', ← b, mul_assoc, hREqOneAdd, map_add, map_one, add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec,
        ← map_mul, hECondition, map_zero, zero_mulVec, smul_zero, add_zero, Nat.cast_succ n, add_smul, one_smul, add_assoc y,
        add_assoc u]
      congr 4; push_cast; ring
  obtain ⟨j, hj⟩ := exp_asymptotic_shift_integrality hz e (a := 0) fun u hu => by rw [ex_zero, one_mul, (hτ u hu).2.2.2]
  obtain ⟨M', rfl⟩ : ∃ M', M = 4 * M' := (Dvd.dvd.trans ⟨4, rfl⟩ hLevelCondition : 4 ∣ M)
  have hCastLNeZero : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hCastMPrimeNeZero : (M' : ℂ) ≠ 0 := by exact_mod_cast (by omega : M' ≠ 0)
  have := Fact.mk hl
  have nz : ∀ n : ℕ, 0 < n → n < l → (n : ZMod l) ≠ 0 := fun n a b h =>
    absurd (Nat.le_of_dvd a ((ZMod.natCast_eq_zero_iff _ _).1 h)) (by omega)
  have h2 : (2 : ZMod l) ≠ 0 := by exact_mod_cast nz 2 two_pos (by omega)
  set W := s • N₀ - (-(2 * j)) • N with hW
  have key : ∀ a : AuxVar2 g, ((toFamily2 (W *ᵥ a) a : ℤ) : ZMod l) = 0 := fun a => by
    obtain ⟨η, D, k, q, hD, hq, hKCondition, b, t, ht, hQ⟩ := ha a
    set X := (4 : ℤ) • a + (2 * l : ℤ) • η with hX
    obtain ⟨w, hw⟩ := exp_asymptotic_shift_integrality hq (2 * (4 * M') ^ 2 * l * e) (a := M' ^ 2 * toFamily2 (N₀ *ᵥ X) X / l) fun u hu => by
      obtain ⟨κ, hκ, h⟩ := it u hu (2 * (4 * M') ^ 2 * l)
      have hTauConsequence := theta_datum l1 (hτ _ (hH u hu (2 * (4 * M') ^ 2 * l * e))).1
      have hy := natCast_smul_inv_mem hM fun j => ((c₀ j : ℕ) : ℤ)
      have e1 : ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • hMem8 N₀ *ᵥ (((4 * l : ℕ) : ℂ)⁻¹ • matrixCentralizer X) =
          (2 : ℂ) • ((4 * M' ^ 2 : ℕ) : ℂ) • matrixCentralizer (N₀ *ᵥ X) := by
        rw [mulVec_smul, intToComplex_mulVec_cast, smul_smul, smul_smul]; congr 1; push_cast; field_simp
      have e2 : ∀ y : SymplecticIndex g → ℂ, ((2 * (4 * M') ^ 2 * l : ℕ) : ℂ) • y =
          (2 * (4 * M' : ℕ) : ℂ) • (l : ℂ) • ((4 * M' : ℕ) : ℂ) • y := fun y => by
        rw [smul_smul, smul_smul]; congr 1; push_cast; ring
      simp only [modular_uniform_below_budget, theta_eq_shifted, theta_eq_phase_mul_constant]
      rw [h, h, mul_div_mul_left _ _ hκ, e1, hTauConsequence.theta_add_two_smul_lattice (nsmul_mem_lattice _ (cast_mem_lattice _)), e2,
        hTauConsequence.remaining_condition hy (nsmul_mem_lattice l (smul_mulVec_mem_lattice _ hy)), mul_div_assoc, form_smul_left, form_smul_right, logDeriv2, intToComplex_mulVec_cast, intCast_dotProduct]
      congr 2
      rw [toFamily2]; generalize (N₀ *ᵥ X) ⬝ᵥ _ = p
      push_cast; field_simp
    have hDerivComplex : (D : ℂ) * q = k * s₀ := by exact_mod_cast hKCondition
    have e1 : D * M' ^ 2 * toFamily2 (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j = D * l * w := by
      have : (D * M' ^ 2 * toFamily2 (N₀ *ᵥ X) X + 32 * M' ^ 2 * l ^ 2 * k * j : ℂ) = D * l * w := by
        push_cast at hw; field_simp at hw
        linear_combination D * hw - 32 * M' ^ 2 * l ^ 2 * k * hj - 32 * M' ^ 2 * l ^ 2 * e * hDerivComplex
      exact_mod_cast this
    have e2 : t * M' ^ 2 * (s * toFamily2 (N₀ *ᵥ X) X + 32 * j * toFamily2 (N *ᵥ a) a) = l * (w * t * s - 32 * M' ^ 2 * j * b) :=
      mul_left_cancel₀ (by exact_mod_cast hD.ne' : (D : ℤ) ≠ 0) (by
        linear_combination t * s * e1 - 32 * M' ^ 2 * j * hQ)
    have hCastEqMod := congrArg (Int.cast : ℤ → ZMod l) e2
    have hQuadXMod : ((toFamily2 (N₀ *ᵥ X) X : ℤ) : ZMod l) = 16 * toFamily2 (N₀ *ᵥ a) a := by
      simp only [hX, toFamily2, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat]
      ring
    have hQuadWExpand : toFamily2 (W *ᵥ a) a = s * toFamily2 (N₀ *ᵥ a) a + 2 * j * toFamily2 (N *ᵥ a) a := by
      simp only [hW, toFamily2, sub_mulVec, smul_mulVec, sub_dotProduct, smul_dotProduct, smul_eq_mul]; ring
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, Int.cast_ofNat, Int.cast_pow, hQuadXMod,
      zero_mul] at hCastEqMod
    have ht' : (t : ZMod l) ≠ 0 := fun h => ht ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero ht' (pow_ne_zero 2 (nz M' (by omega) (by omega))))
      (pow_ne_zero 4 h2)) ?_
    rw [hQuadWExpand]; push_cast; linear_combination hCastEqMod
  set S := Wᵀ * J (Fin g) ℤ with hS
  have s1 : ∀ a : AuxVar2 g, ((a ⬝ᵥ S *ᵥ a : ℤ) : ZMod l) = 0 := fun a => by
    rw [← key a, toFamily2, hS, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
  have s2 : S - Sᵀ = (2 * j) • (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) := by
    have : N₀ᵀ * J (Fin g) ℤ = -(J (Fin g) ℤ * N₀) := eq_neg_of_add_eq_zero_left hScaleCondition
    simp only [hS, hW, transpose_mul, transpose_transpose, J_transpose, transpose_sub, transpose_smul, sub_mul,
      smul_mul_assoc, neg_mul, mul_neg, neg_neg, transpose_neg, this]
    module
  have hSModZero : rho2 l S = 0 := by
    ext i i'
    have a1 := s1 (Pi.single i 1)
    have a2 := s1 (Pi.single i' 1)
    have a3 := s1 (Pi.single i 1 + Pi.single i' 1)
    have hEntryEqMod := congrArg (Int.cast : ℤ → ZMod l) (congrFun (congrFun s2 i) i')
    rw [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hN i i')] at hEntryEqMod
    simp only [mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct, mulVec_single_one, one_mul, col_apply,
      Int.cast_add, Matrix.sub_apply, transpose_apply, Int.cast_sub] at a1 a2 a3 hEntryEqMod
    refine mul_left_cancel₀ h2 ?_
    rw [reduceMod_apply, Matrix.zero_apply]
    linear_combination a3 - a1 - a2 + hEntryEqMod
  refine ⟨-(2 * j), fun i i' => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩
  have hSJModZero : rho2 l (S * J (Fin g) ℤ) = 0 := by rw [map_mul, hSModZero, zero_mul]
  rw [hS, mul_assoc, J_squared, mul_neg, mul_one, map_neg, neg_eq_zero] at hSJModZero
  exact congrFun (congrFun hSJModZero i') i

end Siegel2.uniformHeightOrSubspace.R
