/- Reading edition
Combines torsion ℘ separation and elliptic stabilizers to show that preserving all Fricke
values at τ puts g⁻¹τ in its principal congruence orbit for primes p ≥ 37.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicate
public import P.Consequences.M.MatrixAgreementByKernelCounting
public import P.Consequences.L.LatticeDiscriminantNonvanishingPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Reduction

variable {p : ℕ} [Fact p.Prime]

private lemma reduction_mul2 (g h : SL(2, ℤ)) :
    (g * h).1.map ((↑) : ℤ → ZMod p) = g.1.map ((↑) : ℤ → ZMod p) * h.1.map ((↑) : ℤ → ZMod p) := by
  exact Matrix.map_mul (L := g.1) (M := h.1) (f := Int.castRingHom (ZMod p))

private lemma reduction_one2 : (1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p) = 1 := by simp

private lemma reduction_inv_mul (g : SL(2, ℤ)) :
    (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← reduction_mul2, inv_mul_cancel, reduction_one2]

private lemma reduction_mul_inv (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [← reduction_mul2, mul_inv_cancel, reduction_one2]

private lemma reduction_mul_vec_injective (g : SL(2, ℤ)) {x y : Fin 2 → ZMod p}
    (h : g.1.map ((↑) : ℤ → ZMod p) *ᵥ x = g.1.map ((↑) : ℤ → ZMod p) *ᵥ y) : x = y := by
  have := congrArg ((g⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ ·) h
  simpa only [mulVec_mulVec, reduction_inv_mul, one_mulVec] using this

private lemma reduction_mul_vec_ne_zero (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0) :
    g.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 :=
  fun h0 => hWitness (reduction_mul_vec_injective g (h0.trans (mulVec_zero _).symm))

private lemma conjugate_mod_p_mul_vec (h₀ T : SL(2, ℤ)) (w : Fin 2 → ZMod p) :
    (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w =
      h₀.1.map ((↑) : ℤ → ZMod p) *ᵥ
        (T.1.map ((↑) : ℤ → ZMod p) *ᵥ ((h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w)) := by
  simp only [reduction_mul2, mulVec_mulVec, Matrix.mul_assoc]

private lemma conjugate_moves_up_to_sign (h₀ T : SL(2, ℤ))
    (hT : ∀ u : Fin 2 → ZMod p, u ≠ 0 →
      T.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧ T.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u)
    {w : Fin 2 → ZMod p} (hw : w ≠ 0) :
    (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w ≠ w ∧
      (h₀ * T * h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w ≠ -w := by
  have hu := reduction_mul_vec_ne_zero h₀⁻¹ hw
  have hw' : w = h₀.1.map ((↑) : ℤ → ZMod p) *ᵥ ((h₀⁻¹).1.map ((↑) : ℤ → ZMod p) *ᵥ w) := by
    rw [mulVec_mulVec, reduction_mul_inv, one_mulVec]
  rw [conjugate_mod_p_mul_vec]
  refine ⟨fun h => (hT _ hu).1 (reduction_mul_vec_injective h₀ (h.trans hw')), fun h => (hT _ hu).2 ?_⟩
  exact reduction_mul_vec_injective h₀ (h.trans (by rw [mulVec_neg, ← hw']))

private lemma zmod_nat_cast_ne_zero_of_pos_of_lt {n : ℕ} (hNPos43 : 0 < n) (hnp : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd hNPos43 h) (by omega)

end Reduction

section Algebra

private lemma quadratic_sum_zero_of_cube_eq {a b : ℂ} (hab : a ≠ b) (h : b ^ 3 = a ^ 3) :
    a ^ 2 + a * b + b ^ 2 = 0 := by
  have : (a - b) * (a ^ 2 + a * b + b ^ 2) = 0 := by linear_combination -h
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hab)

private lemma eq_one_of_three_of_cube_eq {a b c y : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : b ^ 3 = a ^ 3) (hc : c ^ 3 = a ^ 3) (hy : y ^ 3 = a ^ 3) : y = a ∨ y = b ∨ y = c := by
  by_contra hNonzero
  push Not at hNonzero
  have h1 := quadratic_sum_zero_of_cube_eq hab hb
  have h2 := quadratic_sum_zero_of_cube_eq hac hc
  have h3 := quadratic_sum_zero_of_cube_eq (Ne.symm hNonzero.1) hy
  have e1 : (b - c) * (a + b + c) = 0 := by linear_combination h1 - h2
  have e2 : (b - y) * (a + b + y) = 0 := by linear_combination h1 - h3
  have s1 := (mul_eq_zero.1 e1).resolve_left (sub_ne_zero.2 hbc)
  have s2 := (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 (Ne.symm hNonzero.2.1))
  exact hNonzero.2.2 (by linear_combination s2 - s1)

private lemma eq_one_of_two_of_sq_eq {a b y : ℂ} (hab : a ≠ b) (hb : b ^ 2 = a ^ 2) (hy : y ^ 2 = a ^ 2) :
    y = a ∨ y = b := by
  have s1 := (mul_eq_zero.1 (show (a - b) * (a + b) = 0 by linear_combination -hb)).resolve_left
    (sub_ne_zero.2 hab)
  rcases mul_eq_zero.1 (show (y - a) * (y + a) = 0 by linear_combination hy) with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h - s1)

private lemma cancel_mul_div {c d x y : ℂ} (hc : c ≠ 0) (hd : d ≠ 0) (h : c * x / d = c * y / d) :
    x = y :=
  mul_left_cancel₀ hc ((div_left_inj' hd).1 h)

end Algebra

section Elliptic

private noncomputable def upperHalfPlaneCubeRoot : ℍ :=
  mk ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2) (by
    have : ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2).im = √3 / 2 := by simp
    rw [this]; positivity)

private lemma rho_sq : (upperHalfPlaneCubeRoot : ℂ) ^ 2 = -1 - upperHalfPlaneCubeRoot := by
  have hs : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  change ((-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2) ^ 2 = -1 - (-1 + ((√3 : ℝ) : ℂ) * Complex.I) / 2
  linear_combination (((√3 : ℝ) : ℂ) ^ 2 / 4) * Complex.I_sq - (1 / 4) * hs

private lemma rho_ne_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : (upperHalfPlaneCubeRoot : ℂ) ≠ z := by
  intro h
  have := upperHalfPlaneCubeRoot.im_pos
  rw [← UpperHalfPlane.coe_im, h, hz] at this
  exact lt_irrefl _ this

private def rhoStabilizer : SL(2, ℤ) := ⟨!![0, -1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩

private lemma rho_stabilizer_fixes_rho : rhoStabilizer • upperHalfPlaneCubeRoot = upperHalfPlaneCubeRoot := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  have hNonzero : (upperHalfPlaneCubeRoot : ℂ) + 1 ≠ 0 := by
    intro h
    exact rho_ne_of_im_eq_zero (z := -1) (by simp) (by linear_combination h)
  simp [rhoStabilizer]
  field_simp
  linear_combination -rho_sq

private lemma mul_mem_lattice_of_periods {L : PeriodPair} {α : ℂ} (h₁ : α * L.ω₁ ∈ L.lattice)
    (h₂ : α * L.ω₂ ∈ L.lattice) {l : ℂ} (hl : l ∈ L.lattice) : α * l ∈ L.lattice := by
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.1 hl
  have : α * (m * L.ω₁ + n * L.ω₂) = m • (α * L.ω₁) + n • (α * L.ω₂) := by
    simp only [zsmul_eq_mul]; ring
  rw [this]
  exact add_mem (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)

private lemma eisenstein_sum_zero_of_symmetry {L : PeriodPair} {α β : ℂ} (n : ℕ) (hαβ : α * β = 1)
    (hα : ∀ l ∈ L.lattice, α * l ∈ L.lattice) (hβ : ∀ l ∈ L.lattice, β * l ∈ L.lattice)
    (hn : α ^ n ≠ 1) : L.G n = 0 := by
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun l => ⟨α * l, hα l l.2⟩
      invFun := fun l => ⟨β * l, hβ l l.2⟩
      left_inv := fun l => Subtype.ext (by
        change β * (α * l) = l; rw [← mul_assoc, mul_comm β, hαβ, one_mul])
      right_inv := fun l => Subtype.ext (by
        change α * (β * l) = l; rw [← mul_assoc, hαβ, one_mul]) }
  have hG : L.G n = (α ^ n)⁻¹ * L.G n := by
    unfold PeriodPair.G
    rw [← tsum_mul_left]
    conv_lhs => rw [← e.tsum_eq]
    refine tsum_congr fun l => ?_
    change ((α * l) ^ n)⁻¹ = _
    rw [mul_pow, mul_inv]
  have h1 : 1 - (α ^ n)⁻¹ ≠ 0 := sub_ne_zero.2 fun h => hn (inv_eq_one.1 h.symm)
  exact (mul_eq_zero.1 (show (1 - (α ^ n)⁻¹) * L.G n = 0 by linear_combination hG)).resolve_left h1

private lemma lattice_c4_rho_eq_zero : latticeC4 upperHalfPlaneCubeRoot = 0 := by
  have m1 : (1 : ℂ) ∈ (periodPairOf upperHalfPlaneCubeRoot).lattice := (periodPairOf upperHalfPlaneCubeRoot).ω₁_mem_lattice
  have hOmegaTwoMem : (upperHalfPlaneCubeRoot : ℂ) ∈ (periodPairOf upperHalfPlaneCubeRoot).lattice := (periodPairOf upperHalfPlaneCubeRoot).ω₂_mem_lattice
  have hRhoCube : (upperHalfPlaneCubeRoot : ℂ) ^ 3 = 1 := by linear_combination ((upperHalfPlaneCubeRoot : ℂ) - 1) * rho_sq
  have a1 : (upperHalfPlaneCubeRoot : ℂ) * (periodPairOf upperHalfPlaneCubeRoot).ω₁ ∈ (periodPairOf upperHalfPlaneCubeRoot).lattice := by
    change (upperHalfPlaneCubeRoot : ℂ) * 1 ∈ _; rw [mul_one]; exact hOmegaTwoMem
  have a2 : (upperHalfPlaneCubeRoot : ℂ) * (periodPairOf upperHalfPlaneCubeRoot).ω₂ ∈ (periodPairOf upperHalfPlaneCubeRoot).lattice := by
    change (upperHalfPlaneCubeRoot : ℂ) * upperHalfPlaneCubeRoot ∈ _; rw [← sq, rho_sq]; exact sub_mem (neg_mem m1) hOmegaTwoMem
  have hJNeZero7 : (-1 - upperHalfPlaneCubeRoot : ℂ) * (periodPairOf upperHalfPlaneCubeRoot).ω₁ ∈ (periodPairOf upperHalfPlaneCubeRoot).lattice := by
    change (-1 - upperHalfPlaneCubeRoot : ℂ) * 1 ∈ _; rw [mul_one]; exact sub_mem (neg_mem m1) hOmegaTwoMem
  have hConjS : (-1 - upperHalfPlaneCubeRoot : ℂ) * (periodPairOf upperHalfPlaneCubeRoot).ω₂ ∈ (periodPairOf upperHalfPlaneCubeRoot).lattice := by
    change (-1 - upperHalfPlaneCubeRoot : ℂ) * upperHalfPlaneCubeRoot ∈ _
    rw [show (-1 - upperHalfPlaneCubeRoot : ℂ) * upperHalfPlaneCubeRoot = 1 by linear_combination -rho_sq]; exact m1
  have h4 : (upperHalfPlaneCubeRoot : ℂ) ^ 4 ≠ 1 := by
    rw [show (upperHalfPlaneCubeRoot : ℂ) ^ 4 = upperHalfPlaneCubeRoot by linear_combination (upperHalfPlaneCubeRoot : ℂ) * hRhoCube]
    exact rho_ne_of_im_eq_zero (by simp)
  have hG := eisenstein_sum_zero_of_symmetry 4 (by linear_combination -rho_sq)
    (fun l hl => mul_mem_lattice_of_periods a1 a2 hl) (fun l hl => mul_mem_lattice_of_periods hJNeZero7 hConjS hl) h4
  simp [latticeC4, PeriodPair.g₂, hG]

private lemma lattice_c6_I_eq_zero : latticeC6 I = 0 := by
  have m1 : (1 : ℂ) ∈ (periodPairOf I).lattice := (periodPairOf I).ω₁_mem_lattice
  have hOmegaTwoMem : Complex.I ∈ (periodPairOf I).lattice := (periodPairOf I).ω₂_mem_lattice
  have a1 : Complex.I * (periodPairOf I).ω₁ ∈ (periodPairOf I).lattice := by
    change Complex.I * 1 ∈ _; rw [mul_one]; exact hOmegaTwoMem
  have a2 : Complex.I * (periodPairOf I).ω₂ ∈ (periodPairOf I).lattice := by
    change Complex.I * Complex.I ∈ _; rw [Complex.I_mul_I]; exact neg_mem m1
  have hJNeZero7 : -Complex.I * (periodPairOf I).ω₁ ∈ (periodPairOf I).lattice := by
    change -Complex.I * 1 ∈ _; rw [mul_one]; exact neg_mem hOmegaTwoMem
  have hConjS : -Complex.I * (periodPairOf I).ω₂ ∈ (periodPairOf I).lattice := by
    change -Complex.I * Complex.I ∈ _; rw [neg_mul, Complex.I_mul_I, neg_neg]; exact m1
  have h6 : Complex.I ^ 6 ≠ 1 := by
    rw [show Complex.I ^ 6 = -1 by rw [show 6 = 2 * 3 by rfl, pow_mul, Complex.I_sq]; norm_num]
    norm_num
  have hG := eisenstein_sum_zero_of_symmetry 6 (by rw [mul_neg, Complex.I_mul_I, neg_neg])
    (fun l hl => mul_mem_lattice_of_periods a1 a2 hl) (fun l hl => mul_mem_lattice_of_periods hJNeZero7 hConjS hl) h6
  simp [latticeC6, PeriodPair.g₃, hG]

private lemma lattice_j_zero_of_c4_zero {τ : ℍ} (h4 : latticeC4 τ = 0) : latticeJ τ = 0 := by
  simp [latticeJ, h4]

private lemma lattice_j_1728_of_c6_zero {τ : ℍ} (hΔ : latticeDiscriminant τ ≠ 0) (h6 : latticeC6 τ = 0) :
    latticeJ τ = 1728 := by
  have hD : latticeDiscriminant τ = latticeC4 τ ^ 3 / 1728 := by simp [latticeDiscriminant, h6]
  have h4 : latticeC4 τ ^ 3 ≠ 0 := fun h => hΔ (by rw [hD, h, zero_div])
  have hLatticeCNeZero : latticeC4 τ ≠ 0 := fun h => h4 (by rw [h]; ring)
  rw [latticeJ, hD]
  field_simp

private lemma modular_S_fixes_I : ModularGroup.S • I = I := by
  rw [modular_S_smul]
  apply UpperHalfPlane.ext
  simp [Complex.inv_I]

end Elliptic

section Fixed

variable {p : ℕ} [Fact p.Prime]

private lemma rho_stabilizer_mul_vec (u : Fin 2 → ZMod p) :
    rhoStabilizer.1.map ((↑) : ℤ → ZMod p) *ᵥ u = ![-u 1, u 0 + u 1] := by
  ext i; fin_cases i <;> simp [rhoStabilizer, mulVec, dotProduct, Fin.sum_univ_two]

private lemma modular_S_mul_vec (u : Fin 2 → ZMod p) :
    ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u = ![-u 1, u 0] := by
  ext i; fin_cases i <;> simp [ModularGroup.S, mulVec, dotProduct, Fin.sum_univ_two]

private lemma vec_eq_zero_of_coords_zero {u : Fin 2 → ZMod p} (h0 : u 0 = 0) (h1 : u 1 = 0) : u = 0 := by
  ext i; fin_cases i <;> simp [h0, h1]

private lemma rho_stabilizer_moves_up_to_sign (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    rhoStabilizer.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧ rhoStabilizer.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast zmod_nat_cast_ne_zero_of_pos_of_lt (n := 3) (by norm_num) (by omega)
  rw [rho_stabilizer_mul_vec]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -u 1 = u 0 := congrFun h 0
    have h1 : u 0 + u 1 = u 1 := congrFun h 1
    have hu0 : u 0 = 0 := by linear_combination h1
    exact vec_eq_zero_of_coords_zero hu0 (by linear_combination -h0 - hu0)
  · have h0 : -u 1 = -u 0 := congrFun h 0
    have h1 : u 0 + u 1 = -u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 3 * u 0 = 0 by linear_combination 2 * h0 + h1)).resolve_left h3
    exact vec_eq_zero_of_coords_zero hu0 (by linear_combination -h0 + hu0)

private lemma rho_stabilizer_sq_moves_up_to_sign (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    (rhoStabilizer * rhoStabilizer).1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧
      (rhoStabilizer * rhoStabilizer).1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast zmod_nat_cast_ne_zero_of_pos_of_lt (n := 3) (by norm_num) (by omega)
  rw [reduction_mul2, ← mulVec_mulVec, rho_stabilizer_mul_vec, rho_stabilizer_mul_vec]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -(u 0 + u 1) = u 0 := congrFun h 0
    have h1 : -u 1 + (u 0 + u 1) = u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 3 * u 0 = 0 by linear_combination -h0 + h1)).resolve_left h3
    exact vec_eq_zero_of_coords_zero hu0 (by linear_combination -h1 + hu0)
  · have h0 : -(u 0 + u 1) = -u 0 := congrFun h 0
    have h1 : -u 1 + (u 0 + u 1) = -u 1 := congrFun h 1
    have hu1 : u 1 = 0 := by linear_combination -h0
    exact vec_eq_zero_of_coords_zero (by linear_combination h1 - hu1) hu1

private lemma modular_S_moves_up_to_sign (hp : 5 ≤ p) (u : Fin 2 → ZMod p) (hu : u ≠ 0) :
    ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ u ∧
      ModularGroup.S.1.map ((↑) : ℤ → ZMod p) *ᵥ u ≠ -u := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast zmod_nat_cast_ne_zero_of_pos_of_lt (n := 2) (by norm_num) (by omega)
  rw [modular_S_mul_vec]
  refine ⟨fun h => hu ?_, fun h => hu ?_⟩
  · have h0 : -u 1 = u 0 := congrFun h 0
    have h1 : u 0 = u 1 := congrFun h 1
    have hu1 : u 1 = 0 :=
      (mul_eq_zero.1 (show 2 * u 1 = 0 by linear_combination -h0 - h1)).resolve_left h2
    exact vec_eq_zero_of_coords_zero (by linear_combination h1 + hu1) hu1
  · have h0 : -u 1 = -u 0 := congrFun h 0
    have h1 : u 0 = -u 1 := congrFun h 1
    have hu0 : u 0 = 0 :=
      (mul_eq_zero.1 (show 2 * u 0 = 0 by linear_combination h0 + h1)).resolve_left h2
    exact vec_eq_zero_of_coords_zero hu0 (by linear_combination h1 - hu0)

private lemma conjugate_fixes_image {h₀ T : SL(2, ℤ)} {σ τ : ℍ} (hh : h₀ • σ = τ) (hT : T • σ = σ) :
    (h₀ * T * h₀⁻¹) • τ = τ := by
  rw [mul_smul, mul_smul, inv_smul_eq_iff.2 hh.symm, hT, hh]

private lemma exists_congruence_lift_of_stabilizer_cover (hp : 37 ≤ p) (τ : ℍ) (g : SL(2, ℤ))
    (hNegOmegaTwoMem : Finset SL(2, ℤ)) (hcard : hNegOmegaTwoMem.card ≤ 3) (hfix : ∀ R ∈ hNegOmegaTwoMem, R • τ = τ)
    (hWitness : ∀ v : Fin 2 → ZMod p, v ≠ 0 → ∃ R ∈ hNegOmegaTwoMem,
      g.1.map ((↑) : ℤ → ZMod p) *ᵥ v = R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ∨
        g.1.map ((↑) : ℤ → ZMod p) *ᵥ v = -(R.1.map ((↑) : ℤ → ZMod p) *ᵥ v)) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ γ • τ = g⁻¹ • τ := by
  classical
  set S := hNegOmegaTwoMem.image fun R : SL(2, ℤ) => R.1.map ((↑) : ℤ → ZMod p) with hS
  have hSc : S.card ≤ 3 := Finset.card_image_le.trans hcard
  have hc : 2 * S.card * p + ({0} : Finset (Fin 2 → ZMod p)).card < p ^ 2 := by
    rw [Finset.card_singleton]
    have := Nat.mul_le_mul_right p hSc
    nlinarith
  obtain ⟨M, hM, hSignEq⟩ := eq_up_to_sign_of_pointwise_cover _ S _ hc fun v hv => by
    obtain ⟨R, hR, h⟩ := hWitness v (by simpa using hv)
    exact ⟨_, Finset.mem_image_of_mem _ hR, h⟩
  obtain ⟨R, hR, rfl⟩ := Finset.mem_image.1 hM
  have hFixConj : (g⁻¹ * R) • τ = g⁻¹ • τ := by rw [mul_smul, hfix R hR]
  have hinv := reduction_inv_mul (p := p) g
  rcases hSignEq with hg | hg
  · exact ⟨g⁻¹ * R, by rw [reduction_mul2, ← hg, hinv], hFixConj⟩
  · refine ⟨-(g⁻¹ * R), ?_, by rw [ModularGroup.SL_neg_smul, hFixConj]⟩
    have : (-(g⁻¹ * R)).1.map ((↑) : ℤ → ZMod p) = -((g⁻¹ * R).1.map ((↑) : ℤ → ZMod p)) := by
      ext i j; simp
    rw [this, reduction_mul2, show R.1.map _ = -(g.1.map _) by rw [hg, neg_neg], mul_neg, neg_neg, hinv]

end Fixed

private lemma eq_or_neg_of_torsion_wp_eq {p : ℕ} [Fact p.Prime] (hWpUnits2 : wpDifferenceUnits)
    {a b : Fin 2 → ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) {τ : ℍ} (h : torsionWeierstrassP p a τ = torsionWeierstrassP p b τ) :
    a = b ∨ a = -b := by
  by_contra hNonzero
  push Not at hNonzero
  exact (hWpUnits2 p a b ha hb hNonzero.1 hNonzero.2).1 τ h

private lemma torsion_wp_ne_of_ne_up_to_sign {p : ℕ} [Fact p.Prime] (hWpUnits2 : wpDifferenceUnits) {a b : Fin 2 → ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : b ≠ a ∧ b ≠ -a) (τ : ℍ) : torsionWeierstrassP p a τ ≠ torsionWeierstrassP p b τ :=
  (hWpUnits2 p a b ha hb (Ne.symm h.1) fun e => h.2 (by rw [e, neg_neg])).1 τ

private lemma fricke_eq_of_stabilizer {p : ℕ} [Fact p.Prime] (hFrickeInv2 : frickeInvariance) (k : Fin 3)
    {R : SL(2, ℤ)} {τ : ℍ} (hR : R • τ = τ) (v : Fin 2 → ZMod p) :
    frickeFunction k p (R.1.map ((↑) : ℤ → ZMod p) *ᵥ v) τ = frickeFunction k p v τ := by
  have := hFrickeInv2 k p R v τ
  rwa [hR] at this

theorem exists_congruence_lift_of_fricke_eq (hFrickeInv2 : frickeInvariance) (hWpUnits2 : wpDifferenceUnits) (hIndexJ : jSurjectiveOrbits)
    (hLatticeJ : latticeJEqJ) (hF : WeierstrassPFiberDescription) {p : ℕ} [Fact p.Prime] (hp : 37 ≤ p) (τ : ℍ)
    (g : SL(2, ℤ))
    (h : ∀ k v, v ≠ 0 →
      frickeFunction k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) τ = frickeFunction k p v τ) :
    ∃ γ : SL(2, ℤ), γ.1.map ((↑) : ℤ → ZMod p) = 1 ∧ γ • τ = g⁻¹ • τ := by
  classical
  have hΔ := lattice_discriminant_ne_zero hF τ
  have hpGeFive : 5 ≤ p := by omega
  by_cases h4 : latticeC4 τ = 0
  ·
    have h6 : latticeC6 τ ≠ 0 := fun h6 => hΔ (by simp [latticeDiscriminant, h4, h6])
    obtain ⟨h₀, hh₀⟩ := (hIndexJ.2 upperHalfPlaneCubeRoot τ).1 (by
      rw [← hLatticeJ, ← hLatticeJ, lattice_j_zero_of_c4_zero h4, lattice_j_zero_of_c4_zero lattice_c4_rho_eq_zero])
    obtain ⟨R, hNegOmegaOneMem⟩ : ∃ R, R = h₀ * rhoStabilizer * h₀⁻¹ := ⟨_, rfl⟩
    obtain ⟨R', hRDef2⟩ : ∃ R', R' = h₀ * (rhoStabilizer * rhoStabilizer) * h₀⁻¹ := ⟨_, rfl⟩
    have hR : R • τ = τ := hNegOmegaOneMem ▸ conjugate_fixes_image hh₀ rho_stabilizer_fixes_rho
    have hR' : R' • τ = τ :=
      hRDef2 ▸ conjugate_fixes_image hh₀ (by rw [mul_smul, rho_stabilizer_fixes_rho, rho_stabilizer_fixes_rho])
    have hRMapSq : R'.1.map ((↑) : ℤ → ZMod p) =
        R.1.map ((↑) : ℤ → ZMod p) * R.1.map ((↑) : ℤ → ZMod p) := by
      rw [← reduction_mul2, hNegOmegaOneMem, hRDef2]; congr 1; group
    refine exists_congruence_lift_of_stabilizer_cover hp τ g {1, R, R'} Finset.card_le_three ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro S (rfl | rfl | rfl)
      exacts [one_smul _ _, hR, hR']
    intro v hWitness
    have hA := conjugate_moves_up_to_sign h₀ rhoStabilizer (rho_stabilizer_moves_up_to_sign hpGeFive) hWitness
    have hB := conjugate_moves_up_to_sign h₀ (rhoStabilizer * rhoStabilizer) (rho_stabilizer_sq_moves_up_to_sign hpGeFive) hWitness
    rw [← hNegOmegaOneMem] at hA
    rw [← hRDef2] at hB
    have hAv : R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := reduction_mul_vec_ne_zero R hWitness
    have hMulVecNe : R'.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := reduction_mul_vec_ne_zero R' hWitness
    have hAB := conjugate_moves_up_to_sign h₀ rhoStabilizer (rho_stabilizer_moves_up_to_sign hpGeFive) hAv
    rw [← hNegOmegaOneMem, mulVec_mulVec, ← hRMapSq] at hAB
    have hFixVec : ∀ w : Fin 2 → ZMod p, ∀ T : SL(2, ℤ), T • τ = τ →
        torsionWeierstrassP p (T.1.map ((↑) : ℤ → ZMod p) *ᵥ w) τ ^ 3 = torsionWeierstrassP p w τ ^ 3 := fun w T hT =>
      cancel_mul_div h6 hΔ (fricke_eq_of_stabilizer hFrickeInv2 2 hT w)
    have hx := eq_one_of_three_of_cube_eq (torsion_wp_ne_of_ne_up_to_sign hWpUnits2 hWitness hAv hA τ) (torsion_wp_ne_of_ne_up_to_sign hWpUnits2 hWitness hMulVecNe hB τ)
      (torsion_wp_ne_of_ne_up_to_sign hWpUnits2 hAv hMulVecNe hAB τ) (hFixVec v R hR) (hFixVec v R' hR')
      (cancel_mul_div h6 hΔ (h 2 v hWitness))
    have hFixedPoints := reduction_mul_vec_ne_zero g hWitness
    rcases hx with hx | hx | hx
    · refine ⟨1, by simp, ?_⟩
      rw [reduction_one2, one_mulVec]
      exact eq_or_neg_of_torsion_wp_eq hWpUnits2 hFixedPoints hWitness hx
    · exact ⟨R, by simp, eq_or_neg_of_torsion_wp_eq hWpUnits2 hFixedPoints hAv hx⟩
    · exact ⟨R', by simp, eq_or_neg_of_torsion_wp_eq hWpUnits2 hFixedPoints hMulVecNe hx⟩
  by_cases h6 : latticeC6 τ = 0
  ·
    obtain ⟨h₀, hh₀⟩ := (hIndexJ.2 I τ).1 (by
      rw [← hLatticeJ, ← hLatticeJ, lattice_j_1728_of_c6_zero hΔ h6,
        lattice_j_1728_of_c6_zero (lattice_discriminant_ne_zero hF I) lattice_c6_I_eq_zero])
    obtain ⟨R, hNegOmegaOneMem⟩ : ∃ R, R = h₀ * ModularGroup.S * h₀⁻¹ := ⟨_, rfl⟩
    have hR : R • τ = τ := hNegOmegaOneMem ▸ conjugate_fixes_image hh₀ modular_S_fixes_I
    refine exists_congruence_lift_of_stabilizer_cover hp τ g {1, R} (Finset.card_le_two.trans (by norm_num)) ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro S (rfl | rfl)
      exacts [one_smul _ _, hR]
    intro v hWitness
    have hA := conjugate_moves_up_to_sign h₀ ModularGroup.S (modular_S_moves_up_to_sign hpGeFive) hWitness
    rw [← hNegOmegaOneMem] at hA
    have hAv : R.1.map ((↑) : ℤ → ZMod p) *ᵥ v ≠ 0 := reduction_mul_vec_ne_zero R hWitness
    have hLatticeCNeZero : latticeC4 τ ^ 2 ≠ 0 := pow_ne_zero 2 h4
    have hx := eq_one_of_two_of_sq_eq (torsion_wp_ne_of_ne_up_to_sign hWpUnits2 hWitness hAv hA τ)
      (cancel_mul_div hLatticeCNeZero hΔ (fricke_eq_of_stabilizer hFrickeInv2 1 hR v)) (cancel_mul_div hLatticeCNeZero hΔ (h 1 v hWitness))
    have hFixedPoints := reduction_mul_vec_ne_zero g hWitness
    rcases hx with hx | hx
    · refine ⟨1, by simp, ?_⟩
      rw [reduction_one2, one_mulVec]
      exact eq_or_neg_of_torsion_wp_eq hWpUnits2 hFixedPoints hWitness hx
    · exact ⟨R, by simp, eq_or_neg_of_torsion_wp_eq hWpUnits2 hFixedPoints hAv hx⟩
  ·
    refine exists_congruence_lift_of_stabilizer_cover hp τ g {1} (by simp) (by simp) fun v hWitness => ⟨1, by simp, ?_⟩
    rw [reduction_one2, one_mulVec]
    exact eq_or_neg_of_torsion_wp_eq hWpUnits2 (reduction_mul_vec_ne_zero g hWitness) hWitness
      (cancel_mul_div (mul_ne_zero h4 h6) hΔ (h 0 v hWitness))

end ArithmeticResults
