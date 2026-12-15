/- Reading edition
Shows monomial symmetries of the theta null cone form a finite group with an explicit
cardinality bound. Shows a modular-type transformation of characteristics induces such a
monomial symmetry.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.T.ThetaNormRatioBound
import P.AdditionalResults.G.GaloisEquivarianceOfThetaCoordinates
import P.AdditionalResults.T.ThetaNullConeDefinitions

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K.IsFormulaDefinable

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
variable {M M' : End ℂ (LayeredIndex (Fin g) r → ℂ)}

theorem IsThetaMonomialAction.one2 : IsThetaMonomialAction (1 : End ℂ (LayeredIndex (Fin g) r → ℂ)) :=
  ⟨⟨1, fun _ => 1, fun _ => one_pow _, fun _ _ h => h, fun _ _ => (one_mul _).symm⟩, fun _ h => h⟩

theorem IsThetaMonomialAction.mul (h : IsThetaMonomialAction M) (h' : IsThetaMonomialAction M') : IsThetaMonomialAction (M * M') := by
  obtain ⟨⟨π, ε, a, b, c⟩, d⟩ := h
  obtain ⟨⟨π', ε', a', b', c'⟩, d'⟩ := h'
  refine ⟨⟨π.trans π', fun x => ε x * ε' (π x), fun x => by rw [mul_pow, a, a', one_mul],
    fun x y k => b' _ _ (b _ _ k), fun y x => ?_⟩, fun y k => d _ (d' _ k)⟩
  rw [End.mul_apply, c, c', mul_assoc, Equiv.trans_apply]

theorem IsThetaMonomialAction.norm (z : r ≠ 0) (h : IsThetaMonomialAction M) (y) : ‖M y‖ = ‖y‖ := by
  obtain ⟨⟨π, ε, a, -, c⟩, -⟩ := h
  have k : ∀ b, ‖M y b‖ = ‖y (π b)‖ := fun b => by
    rw [c, norm_mul, Complex.norm_eq_one_of_pow_eq_one (a b) (by positivity), one_mul]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_)
  · rw [k]; exact norm_le_pi_norm y _
  · rw [← π.apply_symm_apply b, ← k]; exact norm_le_pi_norm _ _

theorem IsThetaMonomialAction.denseNonvanishing_of_map (h : IsThetaMonomialAction M) {y} (k : HoldsOnEveryCoset (M y · ≠ 0)) : HoldsOnEveryCoset (y · ≠ 0) := by
  obtain ⟨⟨π, ε, -, a, c⟩, -⟩ := h
  intro b
  obtain ⟨b', h1, h2⟩ := k (π.symm b)
  refine ⟨π b', by simpa only [Equiv.apply_symm_apply] using a _ _ h1, ?_⟩
  rw [c] at h2
  exact right_ne_zero_of_mul h2

theorem finite_monomial_symmetries_card_le (z : r ≠ 0) : {M : End ℂ (LayeredIndex (Fin g) r → ℂ) | IsThetaMonomialAction M}.Finite ∧
    {M : End ℂ (LayeredIndex (Fin g) r → ℂ) | IsThetaMonomialAction M}.ncard ≤ (r ^ g * r ^ g * (2 * r ^ 2)) ^ (r ^ g * r ^ g) := by
  have n0 : 2 * r ^ 2 ≠ 0 := by positivity
  have : NeZero (2 * r ^ 2) := ⟨n0⟩
  have hζ := Complex.isPrimitiveRoot_exp _ n0
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (2 * r ^ 2 : ℕ))
  let F : (LayeredIndex (Fin g) r → LayeredIndex (Fin g) r × Fin (2 * r ^ 2)) → End ℂ (LayeredIndex (Fin g) r → ℂ) := fun p =>
    LinearMap.pi fun b => ζ ^ ((p b).2 : ℕ) • LinearMap.proj (p b).1
  have s : {M : End ℂ (LayeredIndex (Fin g) r → ℂ) | IsThetaMonomialAction M} ⊆ F '' Set.univ := by
    rintro M ⟨⟨π, ε, a, -, c⟩, -⟩
    choose i h1 h2 using fun b => hζ.eq_pow_of_pow_eq_one (a b)
    refine ⟨fun b => (π b, ⟨i b, h1 b⟩), trivial, LinearMap.ext fun y => funext fun b => ?_⟩
    simp [F, c, h2]
  refine ⟨(Set.finite_univ.image F).subset s, (Set.ncard_le_ncard s (Set.finite_univ.image F)).trans
    ((Set.ncard_image_le Set.finite_univ).trans_eq ?_)⟩
  simp [Set.ncard_univ]

theorem IsThetaMonomialAction.inv2 (z : r ≠ 0) (h : IsThetaMonomialAction M) : ∃ M', IsThetaMonomialAction M' ∧ M' * M = 1 := by
  have p : ∀ n : ℕ, IsThetaMonomialAction (M ^ n) := fun n => by
    induction n with
    | zero => exact pow_zero M ▸ IsThetaMonomialAction.one2
    | succ n k => exact pow_succ M n ▸ k.mul h
  obtain ⟨i, j, e, k⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => M ^ n)
    p (finite_monomial_symmetries_card_le z).1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt e
  refine ⟨M ^ t, p t, LinearMap.ext fun y => ?_⟩
  have e1 : (M ^ i) ((M ^ t * M) y - y) = 0 := by
    rw [map_sub, ← End.mul_apply, ← pow_succ, ← pow_add, ← add_assoc, ← k, sub_self]
  have e2 := (p i).norm z ((M ^ t * M) y - y)
  rw [e1, norm_zero] at e2
  exact sub_eq_zero.1 (norm_eq_zero.1 e2.symm)

theorem eq_of_sub_mem_lattice (z : r ≠ 0) {b b' : LayeredIndex (Fin g) r} (h : hpq2 b' - hpq2 b ∈ intLattice (Fin g)) : b = b' := by
  obtain ⟨l, hl⟩ := mem_int_lattice_iff2.1 h
  have hRNe7 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  have key : ∀ (x y : Fin r) (m : ℤ), (y : ℚ) / r - (x : ℚ) / r = m → x = y := fun x y m e => by
    have e1 : ((y : ℕ) : ℤ) - (x : ℕ) = r * m := by
      have : ((y : ℕ) : ℚ) - (x : ℕ) = r * m := by rw [← e]; field_simp
      exact_mod_cast this
    have a := x.2
    have b := y.2
    have : m = 0 := by
      rcases lt_trichotomy m 0 with k | k | k
      · nlinarith
      · exact k
      · nlinarith
    rw [this] at e1
    exact Fin.ext (by omega)
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (congrFun (congrArg Prod.snd hl) i))

theorem r_smul_torsion_mem_lattice (b : LayeredIndex (Fin g) r) (z : r ≠ 0) : r • hpq2 b ∈ intLattice (Fin g) := by
  have hRNe7 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 z
  refine mem_int_lattice_iff2.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩
  ext i <;> simp [ofIntPair, hpq2] <;> field_simp

theorem exp_pow_two_mul_eq_one (q : ℚ) (m : ℕ) (k : ℤ) (h : m * q = k) : ex q ^ (2 * m) = 1 := by
  rw [← ex_two_mul_int k, ex, ex, ← Complex.exp_nat_mul]
  congr 1
  have : (k : ℂ) = m * q := by exact_mod_cast h.symm
  rw [this]; push_cast; ring

theorem exists_monomial_of_transformation (d : 2 ∣ r) (z : r ≠ 0) (T : RatCharSpace (Fin g) → RatCharSpace (Fin g)) (φ : RatCharSpace (Fin g) → ℚ)
    (h₁ : ∀ a a' (m : ℕ), m • (a' - a) ∈ intLattice _ ↔ m • (T a' - T a) ∈ intLattice _) (h₂ : 2 • T 0 ∈ intLattice _)
    (h₃ : ∀ a, r • a ∈ intLattice _ → ∃ k : ℤ, r ^ 2 * φ a = k)
    (h₄ : ∀ Ω, CellAssignment Ω → ∃ (Ω' : _) (c : ℂ), CellAssignment Ω' ∧ c ≠ 0 ∧ ∀ a, thetaChar Ω' (withTensor a) = c * ex (φ a) * thetaChar Ω (withTensor (T a))) :
    ∃ M : End ℂ (LayeredIndex (Fin g) r → ℂ), IsThetaMonomialAction M ∧ ∀ Ω Ω' (c : ℂ), CellAssignment Ω →
      (∀ a, thetaChar Ω' (withTensor a) = c * ex (φ a) * thetaChar Ω (withTensor (T a))) → thetaNullVector r Ω' = c • M (thetaNullVector r Ω) := by
  have t : ∀ b : LayeredIndex (Fin g) r, r • T (hpq2 b) ∈ intLattice (Fin g) := fun b => by
    have e1 := (h₁ 0 (hpq2 b) r).1 (by rw [sub_zero]; exact r_smul_torsion_mem_lattice b z)
    obtain ⟨s, hs⟩ := d
    have e2 : r • T 0 ∈ intLattice (Fin g) := by
      rw [hs, mul_comm, mul_smul]; exact nsmul_mem h₂ _
    simpa only [smul_sub, sub_add_cancel] using add_mem e1 e2
  choose π l hl using fun b => exists_torsion_rep_add_int z (t b)
  have k : ∀ b b' (m : ℕ), m • (hpq2 b' - hpq2 b) ∈ intLattice _ ↔ m • (hpq2 (π b') - hpq2 (π b)) ∈ intLattice _ :=
    fun b b' m => by
      rw [h₁, hl, hl, add_sub_add_comm, smul_add]
      exact add_mem_cancel_right (nsmul_mem (sub_mem (mem_int_lattice_iff2.2 ⟨_, rfl⟩) (mem_int_lattice_iff2.2 ⟨_, rfl⟩)) _)
  have inj : Function.Injective π := fun b b' e => eq_of_sub_mem_lattice z (by
    simpa only [one_smul] using (k b b' 1).2 (by rw [e, sub_self, smul_zero]; exact zero_mem _))
  let ψ : LayeredIndex (Fin g) r → ℚ := fun b =>
    φ (hpq2 b) + (((l b).1 ⬝ᵥ (l b).2 : ℤ) - hyPolar (ofIntPair (l b)) (hpq2 (π b)))
  let M : End ℂ (LayeredIndex (Fin g) r → ℂ) := LinearMap.pi fun b => ex (ψ b) • LinearMap.proj (π b)
  have e : ∀ Ω Ω' (c : ℂ), CellAssignment Ω → (∀ a, thetaChar Ω' (withTensor a) = c * ex (φ a) * thetaChar Ω (withTensor (T a))) →
      thetaNullVector r Ω' = c • M (thetaNullVector r Ω) := fun Ω Ω' c s h => funext fun b => by
    have : M (thetaNullVector r Ω) b = ex (ψ b) * thetaNullVector r Ω (π b) := rfl
    rw [Pi.smul_apply, this, thetaNullVector, thetaNullVector, h, hl, to_real_add2, to_real_of_int_pair, theta_add_int_lattice s, ← to_real_of_int_pair, sym_to_real]
    simp only [ψ, smul_eq_mul]
    rw [Rat.cast_add, ex_add2]
    push_cast
    ring
  refine ⟨M, ⟨⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 inj), fun b => ex (ψ b),
    fun b => ?_, fun b b' h => (k b b' 4).1 h, fun y b => rfl⟩, ?_⟩, e⟩
  · obtain ⟨u, hu⟩ := h₃ _ (r_smul_torsion_mem_lattice b z)
    obtain ⟨v, hvEq⟩ := mem_int_lattice_iff2.1 (r_smul_torsion_mem_lattice (π b) z)
    have : r * hyPolar (ofIntPair (l b)) (hpq2 (π b)) = ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1 : ℤ) := by
      have : r * hyPolar (ofIntPair (l b)) (hpq2 (π b)) = hyPolar (ofIntPair (l b)) (r • hpq2 (π b)) := by
        rw [hyPolar, hyPolar, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, dotProduct_smul, nsmul_eq_mul,
          nsmul_eq_mul, mul_sub]
      rw [this, hvEq]
      simp [hyPolar, ofIntPair, dotProduct]
    refine exp_pow_two_mul_eq_one _ _ (u + r ^ 2 * ((l b).1 ⬝ᵥ (l b).2) - r * ((l b).1 ⬝ᵥ v.2 - (l b).2 ⬝ᵥ v.1)) ?_
    simp only [ψ]
    rw [Int.cast_sub, Int.cast_mul (r : ℤ), ← this, Int.cast_add, ← hu, Int.cast_mul]
    generalize (((l b).1 ⬝ᵥ (l b).2 : ℤ) : ℚ) = w
    push_cast
    ring
  · rintro _ ⟨Ω, c, s, c0, rfl⟩
    obtain ⟨Ω', c', s', c1, h⟩ := h₄ Ω s
    refine ⟨Ω', c * c'⁻¹, s', mul_ne_zero c0 (inv_ne_zero c1), ?_⟩
    rw [e Ω Ω' c' s h, map_smul, smul_smul, inv_mul_cancel_right₀ c1]

end diagonalEqualizer.K.IsFormulaDefinable

end
