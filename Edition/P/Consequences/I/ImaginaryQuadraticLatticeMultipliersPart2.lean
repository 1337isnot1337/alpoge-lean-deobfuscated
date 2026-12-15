/- Reading edition
Proves that a lattice admitting a nonintegral multiplier has its multiplier ring generated
over the integers by an element satisfying a quadratic equation of negative discriminant.
-/

module
public import P.Consequences.L.LatticeMultipliersAndTorsionCoordinatesPart2
public import P.Consequences.P.PeriodLatticeUniquenessFromInvariantsPart2

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

private theorem mem_multipliers_iff2 {L₁ L₂ : PeriodPair} {β : ℂ} :
    β ∈ multiplierSubgroup L₁ L₂ ↔ ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice :=
  Iff.rfl

private theorem mul_mem_self_multipliers {L : PeriodPair} {β β' : ℂ} (hβ : β ∈ multiplierSubgroup L L)
    (hβ' : β' ∈ multiplierSubgroup L L) : β * β' ∈ multiplierSubgroup L L := fun ω hω => by
  simpa [mul_assoc] using hβ _ (hβ' ω hω)

private theorem omega_one_ne_zero (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

private theorem real_multiplier_coordinates {L : PeriodPair} {β : ℂ} (hβ : β.im = 0) {a k : ℤ}
    (h : β * L.ω₁ = a * L.ω₁ + k * L.ω₂) : k = 0 ∧ β = a := by
  have hComparison35 : β = (β.re : ℂ) := Complex.ext (by simp) (by simp [hβ])
  have h0 : (β.re - a) • L.ω₁ + (-(k : ℝ)) • L.ω₂ = 0 := by
    rw [hComparison35] at h
    simp only [Complex.real_smul]
    push_cast
    linear_combination h
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp L.indep _ _ h0
  refine ⟨by exact_mod_cast neg_eq_zero.mp h2, ?_⟩
  rw [hComparison35, show β.re = a by linarith]
  simp

private def secondCoefficientSubgroup (L : PeriodPair) : AddSubgroup ℤ where
  carrier := {k | ∃ β ∈ multiplierSubgroup L L, ∃ a : ℤ, β * L.ω₁ = a * L.ω₁ + k * L.ω₂}
  add_mem' := by
    rintro k k' ⟨β, hβ, a, h⟩ ⟨β', hβ', a', h'⟩
    exact ⟨β + β', add_mem hβ hβ', a + a', by push_cast; linear_combination h + h'⟩
  zero_mem' := ⟨0, zero_mem _, 0, by simp⟩
  neg_mem' := by
    rintro k ⟨β, hβ, a, h⟩
    exact ⟨-β, neg_mem hβ, -a, by push_cast; linear_combination -h⟩

theorem exists_quadratic_multiplier_generator {L : PeriodPair} (h : ∃ γ ∈ multiplierSubgroup L L, ∀ m : ℤ, γ ≠ m) :
    ∃ (ω : ℂ) (t n : ℤ), ω ∈ multiplierSubgroup L L ∧ ω ^ 2 = t * ω - n ∧ t ^ 2 < 4 * n ∧
      ∀ γ ∈ multiplierSubgroup L L, ∃ a b : ℤ, γ = a + b * ω := by
  obtain ⟨γ, hγ, hMeas2⟩ := h
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic (secondCoefficientSubgroup L)
  obtain ⟨ω, hω, a₀, ha₀⟩ : d ∈ secondCoefficientSubgroup L := hd ▸ AddSubgroup.mem_closure_singleton_self d
  have hrep : ∀ β ∈ multiplierSubgroup L L, ∃ a b : ℤ, β = a + b * ω := by
    intro β hβ
    obtain ⟨a, k, hak⟩ := PeriodPair.mem_lattice.mp (hβ _ L.ω₁_mem_lattice)
    have hk : k ∈ secondCoefficientSubgroup L := ⟨β, hβ, a, hak.symm⟩
    rw [hd, AddSubgroup.mem_closure_singleton] at hk
    obtain ⟨n, rfl⟩ := hk
    refine ⟨a - n * a₀, n, ?_⟩
    have h1 : (β - n * ω) * L.ω₁ = ((a - n * a₀ : ℤ) : ℂ) * L.ω₁ := by
      simp only [zsmul_eq_mul] at hak
      push_cast at hak ⊢
      linear_combination (-1 : ℂ) * hak - (n : ℂ) * ha₀
    linear_combination mul_right_cancel₀ (omega_one_ne_zero L) h1
  have hMapAux4 : ω.im ≠ 0 := by
    intro h0
    obtain ⟨-, hAnalytic10⟩ := real_multiplier_coordinates h0 ha₀
    obtain ⟨a, b, rfl⟩ := hrep γ hγ
    exact hMeas2 (a + b * a₀) (by rw [hAnalytic10]; push_cast; ring)
  obtain ⟨a, b, hab⟩ := hrep (ω * ω) (mul_mem_self_multipliers hω hω)
  refine ⟨ω, b, -a, hω, by push_cast; linear_combination hab, ?_, hrep⟩
  have hTailBound := congrArg Complex.re hab
  have hImAux := congrArg Complex.im hab
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im] at hTailBound hImAux
  have hb : (b : ℝ) = 2 * ω.re := by
    apply mul_left_cancel₀ hMapAux4
    linarith
  have hpos : 0 < ω.im ^ 2 := by positivity
  have : ((b : ℤ) : ℝ) ^ 2 < 4 * ((-a : ℤ) : ℝ) := by
    push_cast
    nlinarith
  exact_mod_cast this

theorem exists_nonintegral_multiplier_of_neg {F : Type} [Field F] {W : WeierstrassCurve F} {σ : F →+* ℂ}
    {L : PeriodPair} (hL : IsCompatiblePeriodPair (W.map σ) L) (h : ¬ HasOnlyIntegerLatticeEndomorphisms W σ) :
    ∃ γ ∈ multiplierSubgroup L L, ∀ m : ℤ, γ ≠ m := by
  simp only [HasOnlyIntegerLatticeEndomorphisms, not_forall, not_exists] at h
  obtain ⟨L', hL', γ, hγ, hNonzero⟩ := h
  have he : L'.lattice = L.lattice :=
    lattice_eq_of_invariants_eq (hL'.1.trans hL.1.symm) (hL'.2.trans hL.2.symm)
  refine ⟨γ, mem_multipliers_iff2.mpr fun ω hω => ?_, hNonzero⟩
  rw [← he] at hω ⊢
  exact hγ ω hω

end ArithmeticResults
