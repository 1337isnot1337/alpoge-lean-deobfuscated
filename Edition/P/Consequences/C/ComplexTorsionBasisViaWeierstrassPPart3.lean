/- Reading edition
Normalizes a compatible period pair to positive orientation by negating a period, then
builds an injective p-torsion basis whose x-coordinates are ℘ values shifted by b2/12.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.F.FrickeAndJFormulasForPeriodPairsPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

private noncomputable def negFirstPeriod (L : PeriodPair) : PeriodPair where
  ω₁ := -L.ω₁
  ω₂ := L.ω₂
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have := LinearIndependent.pair_iff.1 L.indep (-s) t (by
      simp only [Complex.real_smul] at h ⊢
      push_cast
      linear_combination h)
    exact ⟨neg_eq_zero.mp this.1, this.2⟩

private lemma negFirst_lattice (L : PeriodPair) : (negFirstPeriod L).lattice = L.lattice := by
  ext z
  simp only [PeriodPair.mem_lattice, negFirstPeriod]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨-m, n, by push_cast; ring⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨-m, n, by push_cast; ring⟩

private lemma compatible_negFirst {W : WeierstrassCurve ℂ} {L : PeriodPair}
    (h : IsCompatiblePeriodPair W L) : IsCompatiblePeriodPair W (negFirstPeriod L) := by
  have hG : ∀ n, (negFirstPeriod L).G n = L.G n := fun n => by
    unfold PeriodPair.G
    rw [negFirst_lattice]
  obtain ⟨h₂, h₃⟩ := h
  exact ⟨by rw [PeriodPair.g₂, hG, ← PeriodPair.g₂, h₂],
    by rw [PeriodPair.g₃, hG, ← PeriodPair.g₃, h₃]⟩

private lemma period_ratio_im_ne_zero (L : PeriodPair) : (L.ω₁ / L.ω₂).im ≠ 0 := by
  intro h
  have hω₂ : L.ω₂ ≠ 0 := by simpa using L.indep.ne_zero 1
  have hRatioReal : (((L.ω₁ / L.ω₂).re : ℝ) : ℂ) = L.ω₁ / L.ω₂ :=
    Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, h])
  have := LinearIndependent.pair_iff.1 L.indep 1 (-(L.ω₁ / L.ω₂).re) (by
    rw [one_smul, Complex.real_smul, Complex.ofReal_neg, hRatioReal, neg_mul, div_mul_cancel₀ _ hω₂,
      add_neg_cancel])
  exact one_ne_zero this.1

private lemma exists_compatible_upper (hU : CompatiblePeriodPairExists) {W : WeierstrassCurve ℂ}
    (hW : W.Δ ≠ 0) : ∃ Λ : PeriodPair, IsCompatiblePeriodPair W Λ ∧ 0 < (Λ.ω₁ / Λ.ω₂).im := by
  obtain ⟨L, hL⟩ := hU W hW
  rcases (period_ratio_im_ne_zero L).lt_or_gt with h | h
  · refine ⟨negFirstPeriod L, compatible_negFirst hL, ?_⟩
    change 0 < (-L.ω₁ / L.ω₂).im
    rw [neg_div, Complex.neg_im]
    exact neg_pos.mpr h
  · exact ⟨L, hL, h⟩

private lemma div_mem_lattice_iff (Λ : PeriodPair) {p : ℕ} (hp : p ≠ 0) (m n : ℤ) :
    ((m : ℂ) * Λ.ω₂ - n * Λ.ω₁) / p ∈ Λ.lattice ↔ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ n := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp Λ.indep ((p : ℝ) * k + n) ((p : ℝ) * l - m)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    refine ⟨⟨l, ?_⟩, ⟨-k, ?_⟩⟩
    · exact_mod_cast (sub_eq_zero.mp h₂).symm
    · have : (n : ℝ) = p * -k := by linarith
      exact_mod_cast this
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    refine PeriodPair.mem_lattice.mpr ⟨-l, k, ?_⟩
    rw [eq_div_iff hp']
    push_cast
    ring

private lemma torsion_mem_lattice_iff (Λ : PeriodPair) {p : ℕ} [Fact p.Prime]
    (v : Fin 2 → ZMod p) (m n : ℤ) :
    torsionPeriodArgument p Λ v - ((m : ℂ) * Λ.ω₂ - n * Λ.ω₁) / p ∈ Λ.lattice ↔
      v 0 = m ∧ v 1 = n := by
  have hp := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp⟩
  have e : torsionPeriodArgument p Λ v - ((m : ℂ) * Λ.ω₂ - n * Λ.ω₁) / p =
      (((((v 0).val : ℤ) - m : ℤ) : ℂ) * Λ.ω₂ - ((((v 1).val : ℤ) - n : ℤ) : ℂ) * Λ.ω₁) / p := by
    simp only [torsionPeriodArgument]
    push_cast
    ring
  rw [e, div_mem_lattice_iff Λ hp, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]

theorem exists_torsion_basis_weierstrass (hU : CompatiblePeriodPairExists) (hUniformization12 : ComplexUniformization3) (W : WeierstrassCurve ℂ)
    (hW : W.Δ ≠ 0) (p : ℕ) [Fact p.Prime] :
    ∃ (Λ : PeriodPair) (e : (Fin 2 → ZMod p) →+ W.toAffine.Point), IsCompatiblePeriodPair W Λ ∧
      0 < (Λ.ω₁ / Λ.ω₂).im ∧ Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      ∀ v, v ≠ 0 → (e v).xRep 0 = Λ.weierstrassP (torsionPeriodArgument p Λ v) - W.b₂ / 12 := by
  have hp := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp⟩
  have hPNeZero : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  obtain ⟨Λ, hΛ, hLatticeSpec⟩ := exists_compatible_upper hU hW
  obtain ⟨φ, hPhiSpec, hPhiNonneg, hPhi⟩ := hUniformization12 W Λ hΛ
  have hPhiPeriodic : ∀ a b, a - b ∈ Λ.lattice → φ a = φ b := fun a b h => by
    rw [← sub_eq_zero, ← map_sub]
    exact (hPhiNonneg _).mpr h
  let e : (Fin 2 → ZMod p) →+ W.toAffine.Point :=
    { toFun := fun v => φ (torsionPeriodArgument p Λ v)
      map_zero' := by simp [torsionPeriodArgument]
      map_add' := fun v w => by
        rw [← map_add]
        apply hPhiPeriodic
        have key := (torsion_mem_lattice_iff Λ (v + w) ((v 0).val + (w 0).val : ℤ)
          ((v 1).val + (w 1).val : ℤ)).mpr ⟨by simp, by simp⟩
        have hsum : torsionPeriodArgument p Λ v + torsionPeriodArgument p Λ w =
            (((((v 0).val + (w 0).val : ℤ)) : ℂ) * Λ.ω₂ -
              ((((v 1).val + (w 1).val : ℤ)) : ℂ) * Λ.ω₁) / p := by
          simp only [torsionPeriodArgument]
          push_cast
          ring
        rw [hsum]
        exact key }
  have hPhiInj : ∀ v, φ (torsionPeriodArgument p Λ v) = 0 → v = 0 := fun v h => by
    have hWitness := (torsion_mem_lattice_iff Λ v 0 0).mp (by simpa using (hPhiNonneg _).mp h)
    funext i
    fin_cases i
    · simpa using hWitness.1
    · simpa using hWitness.2
  have hsurj : ∀ T : W.toAffine.Point, p • T = 0 → T ∈ e.range := by
    intro T hT
    obtain ⟨z, rfl⟩ := hPhiSpec T
    have hz : (p : ℂ) * z ∈ Λ.lattice := by
      rw [← hPhiNonneg, ← nsmul_eq_mul, map_nsmul]
      exact hT
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hz
    rw [AddMonoidHom.mem_range]
    refine ⟨![(n : ZMod p), ((-m : ℤ) : ZMod p)], ?_⟩
    change φ _ = φ z
    apply hPhiPeriodic
    have hz' : z = ((n : ℂ) * Λ.ω₂ - ((-m : ℤ) : ℂ) * Λ.ω₁) / p := by
      rw [eq_div_iff hPNeZero]
      push_cast
      linear_combination -hmn
    rw [hz']
    exact (torsion_mem_lattice_iff Λ _ n (-m)).mpr ⟨rfl, rfl⟩
  exact ⟨Λ, e, hΛ, hLatticeSpec, (injective_iff_map_eq_zero e).mpr hPhiInj, hsurj,
    fun v hWitness => hPhi _ fun h => hWitness (hPhiInj v ((hPhiNonneg _).mpr h))⟩

end ArithmeticResults
