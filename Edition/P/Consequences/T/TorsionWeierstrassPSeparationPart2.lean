/- Reading edition
Shows that equal ℘-values away from the lattice imply congruence up to sign, then
separates nonzero torsion vectors distinct up to sign.
-/

module
public import P.Consequences.S.ShiftedQExpansionsAndTorsionSeriesPart2
public import P.Consequences.W.WeierstrassPSurjectiveEvenFibers

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

theorem wp_eq_imp_sub_or_add_mem_lattice2 (L : PeriodPair) (z₁ z₂ : ℂ) (h₁ : z₁ ∉ L.lattice)
    (h₂ : z₂ ∉ L.lattice) (h : L.weierstrassP z₁ = L.weierstrassP z₂) :
    z₁ - z₂ ∈ L.lattice ∨ z₁ + z₂ ∈ L.lattice :=
  (weierstrassP_surjective_and_fibers L).2 z₁ h₁ z₂ h₂ h

private lemma div_period_sum_mem_lattice_iff (L : PeriodPair) (p : ℕ) [NeZero p] (m n : ℤ) :
    ((m : ℂ) * L.ω₁ + n * L.ω₂) / p ∈ L.lattice ↔ (m : ZMod p) = 0 ∧ (n : ZMod p) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  constructor
  · intro h
    obtain ⟨k, l, e⟩ := PeriodPair.mem_lattice.mp h
    rw [eq_div_iff hp'] at e
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.mp L.indep ((p : ℝ) * k - m) ((p : ℝ) * l - n)
      (by simp only [Complex.real_smul]; push_cast; linear_combination e)
    exact ⟨⟨k, by exact_mod_cast (sub_eq_zero.mp h₁).symm⟩,
      ⟨l, by exact_mod_cast (sub_eq_zero.mp h₂).symm⟩⟩
  · rintro ⟨⟨k, rfl⟩, ⟨l, rfl⟩⟩
    exact PeriodPair.mem_lattice.mpr ⟨k, l, by push_cast; field_simp⟩

private lemma torsion_point_eq_period_sum_div (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) :
    torsionPoint p v τ = ((((v 0).val : ℤ) : ℂ) * (periodPairOf τ).ω₁ +
      ((-((v 1).val : ℤ) : ℤ) : ℂ) * (periodPairOf τ).ω₂) / p := by
  simp only [torsionPoint, periodPairOf]
  push_cast
  ring

private lemma intCast_val_cast {p : ℕ} [NeZero p] (x : ZMod p) : (((x.val : ℤ)) : ZMod p) = x := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma finTwo_eq_zero_of_apply_eq_zero {p : ℕ} {v : Fin 2 → ZMod p} (h₀ : v 0 = 0) (h₁ : v 1 = 0) :
    v = 0 := by
  ext i
  fin_cases i <;> simp [h₀, h₁]

theorem torsionWeierstrassP_ne_of_ne_pm (p : ℕ) [Fact p.Prime] (a b : Fin 2 → ZMod p) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : a ≠ b) (hab' : a ≠ -b) (τ : ℍ) : torsionWeierstrassP p a τ ≠ torsionWeierstrassP p b τ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set L := periodPairOf τ
  have hnot : ∀ v : Fin 2 → ZMod p, v ≠ 0 → torsionPoint p v τ ∉ L.lattice := by
    intro v hWitness hmem
    rw [torsion_point_eq_period_sum_div, div_period_sum_mem_lattice_iff] at hmem
    simp only [Int.cast_neg, intCast_val_cast, neg_eq_zero] at hmem
    exact hWitness (finTwo_eq_zero_of_apply_eq_zero hmem.1 hmem.2)
  intro h
  rcases wp_eq_imp_sub_or_add_mem_lattice2 L _ _ (hnot a ha) (hnot b hb) h with hm | hm
  · have e : torsionPoint p a τ - torsionPoint p b τ =
        (((((a 0).val : ℤ) - (b 0).val : ℤ) : ℂ) * L.ω₁ +
          (((b 1).val - ((a 1).val : ℤ) : ℤ) : ℂ) * L.ω₂) / p := by
      rw [torsion_point_eq_period_sum_div, torsion_point_eq_period_sum_div]; push_cast; ring
    rw [e, div_period_sum_mem_lattice_iff] at hm
    simp only [Int.cast_sub, intCast_val_cast, sub_eq_zero] at hm
    exact hab (funext fun i ↦ by fin_cases i; exacts [hm.1, hm.2.symm])
  · have e : torsionPoint p a τ + torsionPoint p b τ =
        (((((a 0).val : ℤ) + (b 0).val : ℤ) : ℂ) * L.ω₁ +
          ((-(((a 1).val : ℤ) + (b 1).val) : ℤ) : ℂ) * L.ω₂) / p := by
      rw [torsion_point_eq_period_sum_div, torsion_point_eq_period_sum_div]; push_cast; ring
    rw [e, div_period_sum_mem_lattice_iff] at hm
    simp only [Int.cast_add, Int.cast_neg, intCast_val_cast, neg_eq_zero] at hm
    exact hab' (funext fun i ↦ by
      fin_cases i
      exacts [eq_neg_of_add_eq_zero_left hm.1, eq_neg_of_add_eq_zero_left hm.2])

end ArithmeticResults
