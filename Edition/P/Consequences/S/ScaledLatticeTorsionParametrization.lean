/- Reading edition
Constructs an additive parametrization of elliptic curve torsion by pairs of residues
modulo p using a scaled compatible period lattice.
-/

module
public import P.Consequences.A.AutomorphyFactorQuotient
import P.Consequences.W.WeierstrassUniformizationHom
import P.Consequences.W.WeierstrassPSurjectiveEvenFibers

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma div_mem_lattice_iff_cast_eq_zero (L : PeriodPair) (p : ℕ) [NeZero p] (m n : ℤ) :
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

private lemma torsion_point_congr_iff_coords (p : ℕ) [NeZero p] (τ : ℍ) (v : Fin 2 → ZMod p)
    (m n : ℤ) : torsionPoint p v τ - ((m : ℂ) - n * τ) / p ∈ (periodPairOf τ).lattice ↔
      v 0 = m ∧ v 1 = n := by
  have e : torsionPoint p v τ - ((m : ℂ) - n * τ) / p =
      (((((v 0).val : ℤ) - m : ℤ) : ℂ) * (periodPairOf τ).ω₁ +
        (((n - ((v 1).val : ℤ)) : ℤ) : ℂ) * (periodPairOf τ).ω₂) / p := by
    simp only [torsionPoint, periodPairOf]
    push_cast
    ring
  rw [e, div_mem_lattice_iff_cast_eq_zero]
  simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
  exact and_congr Iff.rfl eq_comm

theorem exists_scaled_torsion_parametrization {W' : WeierstrassCurve ℂ} {Λ : PeriodPair} {c : ℂ} (τ : ℍ)
    (p : ℕ) [Fact p.Prime] (hΛ : IsCompatiblePeriodPair W' Λ) (hc : c ≠ 0)
    (hCardLe18 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (periodPairOf τ).lattice, z = c * ω) :
    ∃ e : (Fin 2 → ZMod p) →+ W'.toAffine.Point, IsFullTorsionBasis W' p e ∧
      ∀ v, e v = weierstrassPoint W' Λ (c * torsionPoint p v τ) := by
  have hF := weierstrassP_surjective_and_fibers
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hCp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmul : ∀ ω, c * ω ∈ Λ.lattice ↔ ω ∈ (periodPairOf τ).lattice := fun ω ↦
    ⟨fun h ↦ by
      obtain ⟨ω', hOmega, e⟩ := (hCardLe18 _).mp h
      rwa [mul_left_cancel₀ hc e],
    fun h ↦ (hCardLe18 _).mpr ⟨ω, h, rfl⟩⟩
  have heq : ∀ a b, a - b ∈ Λ.lattice → weierstrassPoint W' Λ a = weierstrassPoint W' Λ b := by
    intro a b h
    rw [← sub_add_cancel a b, add_comm, weierstrass_point_add hF hΛ,
      (weierstrassPoint_eq_zero_iff hF hΛ _).mpr h, add_zero]
  let e : (Fin 2 → ZMod p) →+ W'.toAffine.Point :=
    AddMonoidHom.mk' (fun v ↦ weierstrassPoint W' Λ (c * torsionPoint p v τ)) fun v w ↦ by
      rw [← weierstrass_point_add hF hΛ]
      apply heq
      rw [← mul_add, ← mul_sub, hmul]
      have hsum : torsionPoint p v τ + torsionPoint p w τ =
          ((((v 0).val + (w 0).val : ℤ) : ℂ) - (((v 1).val + (w 1).val : ℤ) : ℂ) * τ) / p := by
        simp only [torsionPoint]
        push_cast
        ring
      rw [hsum, torsion_point_congr_iff_coords]
      simp
  refine ⟨e, ⟨(injective_iff_map_eq_zero e).mpr fun v hWitness ↦ ?_, fun T hT ↦ ?_⟩, fun v ↦ rfl⟩
  · have h := (hmul _).mp ((weierstrassPoint_eq_zero_iff hF hΛ _).mp hWitness)
    have h0 := (torsion_point_congr_iff_coords p τ v 0 0).mp (by simpa using h)
    funext i
    fin_cases i
    · simpa using h0.1
    · simpa using h0.2
  · obtain ⟨z, rfl⟩ := weierstrassPoint_surjective hF hΛ T
    have hz : (p : ℂ) * z ∈ Λ.lattice := by
      rw [← weierstrassPoint_eq_zero_iff hF hΛ, ← nsmul_eq_mul]
      change weierstrassUniformizationHom hF hΛ (p • z) = 0
      rw [map_nsmul]
      exact hT
    obtain ⟨ω, hω, hRemainder⟩ := (hCardLe18 _).mp hz
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hω
    refine ⟨![(m : ZMod p), ((-n : ℤ) : ZMod p)], heq _ _ ?_⟩
    have hz' : z = c * (((m : ℂ) - ((-n : ℤ) : ℂ) * τ) / p) := by
      rw [mul_div_assoc', eq_div_iff hCp, mul_comm z, hRemainder, ← hmn]
      simp only [periodPairOf]
      push_cast
      ring
    rw [hz', ← mul_sub, hmul, torsion_point_congr_iff_coords]
    simp

end ArithmeticResults.DegreeTheory
