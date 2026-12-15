/- Reading edition
Shows that embeddings with homothetic frame lattices coincide when the curve’s j-invariant
generates the number field over ℚ.
-/

module
public import P.Consequences.A.AutomorphyFactorQuotient
public import P.Consequences.M.ModularJSurjectivityAndOrbits
public import P.Consequences.H.HomotheticLatticesGiveModularOrbits

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem embeddings_eq_of_homothetic_lattices (f : Frame W p L) (hAdjoinJTop : IntermediateField.adjoin ℚ {jInv2 W} = ⊤)
    (a b : F →+* L) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ (periodPairOf (f.τ b)).lattice ↔ ∃ ω ∈ (periodPairOf (f.τ a)).lattice, z = c * ω) :
    a = b := by
  have hbasis : (scaledPeriodPair4 (f.τ a) c hc).lattice = (scaledPeriodPair4 (f.τ b) 1 one_ne_zero).lattice := by
    ext z
    rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
    have hb : (∃ m n : ℤ, (m : ℂ) * 1 + n * (1 * (f.τ b : ℂ)) = z) ↔
        ∃ ω ∈ (periodPairOf (f.τ a)).lattice, z = c * ω := by
      simp only [one_mul]
      exact PeriodPair.mem_lattice.symm.trans (h z)
    have ha : (∃ m n : ℤ, (m : ℂ) * c + n * (c * (f.τ a : ℂ)) = z) ↔
        ∃ ω ∈ (periodPairOf (f.τ a)).lattice, z = c * ω := by
      constructor
      · rintro ⟨m, n, rfl⟩
        exact ⟨m * 1 + n * (f.τ a : ℂ), PeriodPair.mem_lattice.2 ⟨m, n, rfl⟩, by ring⟩
      · rintro ⟨ω, hω, rfl⟩
        obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hω
        refine ⟨m, n, ?_⟩
        rw [← hmn]
        change (m : ℂ) * c + n * (c * (f.τ a : ℂ)) = c * (m * 1 + n * (f.τ a : ℂ))
        ring
    exact ha.trans hb.symm
  obtain ⟨g, hg⟩ := exists_smul_eq_of_scaled_lattice_eq hc hbasis
  have hIndexJ : modularJ (f.τ a) = modularJ (f.τ b) := (j_surjective_and_orbits.2 _ _).2 ⟨g, hg⟩
  have hj : a (jInv2 W) = b (jInv2 W) := by
    apply f.ι.injective
    rw [jInv2, f.invariant, f.invariant, hIndexJ]
  ext x
  have hx : x ∈ IntermediateField.adjoin ℚ {jInv2 W} := hAdjoinJTop ▸ IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => rw [Set.mem_singleton_iff.1 hy]; exact hj
  | algebraMap r => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
  | inv y _ hy => rw [map_inv₀, map_inv₀, hy]
  | mul y z _ _ hy hz => rw [map_mul, map_mul, hy, hz]

end ArithmeticResults.DegreeTheory
