/- Reading edition
Constructs an enlarged period lattice by adjoining a torsion representative and realizes
the cyclic quotient polynomial with the prescribed lattice index.
-/

import Mathlib
import P.AdditionalResults.L.LatticeQuotientIsogenyFormulas
import P.AdditionalResults.M.ModularConstructionOfLegendrePeriods
import P.AdditionalResults.W.WeierstrassUniformizationGroupLaw
import P.AdditionalResults.P.PeriodMatrixPrimitivityAndIntegrality
import P.AdditionalResults.U.UniformizationLatticeCosetSums

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.SubgroupFieldDescent

open Polynomial WeierstrassCurve.Affine CyclicIsogenyBounds.PeriodMethod.U

noncomputable section

def dividePeriods (L : PeriodPair) (N : ℕ) (hN : 0 < N) : PeriodPair where
  ω₁ := L.ω₁ / N
  ω₂ := L.ω₂ / N
  indep := by
    have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    refine LinearIndependent.pair_iff.mp L.indep s t ?_
    rw [Complex.real_smul, Complex.real_smul] at hst ⊢
    have h2 := congrArg (· * (N : ℂ)) hst
    simp only [zero_mul, add_mul] at h2
    rw [← h2]
    field_simp

theorem exists_lattice_adjoin_torsion (L : PeriodPair) (w : ℂ) (N : ℕ) (hN : 0 < N) (hw : (N : ℂ) * w ∈ L.lattice) :
    ∃ L' : PeriodPair, ∀ z : ℂ, z ∈ L'.lattice ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S : Submodule ℤ ℂ := L.lattice ⊔ Submodule.span ℤ {w} with hS4
  have hMemS : ∀ z, z ∈ S ↔ ∃ k : ℤ, z - k * w ∈ L.lattice := by
    intro z
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨y, hy, v, hWitness, rfl⟩
      obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hWitness
      exact ⟨k, by simpa [zsmul_eq_mul] using hy⟩
    · rintro ⟨k, hk⟩
      exact ⟨z - k * w, hk, k * w, Submodule.mem_span_singleton.mpr ⟨k, by simp [zsmul_eq_mul]⟩,
        by ring⟩
  set regularityProp := dividePeriods L N hN
  have hLogLeS : L.lattice ≤ S := le_sup_left
  have hSLeLattice : S ≤ regularityProp.lattice := by
    apply sup_le
    · intro z hz
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
      refine PeriodPair.mem_lattice.mpr ⟨m * N, n * N, ?_⟩
      simp only [regularityProp, dividePeriods]
      push_cast
      field_simp
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      obtain ⟨m, n, h⟩ := PeriodPair.mem_lattice.mp hw
      refine PeriodPair.mem_lattice.mpr ⟨m, n, ?_⟩
      simp only [regularityProp, dividePeriods]
      field_simp
      linear_combination h
  let scaleK := Submodule.basisOfPidOfLE hSLeLattice regularityProp.latticeBasis
  have hMapLe2 : Module.finrank ℤ S = scaleK.1 := by
    rw [Module.finrank_eq_card_basis scaleK.2, Fintype.card_fin]
  have : Module.Finite ℤ S := Module.Finite.of_basis scaleK.2
  have hMapLe : Module.finrank ℤ S ≤ 2 := by
    have := Submodule.finrank_mono hSLeLattice
    rwa [PeriodPair.finrank_lattice] at this
  have hRankLower : 2 ≤ Module.finrank ℤ S := by
    have := Submodule.finrank_mono hLogLeS
    rwa [PeriodPair.finrank_lattice] at this
  have hn2 : scaleK.1 = 2 := by omega
  let b2 : Module.Basis (Fin 2) ℤ S := scaleK.2.reindex (finCongr hn2)
  have hsum : ∀ s : S, (s : ℂ) = ((b2.repr s 0 : ℤ) : ℂ) * (b2 0 : ℂ) + ((b2.repr s 1 : ℤ) : ℂ) * (b2 1 : ℂ) := by
    intro s
    have e := b2.sum_repr s
    rw [Fin.sum_univ_two] at e
    have e2 := congrArg (fun x : S => (x : ℂ)) e
    simp only [Submodule.coe_add, Submodule.coe_smul, zsmul_eq_mul] at e2
    exact e2.symm
  have hSpan : ⊤ ≤ Submodule.span ℝ (Set.range ![(b2 0 : ℂ), (b2 1 : ℂ)]) := by
    have key : ∀ s ∈ S, s ∈ Submodule.span ℝ (Set.range ![(b2 0 : ℂ), (b2 1 : ℂ)]) := by
      intro s hs
      rw [show s = _ from hsum ⟨s, hs⟩]
      refine add_mem ?_ ?_
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩)
      · rw [← Complex.ofReal_intCast, ← Complex.real_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩)
    intro z _
    rw [← L.basis.sum_repr z, Fin.sum_univ_two]
    refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
    · rw [PeriodPair.basis_zero]; exact key _ (hLogLeS L.ω₁_mem_lattice)
    · rw [PeriodPair.basis_one]; exact key _ (hLogLeS L.ω₂_mem_lattice)
  have hind : LinearIndependent ℝ ![(b2 0 : ℂ), (b2 1 : ℂ)] :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hSpan (by simp)
  refine ⟨⟨(b2 0 : ℂ), (b2 1 : ℂ), hind⟩, fun z => ?_⟩
  rw [← hMemS]
  constructor
  · intro hz
    obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hz
    rw [← zsmul_eq_mul, ← zsmul_eq_mul]
    exact add_mem (S.smul_mem m (b2 0).2) (S.smul_mem n (b2 1).2)
  · intro hz
    refine PeriodPair.mem_lattice.mpr ⟨b2.repr ⟨z, hz⟩ 0, b2.repr ⟨z, hz⟩ 1, ?_⟩
    exact (hsum ⟨z, hz⟩).symm


theorem exists_lattice_pair_of_torsion_point (l : ℂ) (hLowerBound : l ≠ 0) (hLamBound2 : l ≠ 1) (T : (CellSide l).toAffine.Point) (N : ℕ)
    (hN : 1 ≤ N) (hT : addOrderOf T = N) :
    ∃ Λ : UnitSubobject l, Λ.N = N ∧ Λ.toPoint2 2 = g l (AddSubgroup.zmultiples T) := by
  obtain ⟨L1, hOneSpec, hL1Prop⟩ := CyclicIsogenyBounds.PeriodMethod.legendre_period_realization l hLowerBound hLamBound2
  obtain ⟨hAdd2, hKer, hsurj⟩ := CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent.uniformization_add_ker_surjective l L1 hL1Prop
  obtain ⟨z0, hZero⟩ := hsurj T
  have hIntMul3 : ∀ k : ℤ, uniformizationPoint2 L1 (alpha_vanishes_on_grade_two l) (CellSide l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := map_zsmul (CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent.augmentationUnitHom l L1 hAdd2) k z0
    rw [zsmul_eq_mul] at this
    rw [← hZero]
    exact this
  have hNatMul : ∀ k : ℕ, uniformizationPoint2 L1 (alpha_vanishes_on_grade_two l) (CellSide l) ((k : ℂ) * z0) = k • T := by
    intro k
    have := hIntMul3 k
    rwa [Int.cast_natCast, natCast_zsmul] at this
  have hNz : (N : ℂ) * z0 ∈ L1.lattice := by
    rw [← hKer, hNatMul, ← hT, addOrderOf_nsmul_eq_zero]
  have hValEq : ∀ k : ℕ, 0 < k → (k : ℂ) * z0 ∈ L1.lattice → N ≤ k := by
    intro k hk hkz
    rw [← hKer, hNatMul] at hkz
    rw [← hT]
    exact Nat.le_of_dvd hk (addOrderOf_dvd_of_nsmul_eq_zero hkz)
  obtain ⟨L', hL'⟩ := exists_lattice_adjoin_torsion L1 z0 N (by omega) hNz
  obtain ⟨L2, hL2Mem, hL2Prop⟩ := CyclicIsogenyBounds.PeriodMethod.exists_reduced_period_pair L'
  have hL2 : ∀ z, z ∈ L2.lattice ↔ ∃ k : ℤ, z - k * z0 ∈ L1.lattice := by
    intro z; rw [hL2Mem]; exact hL' z
  have hle : L1.lattice ≤ L2.lattice := fun z hz => (hL2 z).2 ⟨0, by simpa using hz⟩
  obtain ⟨a, b, hab⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₁_mem_lattice)
  obtain ⟨c, e, hce⟩ := PeriodPair.mem_lattice.mp (hle L1.ω₂_mem_lattice)
  set M : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; c, e]
  have h0 : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂ := by simp [M, hab]
  have h1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂ := by simp [M, hce]
  have hCompat : latticeImageSubgroup L1 L2 (alpha_vanishes_on_grade_two l) (CellSide l) = AddSubgroup.zmultiples T := by
    rw [CyclicIsogenyBounds.PeriodMethod.LatticeEndomorphismDescent.lattice_subgroup_eq_map l L1 L2 hAdd2]
    ext P
    rw [AddSubgroup.mem_map, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hL2 z).1 hz
      refine ⟨k, ?_⟩
      have e1 : z = (z - k * z0) + k * z0 := by ring
      show k • T = uniformizationPoint2 L1 (alpha_vanishes_on_grade_two l) (CellSide l) z
      rw [e1, hAdd2, (hKer _).2 hk, zero_add, hIntMul3]
    · rintro ⟨k, rfl⟩
      exact ⟨(k : ℂ) * z0, (hL2 _).2 ⟨k, by simp⟩, hIntMul3 k⟩
  obtain ⟨_, _, hCellSide, hCellVanish, hCellMap⟩ := CyclicIsogenyBounds.PeriodMethod.lattice_quotient_isogeny_formulas
  have hDetAux4 : M.det.natAbs = N := by
    rw [← hCellVanish l L1 L2 M hL1Prop h0 h1, hCompat, ord2, Nat.card_zmultiples, hT]
  have hprim := hCellMap L1 L2 M h0 h1
    ⟨z0, (hL2 z0).2 ⟨1, by simp⟩, fun k hk hkz => hDetAux4 ▸ hValEq k hk hkz⟩
  refine ⟨⟨L1, L2, M, hOneSpec, hL2Prop, h0, h1, hprim, hL1Prop⟩, hDetAux4, ?_⟩
  show ad_cube_zero_real_cast (if ((2 : Fin 4) : ℕ) < 2 then L1 else L2) (alpha_vanishes_on_grade_two l) = _
  rw [if_neg (by decide), hCellSide l L1 L2 hL1Prop hle, hCompat]

end

end CyclicIsogenyBounds.PeriodMethod.SubgroupFieldDescent
