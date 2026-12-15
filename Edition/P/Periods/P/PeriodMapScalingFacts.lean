/- Reading edition
Proves the period map is bijective and commutes with natural scaling, local shift points
have rational lattice representatives, isometric embeddings are injective, and derives
pole scaling membership.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.R.RationalSpanPreimages

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Matrix ArithmeticThetaSystem

namespace SubsystemIsogenyLift

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem periodMap_bijective (h : CellAssignment Ω) : Function.Bijective (remaining_condition Ω) := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  exact hP ▸ P.bijective

theorem periodMap_nsmul (h : CellAssignment Ω) (n : ℕ) (z : V (Fin g)) : remaining_condition Ω (n • z) = n • remaining_condition Ω z := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  rw [← hP]
  exact map_nsmul P n z

theorem exists_lattice_rep_localShift (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ q ∈ intLattice (Fin g), withTensor q = localShiftPoint l := by
  have e : withTensor ((fun i => (l.1 i : ℚ)), fun i => (l.2 i : ℚ)) = localShiftPoint l := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [withTensor, localShiftPoint]
  exact ⟨_, RationalLattice.mem_lattice_iff_eq_shift_point.2 ⟨l, e⟩, e⟩

variable {g' k' k : ℕ} {Γ : Subgroup (RingAut ℂ)} {Y : ArithmeticThetaSystem g' k' Γ} {X : ArithmeticThetaSystem g k Γ}

theorem real_injective_of_isometric {φ : Hom Y X} (h : φ.IsIsometricEmbedding) : Function.Injective φ.real := by
  refine (injective_iff_map_eq_zero φ.real).2 fun a ha => ?_
  have key : ∀ b, sym a b = 0 := fun b => by rw [← h.isometry, ha]; simp [sym]
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simpa [sym, dotProduct, Pi.single_apply] using key (0, Pi.single i 1)
  · simpa [sym, dotProduct, Pi.single_apply] using key (Pi.single i 1, 0)

end SubsystemIsogenyLift

theorem inside_of_cutoff : VanishingSectionExists → SubsystemIsogenyLift := by
  intro cut g k Γ X G W ψ χ g' k' Y φ a b ν hψ hChi hφ hν hsep hab
  classical
  obtain ⟨psiMatrix, hPsiMatrix⟩ := ψ.linear
  obtain ⟨phiMatrix, hPhiMatrix⟩ := φ.linear
  obtain ⟨chiMatrix, hChiLinear⟩ := χ.linear
  have hLiftX := SubsystemIsogenyLift.periodMap_bijective X.siegelProof
  have hLiftY := SubsystemIsogenyLift.periodMap_bijective Y.siegelProof
  have hLiftW := SubsystemIsogenyLift.periodMap_bijective W.siegelProof
  have full : (LinearMap.range φ.hLattice10).comap ψ.hLattice10 = ⊤ := by
    by_contra hU
    set U := (LinearMap.range φ.hLattice10).comap ψ.hLattice10 with hUDef2
    have sub : Submodule.span ℝ (withTensor '' (U : Set (RatCharSpace (Fin g)))) ≤ (LinearMap.range φ.real).comap ψ.real := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 hu)
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨withTensor y, by rw [φ.realTensor, hy, ψ.realTensor]⟩)
    have hcx : IsComplexStableSpan X.Ω U := by
      intro v hWitness w hw
      obtain ⟨y, hy⟩ := LinearMap.mem_range.1 (Submodule.mem_comap.1 (sub hWitness))
      obtain ⟨y', hy'⟩ := hLiftY.2 (Complex.I • remaining_condition Y.Ω y)
      refine SubsystemIsogenyLift.mem_span_of_real_image_eq ψ.hLattice10 ψ.real ψ.realTensor φ.hLattice10 φ.real φ.realTensor w y' (hLiftW.1 ?_)
      rw [hPsiMatrix, hw, Matrix.mulVec_smul, ← hPsiMatrix, ← hy, hPhiMatrix, hPhiMatrix, hy', Matrix.mulVec_smul]
    obtain ⟨w, -, hw⟩ := PeriodLatticeRealization.ArithmeticThetaSystem.mem_periodLattice_iff5.1 hab
    obtain ⟨x₀, y₀, h₀⟩ := SubsystemIsogenyLift.exists_rational_difference_preimage ψ.hLattice10 ψ.real ψ.realTensor φ.hLattice10 φ.real
      φ.realTensor w (ν • a) b (by rw [map_nsmul, hw])
    have hE : ν • a - withTensor x₀ ∈ Submodule.span ℝ (withTensor '' (U : Set (RatCharSpace (Fin g)))) := by
      refine SubsystemIsogenyLift.mem_span_of_real_image_eq ψ.hLattice10 ψ.real ψ.realTensor φ.hLattice10 φ.real φ.realTensor _ (b - withTensor y₀) ?_
      have e₁ : withTensor (ψ.hLattice10 x₀) = withTensor (φ.hLattice10 y₀) + withTensor w := by
        rw [← h₀]
        exact (congrArg withTensor (add_sub_cancel (φ.hLattice10 y₀) (ψ.hLattice10 x₀))).symm.trans
          (map_add ratToRealLinear (φ.hLattice10 y₀) (ψ.hLattice10 x₀ - φ.hLattice10 y₀))
      rw [map_sub, map_sub, map_nsmul, ψ.realTensor, φ.realTensor, e₁, hw]
      abel
    obtain ⟨m, hm, hmSpec⟩ := RationalLattice.exists_int_matrix_multiple x₀
    have hν' : k * m * ν ≠ 0 := Nat.mul_ne_zero (Nat.mul_ne_zero X.ne_zero hm) hν
    obtain ⟨r, hr, hrSpec, F, hF0, hF, hFSpec⟩ := cut g k Γ X U (k * m * ν) hU hν' hcx
    refine hF0 (hsep r hr hrSpec F hF ?_)
    rintro _ ⟨j, rfl⟩
    have hWitness : j • ((k * m) • (ν • a - withTensor x₀)) ∈ Submodule.span ℝ (withTensor '' (U : Set (RatCharSpace (Fin g)))) :=
      zsmul_mem (nsmul_mem hE _) j
    refine hFSpec (j • a) _ hWitness (PeriodLatticeRealization.ArithmeticThetaSystem.mem_periodLattice_iff5.2
      ⟨j • (k • (m • x₀)), zsmul_mem (X.exponent _ hmSpec) j, ?_⟩)
    have e : withTensor (j • (k • (m • x₀))) = j • (k • (m • withTensor x₀)) := by
      change ratToRealLinear _ = _
      rw [map_zsmul, map_nsmul, map_nsmul]
      rfl
    rw [e]
    module
  have hPhiCoversPsi : ∀ u, ∃ y, φ.hLattice10 y = ψ.hLattice10 u := fun u =>
    LinearMap.mem_range.1 (Submodule.mem_comap.1 (full.ge Submodule.mem_top))
  have hRealLift : ∀ x, ∃ y, φ.real y = ψ.real x := by
    have hle : Submodule.span ℝ (Set.range withTensor) ≤ (LinearMap.range φ.real).comap ψ.real := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨u, rfl⟩
      obtain ⟨y, hy⟩ := hPhiCoversPsi u
      exact Submodule.mem_comap.2 (LinearMap.mem_range.2 ⟨withTensor y, by rw [φ.realTensor, hy, ψ.realTensor]⟩)
    exact fun x => LinearMap.mem_range.1 (Submodule.mem_comap.1 (hle (SubsystemIsogenyLift.span_withTensor_eq_top.ge Submodule.mem_top)))
  have hMulVecInjective4 : Function.Injective phiMatrix.mulVecLin := by
    intro z z' hz
    obtain ⟨y, rfl⟩ := hLiftY.2 z
    obtain ⟨y', rfl⟩ := hLiftY.2 z'
    simp only [Matrix.mulVecLin_apply, ← hPhiMatrix] at hz
    rw [SubsystemIsogenyLift.real_injective_of_isometric hφ (hLiftW.1 hz)]
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective phiMatrix.mulVecLin (LinearMap.ker_eq_bot.2 hMulVecInjective4)
  have hLeftInverse : ∀ z, LinearMap.toMatrix' P *ᵥ (phiMatrix *ᵥ z) = z := fun z => by
    rw [LinearMap.toMatrix'_mulVec]
    exact LinearMap.congr_fun hP z
  refine ⟨LinearMap.toMatrix' P * psiMatrix, k' • (chiMatrix * phiMatrix), ?_, ?_, ?_⟩
  · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    obtain ⟨x, rfl⟩ := hLiftX.2 v
    obtain ⟨y, hy⟩ := hRealLift x
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hPsiMatrix, ← hy, hPhiMatrix,
      hLeftInverse, ← hPhiMatrix, hy, ← hChiLinear, hChi]
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := PeriodLatticeRealization.ArithmeticThetaSystem.mem_periodLattice_iff5.1 hx
    obtain ⟨y, hy⟩ := hPhiCoversPsi u
    have hyL : y ∈ Y.lattice := hφ.reflects y (by rw [hy]; exact ψ.lattice u hu)
    obtain ⟨l, hl⟩ := RationalLattice.mem_lattice_iff_eq_shift_point.1 (Y.le hyL)
    refine ⟨l, ?_⟩
    rw [← Matrix.mulVec_mulVec, ← hPsiMatrix, ψ.realTensor, ← hy, ← φ.realTensor, hPhiMatrix, hLeftInverse, hl]
  · intro l
    obtain ⟨q, hq, hqSpec⟩ := SubsystemIsogenyLift.exists_lattice_rep_localShift l
    refine ⟨withTensor (χ.hLattice10 (φ.hLattice10 (k' • q))),
      PeriodLatticeRealization.ArithmeticThetaSystem.mem_periodLattice_iff5.2 ⟨_, χ.lattice _ (φ.lattice _ (Y.exponent q hq)), rfl⟩, ?_⟩
    have e : withTensor (k' • q) = k' • withTensor q := map_nsmul ratToRealLinear k' q
    rw [← χ.realTensor, ← φ.realTensor, e, map_nsmul, map_nsmul, SubsystemIsogenyLift.periodMap_nsmul X.siegelProof, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, ← hqSpec, ← hPhiMatrix, ← hChiLinear]

end PeriodLatticeRealization.ConcreteEstimates
