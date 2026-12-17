/- Reading edition
Proves fibre interpolation on the projective line is invariant under GL2 action. The
relabeling sends nodes −1, −2, ∞ to 2, 1, 0 and the evaluation point 0 to ∞.
-/

module

public import P.Zeta.B.BinomialShellPointDefinitions
public import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.GradedFlag

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates Classical

variable (p : ℕ) [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)}

theorem fibreInterp_gl2_invariant (γ : GL (Fin 2) (ZMod p)) (a b : Fin 3 → OnePoint (ZMod p)) (s s' : OnePoint (ZMod p))
    (hab : ∀ i, γ • a i = b i) (hs : γ • s = s') (z z' : OnePoint (ZMod p) → M.F)
    (hz : ∀ u, z' (γ • u) = z u) :
    fibreInterp p (Finset.univ.image b) z' s' = fibreInterp p (Finset.univ.image a) z s := by
  have hGammaAction : ∀ u : OnePoint (ZMod p), AuxiliaryTheory.PrimeCoordinates.embed2 (K := PrimeFieldClosure p) p (γ • u) =
      (γ.map (algebraMap (ZMod p) (PrimeFieldClosure p))) • AuxiliaryTheory.PrimeCoordinates.embed2 (K := PrimeFieldClosure p) p u :=
    fun u => OnePoint.map_smul (algebraMap (ZMod p) (PrimeFieldClosure p)) γ u
  have hinv : ∀ u : OnePoint (ZMod p), Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (K := PrimeFieldClosure p) p) (AuxiliaryTheory.PrimeCoordinates.embed2 (K := PrimeFieldClosure p) p u) = u :=
    fun u => Function.leftInverse_invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (K := PrimeFieldClosure p) p).injective u
  have hN : (Finset.univ.image b).map (AuxiliaryTheory.PrimeCoordinates.embed2 (K := PrimeFieldClosure p) p) =
      ((Finset.univ.image a).map (AuxiliaryTheory.PrimeCoordinates.embed2 (K := PrimeFieldClosure p) p)).image
        ((γ.map (algebraMap (ZMod p) (PrimeFieldClosure p))) • ·) := by
    ext v
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [← hab i, hGammaAction]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, by rw [← hab i, hGammaAction]⟩
  unfold fibreInterp
  rw [hN, ← hs, hGammaAction, ← supportFiberLimit_GL_invariant p ((Finset.univ.image a).map (AuxiliaryTheory.PrimeCoordinates.embed2 (K := PrimeFieldClosure p) p))
    (fun v => z (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (K := PrimeFieldClosure p) p) v)) (AuxiliaryTheory.PrimeCoordinates.embed2 (K := PrimeFieldClosure p) p s)
    (γ.map (algebraMap (ZMod p) (PrimeFieldClosure p)))]
  refine supportFiberLimit_congr p _ _ _ _ fun v hWitness => ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hWitness
  obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
  simp only [inv_smul_smul]
  rw [← hGammaAction, hinv, hinv, hz]

theorem fibreInterp_node_relabel (hp : p ≠ 2) (z z' : OnePoint (ZMod p) → M.F)
    (h2 : z' ((2 : ZMod p) : OnePoint (ZMod p)) = z ((-1 : ZMod p) : OnePoint (ZMod p)))
    (h1 : z' ((1 : ZMod p) : OnePoint (ZMod p)) = z ((-2 : ZMod p) : OnePoint (ZMod p)))
    (h0 : z' ((0 : ZMod p) : OnePoint (ZMod p)) = z OnePoint.infty) :
    fibreInterp p {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
        ((2 : ZMod p) : OnePoint (ZMod p))} z' OnePoint.infty =
      fibreInterp p {((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty} z
        ((0 : ZMod p) : OnePoint (ZMod p)) := by
  have hTwoNeZero : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).1 h')
  have hNegOneNeZero : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hNegTwoNeZero : (-2 : ZMod p) ≠ 0 := neg_ne_zero.2 hTwoNeZero
  have hDetNeZero : (!![0, -2; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; simpa using hTwoNeZero
  set γ := Matrix.GeneralLinearGroup.mkOfDetNeZero _ hDetNeZero with hGammaDef2
  have hγ : (γ : Matrix (Fin 2) (Fin 2) (ZMod p)) = !![0, -2; 1, 0] := rfl
  have hGammaNegOne : γ • ((-1 : ZMod p) : OnePoint (ZMod p)) = ((2 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp [hNegOneNeZero]
  have hGammaNegTwo : γ • ((-2 : ZMod p) : OnePoint (ZMod p)) = ((1 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp [hNegTwoNeZero, hTwoNeZero]
  have hGammaInfty : γ • (OnePoint.infty : OnePoint (ZMod p)) = ((0 : ZMod p) : OnePoint (ZMod p)) := by
    rw [OnePoint.smul_infty_eq_ite, hγ]
    simp
  have hγs : γ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
    rw [OnePoint.smul_some_eq_ite, hγ]
    simp
  let a : Fin 3 → OnePoint (ZMod p) :=
    ![((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)), OnePoint.infty]
  let b : Fin 3 → OnePoint (ZMod p) :=
    ![((2 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)), ((0 : ZMod p) : OnePoint (ZMod p))]
  have hab : ∀ i, γ • a i = b i := by
    intro i
    fin_cases i
    · exact hGammaNegOne
    · exact hGammaNegTwo
    · exact hGammaInfty
  have hz : ∀ u, (fun v => z (γ⁻¹ • v)) (γ • u) = z u := fun u => by simp only [inv_smul_smul]
  have hGammaTransport := fibreInterp_gl2_invariant p γ a b _ _ hab hγs z (fun v => z (γ⁻¹ • v)) hz
  have hA : Finset.univ.image a = {((-1 : ZMod p) : OnePoint (ZMod p)), ((-2 : ZMod p) : OnePoint (ZMod p)),
      OnePoint.infty} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, a, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    constructor
    · rintro (h | h | h) <;> simp [← h]
    · rintro (h | h | h) <;> simp [h]
  have hB : Finset.univ.image b = {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
      ((2 : ZMod p) : OnePoint (ZMod p))} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
      Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, b, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    constructor
    · rintro (h | h | h) <;> simp [← h]
    · rintro (h | h | h) <;> simp [h]
  rw [hA, hB] at hGammaTransport
  rw [← hGammaTransport]
  have hInvGammaTwo : γ⁻¹ • ((2 : ZMod p) : OnePoint (ZMod p)) = ((-1 : ZMod p) : OnePoint (ZMod p)) :=
    inv_smul_eq_iff.2 hGammaNegOne.symm
  have hi1 : γ⁻¹ • ((1 : ZMod p) : OnePoint (ZMod p)) = ((-2 : ZMod p) : OnePoint (ZMod p)) :=
    inv_smul_eq_iff.2 hGammaNegTwo.symm
  have hInvGammaZero : γ⁻¹ • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := inv_smul_eq_iff.2 hGammaInfty.symm
  unfold fibreInterp
  refine supportFiberLimit_congr p _ _ _ _ fun v hWitness => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hWitness
  have hinv : Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (K := PrimeFieldClosure p) p) (AuxiliaryTheory.PrimeCoordinates.embed2 (K := PrimeFieldClosure p) p u) = u :=
    Function.leftInverse_invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (K := PrimeFieldClosure p) p).injective u
  simp only [hinv]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · rw [h0, hInvGammaZero]
  · rw [h1, hi1]
  · rw [h2, hInvGammaTwo]

end ZetaTheory.GradedFlag
