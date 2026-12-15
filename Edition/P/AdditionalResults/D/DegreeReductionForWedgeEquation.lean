/- Reading edition
Reduces a matrix equation involving Jacobian conjugation to degree-two solutions,
identifies them as wedges with linear forms, and extracts a linear solution of a
coboundary-type equation.
-/

import P.AdditionalResults.W.WedgeMatricesAndJacobianTransport
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace SupplementaryConditions.ThetaHeights
open MvPolynomial hiding funext
open IntermediateField Matrix BoundContext
noncomputable section

variable {k ι Ω : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
omit [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] in
theorem homogeneousComponent_self {P : MvPolynomial ι k} {n : ℕ} (h : P.IsHomogeneous n) : homogeneousComponent n P = P :=
  (homogeneousComponent_of_mem ((mem_homogeneousSubmodule n P).2 h)).trans (if_pos rfl)
omit [IsAlgClosed k] [CharZero k] [DecidableEq ι] in
theorem exists_degree_two_solution {n : ℕ} (h : HomogeneousSelfMap (n + 1) F) (B w : Matrix ι ι (MvPolynomial ι k)) (c : k) (hChainY2 : w ∈ skewCompatibleSubmodule X)
    (hB : ∀ i j, (B i j).IsHomogeneous ((n + 1) * 2)) (e : w.map (bind₁ F) = B + c • (jacobianMatrix9 F * w * (jacobianMatrix9 F)ᵀ)) :
    ∃ w : Matrix ι ι (MvPolynomial ι k), (∀ i j, (w i j).IsHomogeneous 2) ∧ w ∈ skewCompatibleSubmodule X ∧
      w.map (bind₁ F) = B + c • (jacobianMatrix9 F * w * (jacobianMatrix9 F)ᵀ) := by
  have hCVarHomog : ∀ i j, (jacobianMatrix9 F i j).IsHomogeneous n := fun i j => (h.hom i).pderiv
  refine ⟨of fun i j => homogeneousComponent 2 (w i j), fun i j => homogeneousComponent_isHomogeneous _ _,
    ⟨fun i j => ?_, fun i j l => ?_⟩, Matrix.ext fun i j => ?_⟩
  · rw [of_apply, of_apply, hChainY2.1 i j, map_neg]
  · have : homogeneousComponent (1 + 2) (X i * w j l + X l * w i j) = homogeneousComponent (1 + 2) (X j * w i l) := by
      rw [hChainY2.2 i j l]
    rw [map_add, homogeneousComponent_mul_homogeneous3 (isHomogeneous_X k i), homogeneousComponent_mul_homogeneous3 (isHomogeneous_X k l), homogeneousComponent_mul_homogeneous3 (isHomogeneous_X k j)] at this
    exact this
  · have e1 : bind₁ F (w i j) = _ := (congrFun₂ e i j).trans (partitionEntropy c _ _ _ i j)
    rw [partitionEntropy, Matrix.map_apply, of_apply, ← h.homogeneousComponent_bind, e1, map_add, homogeneousComponent_self (hB i j), map_smul, map_sum]
    refine congrArg (fun t => B i j + c • t) (Finset.sum_congr rfl fun b _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (n + 1) * 2 = n + n + 2 by ring]
    exact homogeneousComponent_mul_homogeneous3 ((hCVarHomog i a).mul (hCVarHomog j b)) _ 2
omit [IsAlgClosed k] in
theorem eq_wedge_of_degree_two [Nonempty ι] (w : Matrix ι ι (MvPolynomial ι k)) (pointFiltration : ∀ i j, (w i j).IsHomogeneous 2) (hChainY2 : w ∈ skewCompatibleSubmodule X) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ w = wedgeMatrix X η := by
  have n0 : (Fintype.card ι : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hPderivMulX : ∀ (a : ι) (u : ι → MvPolynomial ι k), ∑ i, pderiv i (X a * u i) = X a * ∑ i, pderiv i (u i) + u a := fun a u => by
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, pderiv_X, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  refine ⟨fun j => (Fintype.card ι : k)⁻¹ • ∑ i, pderiv i (w i j), fun j => (homogeneousSubmodule ι k 1).smul_mem _
    (Submodule.sum_mem _ fun i _ => (pointFiltration i j).pderiv), Matrix.ext fun j l => ?_⟩
  have hPderivSum : ∑ i, pderiv i (X i * w j l) = 2 * w j l + (Fintype.card ι : MvPolynomial ι k) * w j l := by
    simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, pderiv_X_self, mul_one, (pointFiltration j l).sum_X_mul_pderiv,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_ofNat]
  have hPderivIdentity : ∑ i, pderiv i (X i * w j l) + ∑ i, pderiv i (X l * w i j) = ∑ i, pderiv i (X j * w i l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [← map_add, hChainY2.2 i j l]
  rw [hPderivSum, hPderivMulX l fun i => w i j, hPderivMulX j fun i => w i l] at hPderivIdentity
  have hAntisymm : w l j = -w j l := hChainY2.1 j l
  rw [wedge_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub, eq_inv_smul_iff₀ n0, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
  linear_combination hPderivIdentity - hAntisymm
theorem exists_linear_solution_of_wedge [Nontrivial ι] {n : ℕ} (h : HomogeneousSelfMap (n + 1) F) (B η : ι → MvPolynomial ι k) (hB : ∀ i, (B i).IsHomogeneous (n + 1))
    (h1 : ∀ i, (η i).IsHomogeneous 1) (e : (wedgeMatrix X η).map (bind₁ F) = wedgeMatrix F (B + jacobianMatrix9 F *ᵥ η)) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ ∀ i, B i + (jacobianMatrix9 F *ᵥ η) i = bind₁ F (η i) := by
  have hCVarHomog : ∀ i j, (jacobianMatrix9 F i j).IsHomogeneous n := fun i j => (h.hom i).pderiv
  obtain ⟨G, hG⟩ : ∃ G : ι → MvPolynomial ι k, ∀ i, G i = B i + (jacobianMatrix9 F *ᵥ η) i - bind₁ F (η i) := ⟨_, fun _ => rfl⟩
  have g1 : ∀ i j, F i * G j = G i * F j := fun i j => by
    have := congrFun₂ e i j
    simp only [Matrix.map_apply, wedge_apply, map_sub, map_mul, bind₁_X_right, Pi.add_apply] at this
    rw [hG, hG]
    linear_combination -this
  obtain ⟨i, j, hijNe⟩ := exists_pair_ne ι
  have c := h.wittAdditionPullback (a := X i) (b := X j) ((X_prime (i := i)).irreducible.isRelPrime_iff_not_dvd.2 (mt X_dvd_X.1 hijNe))
  rw [bind₁_X_right, bind₁_X_right] at c
  obtain ⟨r, hr⟩ : F i ∣ G i := c.dvd_of_dvd_mul_right ⟨_, (g1 i j).symm⟩
  have hGHomog : (G i).IsHomogeneous (n + 1 + 0) := by
    have a1 : ((jacobianMatrix9 F *ᵥ η) i).IsHomogeneous (n + 1) :=
      IsHomogeneous.sum Finset.univ (fun l => jacobianMatrix9 F i l * η l) _ fun l _ => (hCVarHomog i l).mul (h1 l)
    have a2 := (h1 i).aeval F h.hom
    rw [mul_one] at a2
    rw [hG]
    exact ((hB i).add a1).sub a2
  have g2 := homogeneousComponent_mul_homogeneous3 (h.hom i) r 0
  rw [← hr, homogeneousComponent_self hGHomog, homogeneousComponent_zero] at g2
  have n1 : (n : k) ≠ 0 := Nat.cast_ne_zero.2 (by have := h.two; omega)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : k, r.coeff 0 = ρ * n := ⟨r.coeff 0 / n, (div_mul_cancel₀ _ n1).symm⟩
  rw [hρ] at g2
  have hFNe : F i ≠ 0 := by
    have := h.bind_ne_zero (X_ne_zero i)
    rwa [bind₁_X_right] at this
  refine ⟨η - ρ • (X : ι → MvPolynomial ι k), fun l => (homogeneousSubmodule ι k 1).sub_mem (h1 l)
    (Submodule.smul_mem _ _ (isHomogeneous_X k l)), fun l => ?_⟩
  have hGEq : G l = C (ρ * n) * F l := mul_left_cancel₀ hFNe (by rw [g1 i l, g2, mul_assoc])
  rw [hG] at hGEq
  rw [mulVec_sub, mulVec_smul, jacobian_mulVec_X_eq_smul h.hom]
  simp only [Pi.sub_apply, Pi.smul_apply, map_sub, map_smul, bind₁_X_right]
  simp only [smul_eq_C_mul, map_mul, map_add, map_one, Nat.cast_succ] at hGEq ⊢
  linear_combination hGEq
theorem HomogeneousSelfMap.exists_linear_correction [Nontrivial ι] (h : HomogeneousSelfMap d F) (B : ι → MvPolynomial ι k) (hB : ∀ i, (B i).IsHomogeneous d)
    (w : Matrix ι ι (MvPolynomial ι k)) (hChainY2 : w ∈ skewCompatibleSubmodule X) (e : w.map (bind₁ F) = wedgeMatrix F B + (d : k)⁻¹ • (jacobianMatrix9 F * w * (jacobianMatrix9 F)ᵀ)) :
    ∃ η : ι → MvPolynomial ι k, (∀ i, (η i).IsHomogeneous 1) ∧ ∀ i, B i + (jacobianMatrix9 F *ᵥ η) i = bind₁ F (η i) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by have := h.two; omega⟩
  obtain ⟨w, pointFiltration, hChainY2, e⟩ := exists_degree_two_solution h _ w _ hChainY2 (fun i j => by
    rw [mul_two, wedge_apply]
    exact ((h.hom i).mul (hB j)).sub ((hB i).mul (h.hom j))) e
  obtain ⟨η, h1, rfl⟩ := eq_wedge_of_degree_two w pointFiltration hChainY2
  exact exists_linear_solution_of_wedge h B η hB h1 (e.trans (wedge_jacobian_identity n.succ_ne_zero (jacobian_mulVec_X_eq_smul h.hom) B η))

end
end SupplementaryConditions.ThetaHeights
