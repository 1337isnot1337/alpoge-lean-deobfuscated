/- Reading edition
Defines lower and upper index masks and a shifted coefficient matrix built from cofactor
powers, with Taylor-shifted division coefficients, monicity and factorisation of the node
polynomial, and a degree bound.
-/

module

public import P.Zeta.N.NodePolynomialDivisionLifts
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.TruncationMatrices

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

def lowerMask (m : ℕ) : Matrix (Fin (2 * F.radius8) × Fin k) (Fin (2 * F.radius8) × Fin k) ℤ :=
  Matrix.diagonal fun p => if (p.1 : ℕ) < m then 1 else 0

def upperMask (m : ℕ) : Matrix (Fin (2 * F.radius8) × Fin k) (Fin (2 * F.radius8) × Fin k) ℤ :=
  Matrix.diagonal fun p => if m ≤ (p.1 : ℕ) then 1 else 0

def shiftedCoeffMatrix (b m : ℕ) : Matrix (Fin b × Fin k) (Fin (2 * F.radius8) × Fin k) ℤ :=
  Matrix.of fun rowIndex colIndex => if rowIndex.2 = colIndex.2 ∧ m ≤ (colIndex.1 : ℕ) then
    (((F.nodePolyExcept2 rowIndex.2).comp (Polynomial.X + Polynomial.C (F.node rowIndex.2))) ^ (2 * F.radius8 - m) *
      (Polynomial.X : ℤ[X]) ^ ((colIndex.1 : ℕ) - m)).coeff rowIndex.1 else 0

def taylorDivCoeff (Q : ℤ[X]) (a : ℤ) (j : ℕ) : ℤ[X] →ₗ[ℤ] ℤ :=
  (Polynomial.lcoeff ℤ j) ∘ₗ (Polynomial.aeval (Polynomial.X + Polynomial.C a : ℤ[X])).toLinearMap ∘ₗ
    Polynomial.divByMonicHom Q

theorem taylorDivCoeff_apply (Q : ℤ[X]) (a : ℤ) (j : ℕ) (p : ℤ[X]) :
    taylorDivCoeff Q a j p = ((p /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j := by
  simp only [taylorDivCoeff, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.divByMonicHom_apply,
    Polynomial.lcoeff_apply, Polynomial.comp_eq_aeval]

theorem sum_coeff_divByMonic_X_pow (Q : ℤ[X]) (a : ℤ) (j : ℕ) {N : ℕ} (P : ℤ[X]) (hP : P.natDegree < N) :
    ∑ n : Fin N, (((Polynomial.X : ℤ[X]) ^ (n : ℕ) /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j *
      P.coeff n = ((P /ₘ Q).comp (Polynomial.X + Polynomial.C a)).coeff j := by
  rw [← taylorDivCoeff_apply]
  conv_rhs => rw [P.as_sum_range' N hP]
  rw [map_sum, Fin.sum_univ_eq_sum_range (fun n => ((((Polynomial.X : ℤ[X]) ^ n /ₘ Q).comp
    (Polynomial.X + Polynomial.C a)).coeff j * P.coeff n))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Polynomial.smul_X_eq_monomial, LinearMap.map_smul, taylorDivCoeff_apply, smul_eq_mul, mul_comm]

theorem nodePoly_monic3 : F.nodePoly3.Monic :=
  Polynomial.monic_prod_of_monic _ _ fun w _ => Polynomial.monic_X_sub_C _

theorem nodePoly_eq_mul_cofactor2 (v : Fin k) : F.nodePoly3 = (Polynomial.X - Polynomial.C (F.node v)) * F.nodePolyExcept2 v := by
  rw [UniformNodeData.nodePoly3, UniformNodeData.nodePolyExcept2]
  exact (Finset.mul_prod_erase _ (fun w => Polynomial.X - Polynomial.C (F.node w)) (Finset.mem_univ v)).symm

theorem natDegree_cofactor_power_lt (j' : Fin (2 * F.radius8)) (v' : Fin k) :
    ((Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ) * F.nodePolyExcept2 v' ^ (2 * F.radius8)).natDegree <
      k * (2 * F.radius8) := by
  have hPi : (F.nodePolyExcept2 v').natDegree ≤ k - 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    rw [Finset.sum_congr rfl fun x _ => Polynomial.natDegree_X_sub_C (F.node x)]
    simp [Finset.card_erase_of_mem]
  have h1 : ((Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ)).natDegree ≤ (j' : ℕ) :=
    Polynomial.natDegree_pow_le.trans (by rw [Polynomial.natDegree_X_sub_C, mul_one])
  have h2 : (F.nodePolyExcept2 v' ^ (2 * F.radius8)).natDegree ≤ 2 * F.radius8 * (k - 1) :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hPi)
  have hOneLeK : 1 ≤ k := by have := F.two_le; omega
  have e0 : ∀ r K : ℕ, 1 ≤ K → r * (K - 1) + r = K * r := by
    intro r K hK
    obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le hK
    rw [Nat.add_sub_cancel_left]
    ring
  have e : 2 * F.radius8 * (k - 1) + 2 * F.radius8 = k * (2 * F.radius8) := e0 _ _ hOneLeK
  have hj : (j' : ℕ) < 2 * F.radius8 := j'.2
  calc _ ≤ (j' : ℕ) + 2 * F.radius8 * (k - 1) := Polynomial.natDegree_mul_le.trans (add_le_add h1 h2)
    _ < k * (2 * F.radius8) := by rw [← e, add_comm (2 * F.radius8 * (k - 1))]; exact Nat.add_lt_add_right hj _

theorem divMatrix_mul_projector_mul_upperMask {b m : ℕ} (h : m + b ≤ 2 * F.radius8) :
    BlockChain.divCoeffMatrix F b m * F.nodeInterpolationMatrix * upperMask F m = shiftedCoeffMatrix F b m := by
  ext ⟨j, v⟩ ⟨j', v'⟩
  rw [upperMask, Matrix.mul_diagonal, Matrix.mul_apply]
  simp only [BlockChain.divCoeffMatrix, UniformNodeData.nodeInterpolationMatrix, shiftedCoeffMatrix, Matrix.of_apply]
  rw [sum_coeff_divByMonic_X_pow _ _ _ _ (natDegree_cofactor_power_lt F j' v')]
  by_cases hj : m ≤ (j' : ℕ)
  · simp only [hj, if_true, mul_one, and_true]
    have hm : m ≤ 2 * F.radius8 := by omega
    have hP : (Polynomial.X - Polynomial.C (F.node v')) ^ (j' : ℕ) * F.nodePolyExcept2 v' ^ (2 * F.radius8) =
        F.nodePoly3 ^ m * ((Polynomial.X - Polynomial.C (F.node v')) ^ ((j' : ℕ) - m) *
          F.nodePolyExcept2 v' ^ (2 * F.radius8 - m)) := by
      rw [nodePoly_eq_mul_cofactor2 F v', mul_pow, ← pow_mul_pow_sub (Polynomial.X - Polynomial.C (F.node v')) hj,
        ← pow_mul_pow_sub (F.nodePolyExcept2 v') hm]
      ring
    rw [hP, Polynomial.mul_divByMonic_cancel_left _ ((nodePoly_monic3 F).pow m), Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    by_cases hWitness : v = v'
    · subst hWitness
      rw [if_pos rfl, add_sub_cancel_right, mul_comm]
    · rw [if_neg hWitness]
      have hdvd : (Polynomial.X : ℤ[X]) ∣ (F.nodePolyExcept2 v').comp (Polynomial.X + Polynomial.C (F.node v)) := by
        have hX : (Polynomial.X - Polynomial.C (F.node v)).comp (Polynomial.X + Polynomial.C (F.node v)) =
            (Polynomial.X : ℤ[X]) := by simp
        rw [UniformNodeData.nodePolyExcept2, Polynomial.prod_comp]
        have hd : (Polynomial.X - Polynomial.C (F.node v)).comp (Polynomial.X + Polynomial.C (F.node v)) ∣
            ∏ w ∈ Finset.univ.erase v',
              (Polynomial.X - Polynomial.C (F.node w)).comp (Polynomial.X + Polynomial.C (F.node v)) :=
          Finset.dvd_prod_of_mem
            (fun w => (Polynomial.X - Polynomial.C (F.node w)).comp (Polynomial.X + Polynomial.C (F.node v)))
            (Finset.mem_erase.2 ⟨hWitness, Finset.mem_univ v⟩)
        rwa [hX] at hd
      obtain ⟨q, hq⟩ := hdvd
      have hJLt : (j : ℕ) < 2 * F.radius8 - m := by have := j.2; omega
      rw [hq, mul_pow, show ∀ A B : ℤ[X], A * (Polynomial.X ^ (2 * F.radius8 - m) * B) =
          Polynomial.X ^ (2 * F.radius8 - m) * (A * B) from fun A B => by ring,
        Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  · simp [hj]

end ZetaTheory.Probabilistic.TruncationMatrices
