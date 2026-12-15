/- Reading edition
Builds division coefficient matrices and remainder lift matrices for powers of the node
polynomial, proving their products give a fixed matrix in range and vanish when the shift
is too large.
-/

module

public import P.Zeta.S.SampledJetSpacesAndLocalWeights

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.PolyDivisionLifts

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Polynomial

theorem sum_coeff_divByMonic_comp (P q : ℤ[X]) (j N : ℕ) (g : ℤ[X]) (hg : g.natDegree < N) :
    ∑ n : Fin N, ((Polynomial.X ^ (n : ℕ) /ₘ P).comp q).coeff j * g.coeff n =
      ((g /ₘ P).comp q).coeff j := by
  let L : ℤ[X] →ₗ[ℤ] ℤ :=
    (lcoeff ℤ j).comp ((compRingHom q).toIntAlgHom.toLinearMap.comp (divByMonicHom P))
  have hL : ∀ p, L p = ((p /ₘ P).comp q).coeff j := fun p => rfl
  calc ∑ n : Fin N, ((Polynomial.X ^ (n : ℕ) /ₘ P).comp q).coeff j * g.coeff n
      = ∑ n ∈ Finset.range N, L (g.coeff n • Polynomial.X ^ n) := by
        rw [Fin.sum_univ_eq_sum_range (fun n => ((Polynomial.X ^ n /ₘ P).comp q).coeff j * g.coeff n)]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [map_smul, hL, smul_eq_mul, mul_comm]
    _ = L (∑ n ∈ Finset.range N, g.coeff n • Polynomial.X ^ n) := (map_sum L _ _).symm
    _ = L g := by
        congr 1
        conv_rhs => rw [g.as_sum_range' N hg]
        simp only [← C_mul_X_pow_eq_monomial, smul_eq_C_mul]
    _ = ((g /ₘ P).comp q).coeff j := hL g

theorem coeff_taylor_eq_zero_of_dvd {a : ℤ} {s j : ℕ} {p : ℤ[X]}
    (hp : (Polynomial.X - C a) ^ s ∣ p) (hj : j < s) : (p.comp (Polynomial.X + C a)).coeff j = 0 := by
  obtain ⟨h, rfl⟩ := hp
  rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, coeff_X_pow_mul',
    ite_eq_right (by omega)]

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem nodePoly_monic2 : F.nodePoly3.Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (F.node w)

theorem X_sub_node_dvd_nodePoly (v : Fin k) : (Polynomial.X - C (F.node v)) ∣ F.nodePoly3 :=
  Finset.dvd_prod_of_mem (fun w => Polynomial.X - C (F.node w)) (Finset.mem_univ v)

theorem nat_degree_node_poly : F.nodePoly3.natDegree = k := by
  unfold UniformNodeData.nodePoly3
  rw [natDegree_prod_of_monic]
  · simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  · intro w _
    exact monic_X_sub_C _

theorem natDegree_modByMonic_lt2 (m c : ℕ) :
    ((F.nodePoly3 ^ m * Polynomial.X ^ c) %ₘ F.nodePoly3 ^ (2 * F.radius8)).natDegree < k * (2 * F.radius8) := by
  have hNatDegree : (F.nodePoly3 ^ (2 * F.radius8)).natDegree = k * (2 * F.radius8) := by
    rw [natDegree_pow, nat_degree_node_poly]
    ring
  have hpos : 0 < k * (2 * F.radius8) :=
    Nat.mul_pos (by have := F.two_le; omega) (by have := F.one_le_radius; omega)
  rw [← hNatDegree]
  refine natDegree_modByMonic_lt _ ((nodePoly_monic2 F).pow _) fun h => ?_
  rw [h, natDegree_one] at hNatDegree
  omega

theorem eq_shifted_expansion (m c : ℕ) (h : m ≤ 2 * F.radius8) :
    (F.nodePoly3 ^ m * Polynomial.X ^ c) %ₘ F.nodePoly3 ^ (2 * F.radius8) =
      F.nodePoly3 ^ m * (Polynomial.X ^ c - F.nodePoly3 ^ (2 * F.radius8 - m) *
        ((F.nodePoly3 ^ m * Polynomial.X ^ c) /ₘ F.nodePoly3 ^ (2 * F.radius8))) := by
  have hp : F.nodePoly3 ^ (2 * F.radius8) = F.nodePoly3 ^ m * F.nodePoly3 ^ (2 * F.radius8 - m) := by
    rw [← pow_add]
    congr 1
    omega
  rw [Polynomial.modByMonic_eq_sub_mul_div]
  generalize (F.nodePoly3 ^ m * Polynomial.X ^ c) /ₘ F.nodePoly3 ^ (2 * F.radius8) = Q
  rw [hp]
  ring

theorem modByMonic_divByMonic_eq (m c : ℕ) (h : m ≤ 2 * F.radius8) :
    ((F.nodePoly3 ^ m * Polynomial.X ^ c) %ₘ F.nodePoly3 ^ (2 * F.radius8)) /ₘ F.nodePoly3 ^ m =
      Polynomial.X ^ c - F.nodePoly3 ^ (2 * F.radius8 - m) *
        ((F.nodePoly3 ^ m * Polynomial.X ^ c) /ₘ F.nodePoly3 ^ (2 * F.radius8)) := by
  rw [eq_shifted_expansion F m c h, mul_divByMonic_cancel_left _ ((nodePoly_monic2 F).pow _)]

theorem nodePoly_pow_dvd_modByMonic {m c d : ℕ} (hd : d ≤ m) :
    F.nodePoly3 ^ d ∣ (F.nodePoly3 ^ m * Polynomial.X ^ c) %ₘ F.nodePoly3 ^ (2 * F.radius8) := by
  rcases le_or_gt m (2 * F.radius8) with h | h
  · rw [eq_shifted_expansion F m c h]
    exact (pow_dvd_pow _ hd).mul_right _
  · rw [(modByMonic_eq_zero_iff_dvd ((nodePoly_monic2 F).pow _)).2 ((pow_dvd_pow _ h.le).mul_right _)]
    exact dvd_zero _

end ZetaTheory.Probabilistic.PolyDivisionLifts

namespace ZetaTheory.Probabilistic.BlockChain

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

def divCoeffMatrix (b m : ℕ) : Matrix (Fin b × Fin k) (Fin (k * (2 * F.radius8))) ℤ :=
  Matrix.of fun rowIdx2 n => (((Polynomial.X : ℤ[X]) ^ (n : ℕ) /ₘ F.nodePoly3 ^ m).comp
    (Polynomial.X + Polynomial.C (F.node rowIdx2.2))).coeff rowIdx2.1

def lift (m e : ℕ) : Matrix (Fin (k * (2 * F.radius8))) (Fin e) ℤ :=
  Matrix.of fun n c => ((F.nodePoly3 ^ m * (Polynomial.X : ℤ[X]) ^ (c : ℕ)) %ₘ F.nodePoly3 ^ (2 * F.radius8)).coeff n

theorem divCoeffMatrix_mul_lift {b m : ℕ} (h : m + b ≤ 2 * F.radius8) (e : ℕ) :
    divCoeffMatrix F b m * lift F m e = F.taylorCoeffMatrix2 b e := by
  ext rowIdx2 c
  rw [Matrix.mul_apply]
  simp only [divCoeffMatrix, lift, Matrix.of_apply, UniformNodeData.taylorCoeffMatrix2]
  rw [PolyDivisionLifts.sum_coeff_divByMonic_comp _ _ _ _ _ (PolyDivisionLifts.natDegree_modByMonic_lt2 F m c),
    PolyDivisionLifts.modByMonic_divByMonic_eq F m c (by omega), sub_comp, coeff_sub, X_pow_comp,
    coeff_X_add_C_pow, PolyDivisionLifts.coeff_taylor_eq_zero_of_dvd (s := b) ?_ rowIdx2.1.isLt, sub_zero, mul_comm]
  exact (pow_dvd_pow_of_dvd (PolyDivisionLifts.X_sub_node_dvd_nodePoly F rowIdx2.2) b).trans
    ((pow_dvd_pow _ (by omega)).mul_right _)

theorem divCoeffMatrix_mul_lift_eq_zero {b m m' : ℕ} (h : m' + b ≤ m) (e : ℕ) :
    divCoeffMatrix F b m' * lift F m e = 0 := by
  ext rowIdx2 c
  rw [Matrix.mul_apply]
  simp only [divCoeffMatrix, lift, Matrix.of_apply, Matrix.zero_apply]
  rw [PolyDivisionLifts.sum_coeff_divByMonic_comp _ _ _ _ _ (PolyDivisionLifts.natDegree_modByMonic_lt2 F m c)]
  obtain ⟨r, hr⟩ := PolyDivisionLifts.nodePoly_pow_dvd_modByMonic F (c := c) h
  rw [hr, pow_add, mul_assoc, mul_divByMonic_cancel_left _ ((PolyDivisionLifts.nodePoly_monic2 F).pow _)]
  exact PolyDivisionLifts.coeff_taylor_eq_zero_of_dvd
    ((pow_dvd_pow_of_dvd (PolyDivisionLifts.X_sub_node_dvd_nodePoly F rowIdx2.2) b).mul_right _) rowIdx2.1.isLt

end ZetaTheory.Probabilistic.BlockChain
