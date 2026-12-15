/- Reading edition
Studies polynomial truncation below degree i and builds an interpolation over distinct
nodes equal to a remainder modulo a node product power, yielding a factorisation of the
lift matrix through a projector.
-/

module

public import P.Zeta.N.NodePolynomialDivisionLifts
public import P.ZeroEstimates.S.SaturatedFamiliesAndTruncatedJets
public import P.Auxiliary.P.PolynomialCoefficientMatrices

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.BlockChain.LiftInverse

open AuxiliaryTheory AuxiliaryTheory.LocalModels Matrix Polynomial
open AuxiliaryTheory.ArithmeticModel hiding X

section Poly

def translateWitt (i : ℕ) (f : ℚ[X]) : ℚ[X] := ∑ r : Fin i, C (f.coeff r) * X ^ (r : ℕ)

theorem coeff_truncate3 (i : ℕ) (f : ℚ[X]) (d : ℕ) : (translateWitt i f).coeff d = if d < i then f.coeff d else 0 := by
  simp only [translateWitt, finset_sum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨d, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h'
      exact hb (Fin.ext h'.symm)
    · simp
  · refine Finset.sum_eq_zero fun r _ => ?_
    rw [if_neg]
    intro h'
    exact h (h' ▸ r.isLt)

theorem degree_truncate_lt (i : ℕ) (f : ℚ[X]) : (translateWitt i f).degree < i := degree_sum_fin_lt _

theorem natDegree_truncate_le (i : ℕ) (f : ℚ[X]) : (translateWitt i f).natDegree ≤ i - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro r _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := r.isLt; omega)

theorem X_pow_dvd_sub_truncate (i : ℕ) (f : ℚ[X]) : X ^ i ∣ f - translateWitt i f := by
  rw [X_pow_dvd_iff]
  intro d hd
  rw [coeff_sub, coeff_truncate3, if_pos hd, sub_self]

theorem X_sub_pow_dvd_comp {i : ℕ} {g : ℚ[X]} (a : ℚ) (h : X ^ i ∣ g) :
    (X - C a) ^ i ∣ g.comp (X - C a) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.comp (X - C a), by rw [mul_comp, X_pow_comp]⟩

theorem local_inverse_dvd {i : ℕ} (a : ℚ) (P q : ℚ[X])
    (hq : ∀ j < i, (q * P.comp (X + C a) ^ i).coeff j = if j = 0 then 1 else 0) (c : ℕ) :
    (X - C a) ^ i ∣ (translateWitt i (q * translateWitt i ((X + C a) ^ c))).comp (X - C a) * P ^ i - X ^ c := by
  have h1 : X ^ i ∣ q * P.comp (X + C a) ^ i - 1 := by
    rw [X_pow_dvd_iff]
    intro d hd
    rw [coeff_sub, hq d hd, coeff_one]
    simp
  have h2 := X_pow_dvd_sub_truncate i (q * translateWitt i ((X + C a) ^ c))
  have h3 := X_pow_dvd_sub_truncate i ((X + C a) ^ c)
  have h4 : X ^ i ∣ translateWitt i (q * translateWitt i ((X + C a) ^ c)) * P.comp (X + C a) ^ i - (X + C a) ^ c := by
    have e : translateWitt i (q * translateWitt i ((X + C a) ^ c)) * P.comp (X + C a) ^ i - (X + C a) ^ c =
        translateWitt i ((X + C a) ^ c) * (q * P.comp (X + C a) ^ i - 1) - ((X + C a) ^ c - translateWitt i ((X + C a) ^ c))
          - (q * translateWitt i ((X + C a) ^ c) - translateWitt i (q * translateWitt i ((X + C a) ^ c))) * P.comp (X + C a) ^ i := by
      ring
    rw [e]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right h1 _) h3) (dvd_mul_of_dvd_left h2 _)
  have h5 := X_sub_pow_dvd_comp a h4
  have e2 : (X + C a).comp (X - C a) = X := by simp
  simpa only [sub_comp, mul_comp, pow_comp, comp_assoc, e2, comp_X] using h5

theorem prod_pow_dvd_interpolation_sub {k : ℕ} (a : Fin k → ℚ) (ha : Function.Injective a) {s i : ℕ} (q : Fin k → ℚ[X])
    (hq : ∀ v, ∀ j < i, (q v * (∏ w ∈ Finset.univ.erase v, (X - C (a w))).comp (X + C (a v)) ^ i).coeff j
      = if j = 0 then 1 else 0) (c : ℕ) :
    (∏ w, (X - C (a w))) ^ (s + i) ∣ ∑ v, (X - C (a v)) ^ s *
        (translateWitt i (q v * translateWitt i ((X + C (a v)) ^ c))).comp (X - C (a v)) *
        (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i) - (∏ w, (X - C (a w))) ^ s * X ^ c := by
  have hL : (∏ w, (X - C (a w))) ^ (s + i) = ∏ w, (X - C (a w)) ^ (s + i) :=
    (Finset.prod_pow _ _ _).symm
  rw [hL]
  refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy => ((pairwise_coprime_X_sub_C ha) hxy).pow)
    fun v _ => ?_
  obtain ⟨t, ht⟩ := local_inverse_dvd (a v) (∏ w ∈ Finset.univ.erase v, (X - C (a w))) (q v) (hq v) c
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), add_sub_right_comm]
  refine dvd_add ⟨(∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ s * t, ?_⟩
    (Finset.dvd_sum fun w hw => ?_)
  · rw [← Finset.mul_prod_erase Finset.univ (fun w => X - C (a w)) (Finset.mem_univ v)]
    rw [mul_pow, pow_add, pow_add]
    linear_combination ((X - C (a v)) ^ s * (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ s) * ht
  · apply Dvd.dvd.mul_left
    apply pow_dvd_pow_of_dvd
    exact Finset.dvd_prod_of_mem (fun w' => X - C (a w'))
      (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hw).symm, Finset.mem_univ v⟩)

theorem interpolation_eq_modByMonic {k : ℕ} (hk : 0 < k) (a : Fin k → ℚ) (ha : Function.Injective a) {s i : ℕ}
    (hsi : 0 < s + i) (q : Fin k → ℚ[X])
    (hq : ∀ v, ∀ j < i, (q v * (∏ w ∈ Finset.univ.erase v, (X - C (a w))).comp (X + C (a v)) ^ i).coeff j
      = if j = 0 then 1 else 0) (c : ℕ) :
    ∑ v, (X - C (a v)) ^ s * (translateWitt i (q v * translateWitt i ((X + C (a v)) ^ c))).comp (X - C (a v)) *
        (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i) =
      ((∏ w, (X - C (a w))) ^ s * X ^ c) %ₘ (∏ w, (X - C (a w))) ^ (s + i) := by
  have hm : (∏ w, (X - C (a w))).Monic := monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)
  have hPowMonic : ((∏ w, (X - C (a w))) ^ (s + i)).Monic := hm.pow _
  rw [← modByMonic_eq_of_dvd_sub hPowMonic (prod_pow_dvd_interpolation_sub a ha q hq c), (modByMonic_eq_self_iff hPowMonic).2]
  apply degree_lt_degree
  rw [hm.natDegree_pow, natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  have hb : ∀ v ∈ (Finset.univ : Finset (Fin k)), natDegree ((X - C (a v)) ^ s *
      (translateWitt i (q v * translateWitt i ((X + C (a v)) ^ c))).comp (X - C (a v)) *
      (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i)) ≤ s + i - 1 + (s + i) * (k - 1) := by
    intro v _
    have e1 : ((X - C (a v)) ^ s).natDegree = s := by
      rw [(monic_X_sub_C (a v)).natDegree_pow, natDegree_X_sub_C, mul_one]
    have e2 : ((translateWitt i (q v * translateWitt i ((X + C (a v)) ^ c))).comp (X - C (a v))).natDegree ≤ i - 1 := by
      rw [natDegree_comp, natDegree_X_sub_C, mul_one]
      exact natDegree_truncate_le _ _
    have hNatDegreeEq : ((∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i)).natDegree = (s + i) * (k - 1) := by
      rw [(monic_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)).natDegree_pow,
        natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C (a w)]
      simp [natDegree_X_sub_C, Finset.card_erase_of_mem]
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · subst h0
      simp [translateWitt]
    · calc _ ≤ _ := natDegree_mul_le
        _ ≤ _ := add_le_add natDegree_mul_le le_rfl
        _ ≤ _ := by
          rw [e1, hNatDegreeEq]
          generalize (s + i) * (k - 1) = M at *
          omega
  refine (natDegree_sum_le_of_forall_le _ _ hb).trans_lt ?_
  show s + i - 1 + (s + i) * (k - 1) < (s + i) * k
  have h1 : (s + i) * k = (s + i) * (k - 1) + (s + i) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    ring
  rw [h1]
  generalize (s + i) * (k - 1) = M
  omega

theorem comp_eq_sum_of_degree_lt {p : ℚ[X]} {R : ℕ} (hp : p.degree < R) (r : ℚ[X]) :
    p.comp r = ∑ j : Fin R, C (p.coeff j) * r ^ (j : ℕ) := by
  conv_lhs => rw [← PolynomialAction2.sum_coeff_mul_X_pow_eq hp]
  simp only [sum_comp, mul_comp, C_comp, X_pow_comp]

theorem degree_X_pow_mul_truncate_lt (s i : ℕ) (f : ℚ[X]) : (X ^ s * translateWitt i f).degree < ((s + i : ℕ) : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro d hd
  rw [coeff_X_pow_mul', coeff_truncate3]
  split_ifs <;> first | rfl | omega

end Poly

theorem mul_apply_eq_mulVec {α β γ : Type} [Fintype β] (M : Matrix α β ℚ) (N : Matrix β γ ℚ)
    (x : α) (y : γ) : (M * N) x y = (M *ᵥ fun l => N l y) x := rfl

theorem trunc_mul_sym_pow_shear_apply (a : ℚ) (i e : ℕ) (l : Fin i) (c : Fin e) :
    (trunc ℚ i e * symPowMatrix !![1, a; 0, 1] e) l c = ((X + C a) ^ (c : ℕ)).coeff l := by
  rw [Matrix.mul_apply]
  have hf : ∀ m : Fin e, symPowMatrix !![1, a; 0, 1] e m c = ((X + C a) ^ (c : ℕ)).coeff m := by
    intro m
    simp [symPowMatrix, linearForm]
  simp only [hf, trunc]
  by_cases hle : (l : ℕ) < e
  · rw [Finset.sum_eq_single ⟨l, hle⟩ (fun b _ hb => by rw [if_neg (fun h => hb (Fin.ext h.symm)), zero_mul])
      (by simp)]
    simp
  · rw [Finset.sum_eq_zero (fun b _ => by rw [if_neg (fun h : (l : ℕ) = b => hle (by rw [h]; exact b.isLt)), zero_mul])]
    rw [coeff_eq_zero_of_natDegree_lt]
    exact lt_of_le_of_lt (natDegree_pow_le_of_le _ (natDegree_X_add_C a).le) (by have := c.isLt; omega)

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

def inverseLiftMatrix (q : Fin k → ℚ[X]) (i e : ℕ) : Matrix (Fin (2 * F.radius8) × Fin k) (Fin e) ℚ :=
  Matrix.of fun row n => (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - i)) i (2 * F.radius8) *
    multMatrix (q row.2) i i * truncInvSymPow (F.E.g row.2) i e) row.1 n

theorem inverseLiftMatrix_apply (q : Fin k → ℚ[X]) (i e : ℕ) (j : Fin (2 * F.radius8)) (v : Fin k) (c : Fin e) :
    inverseLiftMatrix F q i e (j, v) c =
      (X ^ (2 * F.radius8 - i) * translateWitt i (q v * translateWitt i ((X + C (F.node v : ℚ)) ^ (c : ℕ)))).coeff j := by
  have hg : F.E.g v = !![1, -(F.node v : ℚ); 0, 1] := by
    rw [F.E.cast v, F.mappedLift_eq v]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [ZetaTheory.Probabilistic.shear6, intMatrixCast]
  have hTranslateEq : (fun l => truncInvSymPow (F.E.g v) i e l c) =
      PolynomialAction2.conjugationEndomorphism i (translateWitt i ((X + C (F.node v : ℚ)) ^ (c : ℕ))) := by
    funext l
    rw [hg, ZeroEstimates.truncInvSymPow_shear, trunc_mul_sym_pow_shear_apply]
    simp only [PolynomialAction2.conjugationEndomorphism, coeff_truncate3, if_pos l.isLt]
  have hcol : (fun l => (multMatrix (q v) i i * truncInvSymPow (F.E.g v) i e) l c) =
      PolynomialAction2.conjugationEndomorphism i (translateWitt i (q v * translateWitt i ((X + C (F.node v : ℚ)) ^ (c : ℕ)))) := by
    funext l
    rw [mul_apply_eq_mulVec, hTranslateEq, PolynomialAction2.multMatrix_mulVec_coeffVector _ (degree_truncate_lt _ _)]
    simp only [PolynomialAction2.conjugationEndomorphism, coeff_truncate3, if_pos l.isLt]
  unfold inverseLiftMatrix
  rw [Matrix.of_apply, Matrix.mul_assoc, mul_apply_eq_mulVec, hcol,
    PolynomialAction2.multMatrix_mulVec_coeffVector _ (degree_truncate_lt _ _)]
  rfl

theorem lift_cast_eq_projector_mul {i : ℕ} (hi : i ≤ 2 * F.radius8) (q : Fin k → ℚ[X])
    (hq : ∀ v, ∀ j < i, (q v * ((F.nodePolyExcept2 v).map (Int.castRingHom ℚ)).comp
      (Polynomial.X + Polynomial.C (F.node v : ℚ)) ^ i).coeff j = if j = 0 then 1 else 0) (e : ℕ) :
    intMatrixCast ℚ (lift F (2 * F.radius8 - i) e) = intMatrixCast ℚ F.nodeInterpolationMatrix * inverseLiftMatrix F q i e := by
  obtain ⟨a, haDef⟩ : ∃ a : Fin k → ℚ, a = fun v => (F.node v : ℚ) := ⟨_, rfl⟩
  have hav : ∀ v, (F.node v : ℚ) = a v := fun v => by rw [haDef]
  have ha : Function.Injective a := by
    intro x y h
    rw [← hav, ← hav] at h
    exact F.inj (by exact_mod_cast h)
  have hMapPolyEqProd : ∀ v, (F.nodePolyExcept2 v).map (Int.castRingHom ℚ) = ∏ w ∈ Finset.univ.erase v, (X - C (a w)) := by
    intro v
    simp only [UniformNodeData.nodePolyExcept2, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Int.coe_castRingHom, hav]
  have hPi : F.nodePoly3.map (Int.castRingHom ℚ) = ∏ w, (X - C (a w)) := by
    simp only [UniformNodeData.nodePoly3, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, Int.coe_castRingHom, hav]
  obtain ⟨s, hs⟩ : ∃ s, 2 * F.radius8 = s + i := ⟨2 * F.radius8 - i, by omega⟩
  have hsub : 2 * F.radius8 - i = s := by omega
  have hk : 0 < k := by have := F.two_le; omega
  have hsi : 0 < s + i := by have := F.one_le_radius; omega
  have hq' : ∀ v, ∀ j < i, (q v * (∏ w ∈ Finset.univ.erase v, (X - C (a w))).comp (X + C (a v)) ^ i).coeff j
      = if j = 0 then 1 else 0 := by
    intro v j hj
    rw [← hMapPolyEqProd, ← hav]
    exact hq v j hj
  have hPowMonic : (F.nodePoly3 ^ (2 * F.radius8)).Monic :=
    (monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _).pow _
  have hMatrixCastEq : ∀ (n : Fin (k * (2 * F.radius8))) (j : Fin (2 * F.radius8)) (v : Fin k), intMatrixCast ℚ F.nodeInterpolationMatrix n (j, v) =
      ((X - C (a v)) ^ (j : ℕ) * (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i)).coeff n := by
    intro n j v
    have hm : ((X - C (F.node v)) ^ (j : ℕ) * F.nodePolyExcept2 v ^ (2 * F.radius8)).map (Int.castRingHom ℚ) =
        (X - C (a v)) ^ (j : ℕ) * (∏ w ∈ Finset.univ.erase v, (X - C (a w))) ^ (s + i) := by
      rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow, hMapPolyEqProd, Polynomial.map_sub, map_X,
        map_C, ← hs, eq_intCast, hav]
    rw [← hm, coeff_map]
    rfl
  ext n c
  have hL : intMatrixCast ℚ (lift F (2 * F.radius8 - i) e) n c =
      (((∏ w, (X - C (a w))) ^ s * X ^ (c : ℕ)) %ₘ (∏ w, (X - C (a w))) ^ (s + i)).coeff n := by
    have hm : ((F.nodePoly3 ^ s * X ^ (c : ℕ)) %ₘ F.nodePoly3 ^ (2 * F.radius8)).map (Int.castRingHom ℚ) =
        ((∏ w, (X - C (a w))) ^ s * X ^ (c : ℕ)) %ₘ (∏ w, (X - C (a w))) ^ (s + i) := by
      rw [map_modByMonic _ hPowMonic, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
        Polynomial.map_pow, map_X, hPi, hs]
    rw [← hm, coeff_map, ← hsub]
    rfl
  rw [hL, ← interpolation_eq_modByMonic hk a ha hsi q hq' (c : ℕ), Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm,
    finset_sum_coeff]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hTranslateEval := degree_X_pow_mul_truncate_lt s i (q v * translateWitt i ((X + C (a v)) ^ (c : ℕ)))
  rw [← hs] at hTranslateEval
  have hc := comp_eq_sum_of_degree_lt hTranslateEval (X - C (a v))
  rw [mul_comp, X_pow_comp] at hc
  rw [hc, Finset.sum_mul, finset_sum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hMatrixCastEq, inverseLiftMatrix_apply, hav, hsub, mul_assoc, coeff_C_mul, mul_comm]

end ZetaTheory.Probabilistic.BlockChain.LiftInverse
