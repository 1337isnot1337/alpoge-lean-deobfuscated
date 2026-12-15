/- Reading edition
Proves monicity and coefficient degree bounds for the shifted polynomial and computes its
evaluation after a reciprocal coordinate change and rescaling.
-/

import P.Arithmetic.S.ShiftedReciprocalMonicModel

noncomputable section
namespace ArithmeticCore.PlaneModel2
open NumberField Polynomial IntermediateField Module D

section Ring
variable {R : Type*} [CommRing R]

private theorem asPolynomialInY_eq_sum2 (G : MvPolynomial (Fin 2) R) :
    toBivariate4 G = ∑ d ∈ G.support, C (C (G.coeff d) * X ^ d 0) * X ^ d 1 := by
  rw [toBivariate4, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_two, mul_assoc]

private theorem coeff_asPolynomialInY2 (G : MvPolynomial (Fin 2) R) (j : ℕ) :
    (toBivariate4 G).coeff j = ∑ d ∈ G.support, if j = d 1 then C (G.coeff d) * X ^ d 0 else 0 := by
  rw [asPolynomialInY_eq_sum2, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]

private theorem add_le_totalDegree_of_mem_support {G : MvPolynomial (Fin 2) R} {d : Fin 2 →₀ ℕ} (hd : d ∈ G.support) :
    d 0 + d 1 ≤ G.totalDegree := by
  have h := MvPolynomial.le_totalDegree hd
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at h

theorem asPolynomialInY_map {S : Type*} [CommRing S] (f : R →+* S) (G : MvPolynomial (Fin 2) R) :
    toBivariate4 (G.map f) = (toBivariate4 G).map (mapRingHom f) := by
  simp only [toBivariate4]
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp]

theorem natDegree_asPolynomialInY_le_totalDegree (G : MvPolynomial (Fin 2) R) : (toBivariate4 G).natDegree ≤ G.totalDegree := by
  rw [asPolynomialInY_eq_sum2]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := add_le_totalDegree_of_mem_support hd; omega)

theorem natDegree_coeff_asPolynomialInY_le {G : MvPolynomial (Fin 2) R} {δ : ℕ} (hδ : G.totalDegree ≤ δ) (j : ℕ) :
    ((toBivariate4 G).coeff j).natDegree ≤ δ - j := by
  rw [coeff_asPolynomialInY2]
  refine natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  split_ifs with h
  · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := add_le_totalDegree_of_mem_support hd; omega)
  · simp

private theorem natDegree_shiftedReciprocal_le (δ : ℕ) (e : R) (p : R[X]) : (shiftedReciprocal δ e p).natDegree ≤ δ := by
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hDegLinear : (C e * X + 1 : R[X]).natDegree ≤ 1 := by compute_degree
  have hDegPow : ((C e * X + 1 : R[X]) ^ k).natDegree ≤ k :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left k hDegLinear)
  calc (C (p.coeff k) * (C e * X + 1) ^ k * X ^ (δ - k)).natDegree
      ≤ (C (p.coeff k) * (C e * X + 1) ^ k).natDegree + (X ^ (δ - k) : R[X]).natDegree := natDegree_mul_le
    _ ≤ (0 + k) + (δ - k) :=
        add_le_add (natDegree_mul_le.trans (add_le_add (natDegree_C _).le hDegPow)) (natDegree_X_pow_le _)
    _ ≤ δ := by omega

private theorem coeff_sum_C_mul_X_pow_range (N : ℕ) (a : ℕ → R[X]) (i : ℕ) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).coeff i = if i < N then a i else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

private theorem degree_sum_C_mul_X_pow_range_lt (N : ℕ) (a : ℕ → R[X]) :
    (∑ j ∈ Finset.range N, C (a j) * X ^ j : R[X][X]).degree < N := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [coeff_sum_C_mul_X_pow_range, ite_eq_right_iff]
  intro h
  omega

variable [Nontrivial R]

omit [Nontrivial R] in
theorem scaledMonicPolynomial_monic (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) : (scaledMonicPolynomial δ e G).Monic :=
  monic_X_pow_add (degree_sum_C_mul_X_pow_range_lt _ _)

theorem natDegree_scaledMonicPolynomial (δ : ℕ) (e : R) (G : MvPolynomial (Fin 2) R) :
    (scaledMonicPolynomial δ e G).natDegree = (toBivariate4 G).natDegree := by
  rw [scaledMonicPolynomial, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_C_mul_X_pow_range_lt _ _

theorem natDegree_coeff_scaledMonicPolynomial_le {G : MvPolynomial (Fin 2) R} {δ : ℕ} (e : R) (hδ : G.totalDegree ≤ δ)
    (i : ℕ) : ((scaledMonicPolynomial δ e G).coeff i).natDegree ≤ δ * ((scaledMonicPolynomial δ e G).natDegree - i) := by
  rw [natDegree_scaledMonicPolynomial, scaledMonicPolynomial, coeff_add, coeff_X_pow, coeff_sum_C_mul_X_pow_range]
  split_ifs with h₁ h₂ h₂
  · omega
  · simp
  · rw [zero_add]
    refine natDegree_mul_le.trans ?_
    refine (add_le_add (natDegree_shiftedReciprocal_le _ _ _)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (natDegree_shiftedReciprocal_le _ _ _)))).trans ?_
    have : (toBivariate4 G).natDegree - i = ((toBivariate4 G).natDegree - 1 - i) + 1 := by omega
    rw [this]
    nlinarith
  · simp
end Ring

private theorem eval_shiftedReciprocal {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) {δ : ℕ} (e : R)
    {p : R[X]} (hp : p.natDegree ≤ δ) {x t : S} (ht : (x - g e) * t = 1) :
    (shiftedReciprocal δ e p).eval₂ g t = t ^ δ * p.eval₂ g x := by
  have hx : g e * t + 1 = x * t := by linear_combination (-1 : S) * ht
  rw [shiftedReciprocal, eval₂_finsetSum, eval₂_eq_sum_range' g (n := δ + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_add, eval₂_X, eval₂_one, hx]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk'
  rw [Nat.add_sub_cancel_left]
  ring

private theorem eval_asPolynomialInY {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (x y : S)
    (G : MvPolynomial (Fin 2) R) : (toBivariate4 G).eval₂ (eval₂RingHom g x) y = MvPolynomial.eval₂ g ![x, y] G := by
  change eval₂RingHom (eval₂RingHom g x) y (toBivariate4 G) = _
  rw [toBivariate4, MvPolynomial.eval₂_comp_left]
  congr 1
  · ext a
    simp
  · funext i
    fin_cases i <;> simp

private theorem pow_add_sum_scaled_eq_mul_sum {S : Type*} [CommRing S] {N : ℕ} (hN : 0 < N) (T A y : S) (b : ℕ → S) :
    (A * T * y) ^ N + ∑ j ∈ Finset.range N, T * b j * (T * A) ^ (N - 1 - j) * (A * T * y) ^ j =
      T ^ N * A ^ (N - 1) * (∑ j ∈ Finset.range N, b j * y ^ j + A * y ^ N) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [mul_add, Finset.mul_sum, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨k, rfl⟩ : ∃ k, M = j + k := ⟨M - j, by have := Finset.mem_range.mp hj; omega⟩
    rw [show j + k + 1 - 1 - j = k by omega, show j + k + 1 - 1 = j + k by omega]
    ring
  · rw [Nat.add_sub_cancel]
    ring

private theorem eval_scaledMonicPolynomial_scaled {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (G : MvPolynomial (Fin 2) R) {δ : ℕ} (hδ : G.totalDegree ≤ δ) (hN : 0 < (toBivariate4 G).natDegree) (e : R)
    (x y t : S) (ht : (x - g e) * t = 1) :
    (scaledMonicPolynomial δ e G).eval₂ (eval₂RingHom g t) ((toBivariate4 G).leadingCoeff.eval₂ g x * t ^ δ * y) =
      t ^ (δ * (toBivariate4 G).natDegree) * (toBivariate4 G).leadingCoeff.eval₂ g x ^ ((toBivariate4 G).natDegree - 1) *
        MvPolynomial.eval₂ g ![x, y] G := by
  have hCoeffDeg : ∀ j, ((toBivariate4 G).coeff j).natDegree ≤ δ :=
    fun j => (natDegree_coeff_asPolynomialInY_le hδ j).trans (Nat.sub_le _ _)
  have hs : ∀ j, (shiftedReciprocal δ e ((toBivariate4 G).coeff j)).eval₂ g t = t ^ δ * ((toBivariate4 G).coeff j).eval₂ g x :=
    fun j => eval_shiftedReciprocal g e (hCoeffDeg j) ht
  have hsN : (shiftedReciprocal δ e (toBivariate4 G).leadingCoeff).eval₂ g t = t ^ δ * (toBivariate4 G).leadingCoeff.eval₂ g x :=
    eval_shiftedReciprocal g e (hCoeffDeg _) ht
  rw [← eval_asPolynomialInY, eval₂_eq_sum_range (p := toBivariate4 G), Finset.sum_range_succ, scaledMonicPolynomial]
  simp only [eval₂_add, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C, coe_eval₂RingHom, eval₂_pow,
    hs, hsN, coeff_natDegree]
  rw [pow_mul]
  exact pow_add_sum_scaled_eq_mul_sum hN (t ^ δ) _ y (fun j => ((toBivariate4 G).coeff j).eval₂ g x)

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem eval_scaledMonicPolynomial_ringOfIntegers {L : Type} [Field L] (φ : K →+* L) (G₀ : MvPolynomial (Fin 2) (𝓞 K)) {δ : ℕ}
    (hδ : G₀.totalDegree ≤ δ) (hN : 0 < (toBivariate4 G₀).natDegree) (e : ℕ) (x y t : L) (ht : (x - e) * t = 1) :
    value2 φ t ((toBivariate4 G₀).leadingCoeff.eval₂ (φ.comp (algebraMap (𝓞 K) K)) x * t ^ δ * y)
        (scaledMonicPolynomial δ (e : 𝓞 K) G₀) =
      t ^ (δ * (toBivariate4 G₀).natDegree) * (toBivariate4 G₀).leadingCoeff.eval₂ (φ.comp (algebraMap (𝓞 K) K)) x ^
        ((toBivariate4 G₀).natDegree - 1) * MvPolynomial.eval₂ (φ.comp (algebraMap (𝓞 K) K)) ![x, y] G₀ := by
  have hte : (x - (φ.comp (algebraMap (𝓞 K) K)) (e : 𝓞 K)) * t = 1 := by rw [map_natCast]; exact ht
  exact eval_scaledMonicPolynomial_scaled _ G₀ hδ hN _ x y t hte

end ArithmeticCore.PlaneModel2
