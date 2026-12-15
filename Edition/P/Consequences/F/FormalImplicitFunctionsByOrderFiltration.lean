/- Reading edition
Uses the order filtration and a first order polynomial expansion to prove existence and
uniqueness of formal power series solutions when the dependent Jacobian is invertible.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open MvPolynomial

private def orderIdeal (σ E : Type*) [Field E] (k : ℕ) : Ideal (MvPowerSeries σ E) where
  carrier := {f | (k : ℕ∞) ≤ f.order}
  add_mem' ha hb := (le_min ha hb).trans MvPowerSeries.min_order_le_add
  zero_mem' := by simp
  smul_mem' _ _ hf := (le_add_left hf).trans MvPowerSeries.le_order_mul

section AuxSection7

variable {σ E : Type*} [Field E]

private theorem mem_orderIdeal_iff {k : ℕ} {f : MvPowerSeries σ E} :
    f ∈ orderIdeal σ E k ↔ (k : ℕ∞) ≤ f.order :=
  Iff.rfl

private theorem mul_mem_orderIdeal_add {a b : ℕ} {f g : MvPowerSeries σ E}
    (hf : f ∈ orderIdeal σ E a) (hg : g ∈ orderIdeal σ E b) :
    f * g ∈ orderIdeal σ E (a + b) := by
  rw [mem_orderIdeal_iff, Nat.cast_add]
  exact (add_le_add hf hg).trans MvPowerSeries.le_order_mul

private theorem orderIdeal_antitone {a b : ℕ} (h : a ≤ b) : orderIdeal σ E b ≤ orderIdeal σ E a :=
  fun _ hf => mem_orderIdeal_iff.mpr ((Nat.cast_le.mpr h).trans (mem_orderIdeal_iff.mp hf))

private theorem eq_zero_of_mem_all_orderIdeals {f : MvPowerSeries σ E}
    (h : ∀ k, f ∈ orderIdeal σ E k) : f = 0 := by
  rw [← MvPowerSeries.order_eq_top_iff, ← top_le_iff, ← ENat.forall_natCast_le_iff_le]
  exact fun k _ => h k

private theorem coeff_eq_of_sub_mem_orderIdeal {k : ℕ} {f g : MvPowerSeries σ E}
    (h : f - g ∈ orderIdeal σ E k) {d : σ →₀ ℕ} (hd : d.degree < k) :
    MvPowerSeries.coeff d f = MvPowerSeries.coeff d g := by
  have := MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le (Nat.cast_lt.mpr hd) h)
  rwa [map_sub, sub_eq_zero] at this

private theorem sub_mem_orderIdeal_of_coeff_eq {k : ℕ} {f g : MvPowerSeries σ E}
    (h : ∀ d : σ →₀ ℕ, d.degree < k → MvPowerSeries.coeff d f = MvPowerSeries.coeff d g) :
    f - g ∈ orderIdeal σ E k :=
  MvPowerSeries.nat_le_order fun d hd => by rw [map_sub, h d hd, sub_self]

end AuxSection7

section Taylor

variable {E : Type*} [Field E] {ι R : Type*} [CommRing R] [Algebra E R]

private theorem aeval_sub_aeval_mem_ideal (K : Ideal R) (p : MvPolynomial ι E) {a b : ι → R}
    (h : ∀ i, a i - b i ∈ K) : aeval a p - aeval b p ∈ K := by
  have hQuotAeval : ∀ c : ι → R,
      Ideal.Quotient.mk K (aeval c p) = aeval (fun i => Ideal.Quotient.mk K (c i)) p := fun c => by
    simpa using DFunLike.congr_fun (comp_aeval (R := E) (f := c) (Ideal.Quotient.mkₐ E K)) p
  rw [← Ideal.Quotient.eq, hQuotAeval, hQuotAeval]
  exact congrArg (fun v => aeval v p) (funext fun i => Ideal.Quotient.eq.mpr (h i))

private theorem taylor_remainder_mem_ideal_sq [Fintype ι] (K : Ideal R) (a δ : ι → R)
    (hδ : ∀ i, δ i ∈ K) (p : MvPolynomial ι E) :
    aeval (a + δ) p - aeval a p - ∑ i, aeval a (pderiv i p) * δ i ∈ K ^ 2 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C e => simp
  | add p r hp hr =>
    have : aeval (a + δ) (p + r) - aeval a (p + r) - ∑ i, aeval a (pderiv i (p + r)) * δ i =
        (aeval (a + δ) p - aeval a p - ∑ i, aeval a (pderiv i p) * δ i) +
          (aeval (a + δ) r - aeval a r - ∑ i, aeval a (pderiv i r) * δ i) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]
      ring
    rw [this]
    exact add_mem hp hr
  | mul_X p k hp =>
    have hSumMem20 : ∑ i, aeval a (pderiv i p) * δ i ∈ K :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hδ i)
    have hdiff : aeval (a + δ) p - aeval a p ∈ K := by
      have := add_mem (Ideal.pow_le_self two_ne_zero hp) hSumMem20
      rwa [sub_add_cancel] at this
    have : aeval (a + δ) (p * X k) - aeval a (p * X k) -
          ∑ i, aeval a (pderiv i (p * X k)) * δ i =
        (aeval (a + δ) p - aeval a p - ∑ i, aeval a (pderiv i p) * δ i) * a k +
          (aeval (a + δ) p - aeval a p) * δ k := by
      simp only [map_mul, aeval_X, Pi.add_apply, Derivation.leibniz, pderiv_X, Pi.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, map_add, apply_ite (aeval a), map_zero, add_mul,
        ite_mul, zero_mul, mul_assoc, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      rw [← Finset.mul_sum]
      ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hp)
      (by rw [pow_two]; exact Ideal.mul_mem_mul hdiff (hδ k))

end Taylor

theorem existsUnique_formal_implicit_solution {E : Type} [Field E] {m p q : ℕ}
    (f : Fin q → MvPolynomial (Fin p ⊕ Fin q) E)
    (z : Fin p ⊕ Fin q → E) (hz : ∀ i, eval z (f i) = 0)
    (hIndexJ : (Matrix.of fun i j => eval z (pderiv (Sum.inr j) (f i))).det ≠ 0)
    (a : Fin p → MvPowerSeries (Fin m) E)
    (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = z (.inl i)) :
    ∃! y : Fin q → MvPowerSeries (Fin m) E, (∀ j, MvPowerSeries.constantCoeff (y j) = z (.inr j)) ∧
      ∀ i, aeval (Sum.elim a y) (f i) = 0 := by
  classical
  set K : ℕ → Ideal (MvPowerSeries (Fin m) E) := orderIdeal (Fin m) E with hK
  set c : Fin p ⊕ Fin q → MvPowerSeries (Fin m) E :=
    fun x => algebraMap E (MvPowerSeries (Fin m) E) (z x)
  set J : Matrix (Fin q) (Fin q) E := Matrix.of fun i j => eval z (pderiv (Sum.inr j) (f i))
  set B : Matrix (Fin q) (Fin q) (MvPowerSeries (Fin m) E) :=
    J⁻¹.map (algebraMap E (MvPowerSeries (Fin m) E)) with hB
  have hDetUnit : IsUnit J.det := isUnit_iff_ne_zero.mpr hIndexJ
  have hJB : J.map (algebraMap E (MvPowerSeries (Fin m) E)) * B = 1 := by
    rw [hB, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hDetUnit,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hBJ : B * J.map (algebraMap E (MvPowerSeries (Fin m) E)) = 1 := by
    rw [hB, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hDetUnit,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hconst : ∀ (g : MvPowerSeries (Fin m) E) (e : E), MvPowerSeries.constantCoeff g = e →
      g - algebraMap E (MvPowerSeries (Fin m) E) e ∈ K 1 := fun g e hg => by
    rw [hK, mem_orderIdeal_iff, Nat.cast_one, MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]
    simp [hg, MvPowerSeries.algebraMap_apply]
  have hcz : ∀ P, aeval c P = algebraMap E (MvPowerSeries (Fin m) E) (eval z P) := fun P => by
    simpa [c] using (DFunLike.congr_fun
      (comp_aeval (R := E) (f := z) (Algebra.ofId E (MvPowerSeries (Fin m) E))) P).symm
  have hNewtonStep : ∀ y : Fin q → MvPowerSeries (Fin m) E, (∀ j, y j - c (.inr j) ∈ K 1) →
      ∀ P, aeval (Sum.elim a y) P - algebraMap E _ (eval z P) ∈ K 1 := fun y hy P => by
    rw [← hcz]
    refine aeval_sub_aeval_mem_ideal _ _ fun x => ?_
    rcases x with s | j
    · exact hconst _ _ (ha s)
    · exact hy j
  have hSumMem20 : ∀ (n : ℕ) (y h : Fin q → MvPowerSeries (Fin m) E), (∀ j, y j - c (.inr j) ∈ K 1) →
      (∀ k, h k ∈ K (n + 1)) → ∀ i, aeval (Sum.elim a (y + h)) (f i) -
        aeval (Sum.elim a y) (f i) -
          ∑ k, algebraMap E (MvPowerSeries (Fin m) E) (J i k) * h k ∈ K (n + 2) := by
    intro n y h hy hh i
    have hsplit : Sum.elim a (y + h) =
        Sum.elim a y + Sum.elim (0 : Fin p → MvPowerSeries (Fin m) E) h := by
      funext x
      rcases x with s | j <;> simp
    have hδ : ∀ x, Sum.elim (0 : Fin p → MvPowerSeries (Fin m) E) h x ∈ K (n + 1) := by
      rintro (s | j)
      · exact zero_mem _
      · exact hh j
    have hTaylor := taylor_remainder_mem_ideal_sq (K (n + 1)) (Sum.elim a y) _ hδ (f i)
    have hsq : K (n + 1) ^ 2 ≤ K (n + 2) := by
      rw [pow_two, Ideal.mul_le]
      exact fun x hx w hw => orderIdeal_antitone (by omega) (mul_mem_orderIdeal_add hx hw)
    have hLinApprox : ∑ k, aeval (Sum.elim a y) (pderiv (Sum.inr k) (f i)) * h k -
        ∑ k, algebraMap E (MvPowerSeries (Fin m) E) (J i k) * h k ∈ K (n + 2) := by
      rw [← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun k _ => ?_
      rw [← sub_mul]
      exact orderIdeal_antitone (by omega) (mul_mem_orderIdeal_add (hNewtonStep y hy _) (hh k))
    have hsum : ∑ x, aeval (Sum.elim a y) (pderiv x (f i)) *
        Sum.elim (0 : Fin p → MvPowerSeries (Fin m) E) h x =
        ∑ k, aeval (Sum.elim a y) (pderiv (Sum.inr k) (f i)) * h k := by
      simp [Fintype.sum_sum_type]
    rw [hsplit]
    rw [hsum] at hTaylor
    have := add_mem (hsq hTaylor) hLinApprox
    rwa [sub_add_sub_cancel] at this
  set F : (Fin q → MvPowerSeries (Fin m) E) → Fin q → MvPowerSeries (Fin m) E :=
    fun y i => aeval (Sum.elim a y) (f i)
  have hNewtonIter : ∀ n (y : Fin q → MvPowerSeries (Fin m) E), (∀ j, y j - c (.inr j) ∈ K 1) →
      (∀ i, F y i ∈ K (n + 1)) →
      (∀ j, (-B.mulVec (F y)) j ∈ K (n + 1)) ∧ ∀ i, F (y + -B.mulVec (F y)) i ∈ K (n + 2) := by
    intro n y hy hyApprox
    have hCorrMem : ∀ j, (-B.mulVec (F y)) j ∈ K (n + 1) := fun j => by
      change -∑ k, B j k * F y k ∈ K (n + 1)
      exact neg_mem (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hyApprox k))
    refine ⟨hCorrMem, fun i => ?_⟩
    have hJCorr : ∑ k, algebraMap E (MvPowerSeries (Fin m) E) (J i k) * (-B.mulVec (F y)) k =
        -F y i := by
      have := congrFun
        (Matrix.mulVec_mulVec (F y) (J.map (algebraMap E (MvPowerSeries (Fin m) E))) B) i
      rw [hJB, Matrix.one_mulVec] at this
      change (J.map (algebraMap E (MvPowerSeries (Fin m) E))).mulVec (-B.mulVec (F y)) i = -F y i
      rw [Matrix.mulVec_neg, Pi.neg_apply, this]
    have := hSumMem20 n y _ hy hCorrMem i
    rwa [hJCorr, sub_neg_eq_add, sub_add_cancel] at this
  obtain ⟨y, hy0, hySpec9⟩ : ∃ y : ℕ → Fin q → MvPowerSeries (Fin m) E,
      y 0 = (fun j => c (.inr j)) ∧ ∀ n, y (n + 1) = y n + -B.mulVec (F (y n)) :=
    ⟨fun n => Nat.rec (motive := fun _ => Fin q → MvPowerSeries (Fin m) E) (fun j => c (.inr j))
      (fun _ y => y + -B.mulVec (F y)) n, rfl, fun _ => rfl⟩
  have hinv : ∀ n, (∀ j, y n j - c (.inr j) ∈ K 1) ∧ ∀ i, F (y n) i ∈ K (n + 1) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun j => by simp [hy0], fun i => ?_⟩
      have := hNewtonStep (y 0) (fun j => by simp [hy0]) (f i)
      rwa [hz, map_zero, sub_zero] at this
    | succ n ih =>
      obtain ⟨h1, h2⟩ := hNewtonIter n (y n) ih.1 ih.2
      refine ⟨fun j => ?_, fun i => ?_⟩
      · rw [hySpec9, Pi.add_apply, add_sub_right_comm]
        exact add_mem (ih.1 j) (orderIdeal_antitone (by omega) (h1 j))
      · rw [hySpec9]
        exact h2 i
  have hdiff : ∀ n j, y (n + 1) j - y n j ∈ K (n + 1) := fun n j => by
    rw [hySpec9, Pi.add_apply, add_sub_cancel_left]
    exact (hNewtonIter n (y n) (hinv n).1 (hinv n).2).1 j
  have hCoeffStable : ∀ j (d : Fin m →₀ ℕ) n, d.degree ≤ n →
      MvPowerSeries.coeff d (y n j) = MvPowerSeries.coeff d (y d.degree j) := by
    intro j d n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => rw [coeff_eq_of_sub_mem_orderIdeal (hdiff n j) (by omega), ih]
  let φ : Fin q → MvPowerSeries (Fin m) E := fun j d => MvPowerSeries.coeff d (y d.degree j)
  have hcoeff : ∀ j d, MvPowerSeries.coeff d (φ j) = MvPowerSeries.coeff d (y d.degree j) :=
    fun _ _ => rfl
  have hPhiApprox : ∀ n j, φ j - y n j ∈ K (n + 1) := fun n j =>
    sub_mem_orderIdeal_of_coeff_eq fun d hd => by rw [hcoeff, hCoeffStable j d n (by omega)]
  have hConstCoeff : ∀ j, MvPowerSeries.constantCoeff (φ j) = z (.inr j) := fun j => by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hcoeff]
    simp [hy0, c, MvPowerSeries.algebraMap_apply]
  have hFPhiZero : ∀ i, F φ i = 0 := fun i => eq_zero_of_mem_all_orderIdeals fun k => by
    refine orderIdeal_antitone (σ := Fin m) (E := E) (Nat.le_succ k) ?_
    have := aeval_sub_aeval_mem_ideal (K (k + 1)) (f i) (a := Sum.elim a φ) (b := Sum.elim a (y k)) (by
      rintro (s | j)
      · simp
      · exact hPhiApprox k j)
    have := add_mem this ((hinv k).2 i)
    rwa [sub_add_cancel] at this
  refine ⟨φ, ⟨hConstCoeff, hFPhiZero⟩, fun w ⟨hw0, hwRoot⟩ => ?_⟩
  have hwc : ∀ j, w j - c (.inr j) ∈ K 1 := fun j => hconst _ _ (hw0 j)
  have hφc : ∀ j, φ j - c (.inr j) ∈ K 1 := fun j => hconst _ _ (hConstCoeff j)
  have horder : ∀ n j, (w - φ) j ∈ K (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro j
      have := sub_mem (hwc j) (hφc j)
      rwa [sub_sub_sub_cancel_right] at this
    | succ n ih =>
      have hInduct := hSumMem20 n φ (w - φ) hφc ih
      rw [add_sub_cancel] at hInduct
      have hJDiffMem : ∀ i,
          (J.map (algebraMap E (MvPowerSeries (Fin m) E))).mulVec (w - φ) i ∈ K (n + 2) := by
        intro i
        have := hInduct i
        rw [show aeval (Sum.elim a w) (f i) = 0 from hwRoot i,
          show aeval (Sum.elim a φ) (f i) = 0 from hFPhiZero i, sub_zero, zero_sub, neg_mem_iff] at this
        exact this
      intro j
      have := congrFun
        (Matrix.mulVec_mulVec (w - φ) B (J.map (algebraMap E (MvPowerSeries (Fin m) E)))) j
      rw [hBJ, Matrix.one_mulVec] at this
      rw [← this]
      change ∑ k, B j k * _ ∈ K (n + 2)
      exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hJDiffMem k)
  funext j
  rw [← sub_eq_zero]
  exact eq_zero_of_mem_all_orderIdeals fun k =>
    orderIdeal_antitone (σ := Fin m) (E := E) (Nat.le_succ k) (horder k j)

theorem exists_formal_implicit_series {E : Type} [Field E] {m q : ℕ}
    (f : Fin q → MvPolynomial (Fin m ⊕ Fin q) E)
    (z : Fin m ⊕ Fin q → E) (hz : ∀ i, eval z (f i) = 0)
    (hIndexJ : (Matrix.of fun i j => eval z (pderiv (Sum.inr j) (f i))).det ≠ 0) :
    ∃ φ : Fin q → MvPowerSeries (Fin m) E, (∀ j, MvPowerSeries.constantCoeff (φ j) = z (.inr j)) ∧
      ∀ i, aeval (Sum.elim
        (fun s => algebraMap E (MvPowerSeries (Fin m) E) (z (.inl s)) + MvPowerSeries.X s) φ)
        (f i) = 0 :=
  (existsUnique_formal_implicit_solution f z hz hIndexJ _ fun s => by
    simp [MvPowerSeries.algebraMap_apply]).exists

end ArithmeticResults.GeneratedCotangent2
