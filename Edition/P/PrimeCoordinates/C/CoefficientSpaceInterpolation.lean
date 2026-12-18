/- Reading edition
Studies polynomial pairs whose target combinations vanish to prescribed orders at given
points, bounding total order by degree and constructing a pair whose cross determinant
equals the vanishing product.
-/

module
public import P.PrimeCoordinates.L.LocalVanishingOrderPolynomials

@[expose] public section

open Polynomial
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedSupport

variable {k : Type} [Field k] {ι : Type}

structure coefficientSpace (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop where
  hxBound3 : x.natDegree ≤ D
  hDegY4 : y.natDegree ≤ D
  hVanishesToOrder : ∀ v ∈ N, VanishesToOrder (b v) D (m v) (targetPolynomial (l v) x y)

def complementPolynomial (l : OnePoint k) (x y : k[X]) : k[X] := l.elim (-y) fun _ => x

private theorem targetPolynomial_infty_eq (f g : k[X]) : targetPolynomial OnePoint.infty f g = f := rfl
private theorem targetPolynomial_coe_eq (c : k) (f g : k[X]) : targetPolynomial (c : OnePoint k) f g = g - C c * f := rfl

theorem targetPolynomial_mul (l : OnePoint k) (c x y : k[X]) : targetPolynomial l (c * x) (c * y) = c * targetPolynomial l x y := by
  induction l using OnePoint.rec <;> simp [targetPolynomial_infty_eq, targetPolynomial_coe_eq]
  ring

theorem target_polynomial_sub (l : OnePoint k) (x y x' y' : k[X]) :
    targetPolynomial l (x - x') (y - y') = targetPolynomial l x y - targetPolynomial l x' y' := by
  induction l using OnePoint.rec <;> simp [targetPolynomial_infty_eq, targetPolynomial_coe_eq]
  ring

theorem natDegree_targetPolynomial_le2 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (targetPolynomial l x y).natDegree ≤ D := by
  induction l using OnePoint.rec
  · simpa [targetPolynomial_infty_eq] using hx
  · exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem natDegree_complementPolynomial_le (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (complementPolynomial l x y).natDegree ≤ D := by
  induction l using OnePoint.rec <;> simpa [complementPolynomial]

theorem det_eq_complement_target (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = complementPolynomial l x y * targetPolynomial l x' y' - targetPolynomial l x y * complementPolynomial l x' y' := by
  induction l using OnePoint.rec <;> simp [targetPolynomial_infty_eq, targetPolynomial_coe_eq, complementPolynomial] <;> ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem iff_coefficientSpace_double {n : ι → ℕ} : SatisfiesJetConstraints n N b l D x y ↔ coefficientSpace (fun v => 2 * n v) N b l D x y :=
  ⟨fun ⟨hx, hy, h⟩ => ⟨hx, hy, fun v hWitness => (vanishes_iff_zero_or_le_order (natDegree_targetPolynomial_le2 _ hx hy)).2 (h v hWitness)⟩,
    fun h => ⟨h.hxBound3, h.hDegY4, fun v hWitness => (vanishes_iff_zero_or_le_order (natDegree_targetPolynomial_le2 _ h.hxBound3 h.hDegY4)).1 (h.hVanishesToOrder v hWitness)⟩⟩

theorem coefficientSpace.natDegree_targetPolynomial_le (h : coefficientSpace m N b l D x y) (v : ι) : (targetPolynomial (l v) x y).natDegree ≤ D :=
  natDegree_targetPolynomial_le2 _ h.hxBound3 h.hDegY4

theorem coefficientSpace.mul {m' : ι → ℕ} (h : coefficientSpace m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, VanishesToOrder (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    coefficientSpace m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le_of_le hc h.hxBound3, natDegree_mul_le_of_le hc h.hDegY4, fun v hWitness => by
    rw [targetPolynomial_mul]
    exact (VanishesToOrder.mul hc (h.natDegree_targetPolynomial_le v) (he v hWitness) (h.hVanishesToOrder v hWitness)).mono (hm v hWitness)⟩

theorem coefficientSpace.const_mul3 (h : coefficientSpace m N b l D x y) (a : k) : coefficientSpace m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.hxBound3, (natDegree_C_mul_le _ _).trans h.hDegY4, fun v hWitness => by
    rw [targetPolynomial_mul]
    exact VanishesToOrder.const_mul3 a (h.hVanishesToOrder v hWitness)⟩

theorem coefficientSpace.sub2 (h : coefficientSpace m N b l D x y) (h' : coefficientSpace m N b l D x' y') : coefficientSpace m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.hxBound3 h'.hxBound3), (natDegree_sub_le _ _).trans (max_le h.hDegY4 h'.hDegY4),
    fun v hWitness => by rw [target_polynomial_sub]; exact VanishesToOrder.sub2 (h.hVanishesToOrder v hWitness) (h'.hVanishesToOrder v hWitness)⟩

theorem coefficientSpace.exists_det_vanishingProduct_quotient (hb : Set.InjOn b N) (h : coefficientSpace m N b l D x y) (h' : coefficientSpace m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = vanishingProduct m N b * r := by
  refine exists_vanishingProduct_quotient m b N hb hd ((natDegree_sub_le _ _).trans
    (max_le (natDegree_mul_le_of_le h.hxBound3 h'.hDegY4) (natDegree_mul_le_of_le h.hDegY4 h'.hxBound3))) fun v hWitness => ?_
  rw [det_eq_complement_target (l v) x y x' y']
  exact VanishesToOrder.sub2 ((VanishesToOrder.mul (natDegree_complementPolynomial_le _ h.hxBound3 h.hDegY4) (h'.natDegree_targetPolynomial_le v) (vanishesToOrder_zero_order _ _ _) (h'.hVanishesToOrder v hWitness)).mono (by omega))
    ((VanishesToOrder.mul (h.natDegree_targetPolynomial_le v) (natDegree_complementPolynomial_le _ h'.hxBound3 h'.hDegY4) (h.hVanishesToOrder v hWitness) (vanishesToOrder_zero_order _ _ _)).mono (by omega))

theorem coefficientSpace.val_sum_le_log_card (hb : Set.InjOn b N) (h : coefficientSpace m N b l D x y) (h' : coefficientSpace m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, _, he, -⟩ := h.exists_det_vanishingProduct_quotient hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem coefficientSpace.raise_order_of_vanishing (h : coefficientSpace m N b l D x y) (hWitness : VanishesToOrder (b v) D (m v + 1) (targetPolynomial (l v) x y)) :
    coefficientSpace (m + Pi.single v 1) N b l D x y :=
  ⟨h.hxBound3, h.hDegY4, fun w hw => by
    rcases eq_or_ne w v with rfl | hNonzero
    · simpa using hWitness
    · simpa [hNonzero] using h.hVanishesToOrder w hw⟩

theorem coefficientSpace.mul_pointFactor_raise_order (h : coefficientSpace m N b l D x y) (v : ι) :
    coefficientSpace (m + Pi.single v 1) N b l (1 + D) (ratio_scalar_descends (b v) * x) (ratio_scalar_descends (b v) * y) :=
  h.mul (natDegree_pointFactor_le _) (e := Pi.single v 1) (fun w _ => by
    rcases eq_or_ne w v with rfl | hNonzero
    · simpa using vanishesToOrder_pointFactor_pow (b w) 1
    · simpa [hNonzero] using vanishesToOrder_zero_order (b w) 1 (ratio_scalar_descends (b v))) fun w _ => (add_comm (m w) _).le

theorem coefficientSpace.exists_raise_order_pair (h : coefficientSpace m N b l D x y) (h' : coefficientSpace m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (hWitness : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ coefficientSpace (m + Pi.single v 1) N b l E z w ∧
      coefficientSpace (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hD
  have hl : ratio_scalar_descends (b v) ≠ 0 := (pointFactor_monic _).ne_zero
  by_cases hp : VanishesToOrder (b v) D (m v + 1) (targetPolynomial (l v) x y)
  · exact ⟨D, 1 + (e + D), x, y, _, _, by omega, h.raise_order_of_vanishing hp, h'.mul_pointFactor_raise_order v,
      fun h0 => mul_ne_zero hl hd (by linear_combination h0)⟩
  have hu := h.mul (natDegree_localUnitPolynomial_le (b v) e) (fun _ _ => vanishesToOrder_zero_order _ _ _) fun _ _ => (zero_add _).ge
  have hn : ¬ VanishesToOrder (b v) (e + D) (m v + 1) (targetPolynomial (l v) (localUnitPolynomial (b v) e * x) (localUnitPolynomial (b v) e * y)) := by
    rwa [VanishesToOrder, targetPolynomial_mul, localPolynomial_mul _ (natDegree_localUnitPolynomial_le _ _) (h.natDegree_targetPolynomial_le v), localPolynomial_localUnit_eq_one, one_mul]
  obtain ⟨a, ha⟩ := VanishesToOrder.exists_const_sub_raise_order (hu.hVanishesToOrder v hWitness) (h'.hVanishesToOrder v hWitness) hn
  refine ⟨1 + D, e + D, _, _, _, _, by omega, h.mul_pointFactor_raise_order v, (h'.sub2 (hu.const_mul3 a)).raise_order_of_vanishing ?_,
    fun h0 => mul_ne_zero hl hd (by linear_combination h0)⟩
  rwa [target_polynomial_sub, targetPolynomial_mul]

end Step

theorem coefficientSpace.order (h : coefficientSpace m N b l D x y) (h' : coefficientSpace m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ coefficientSpace m N b l E z w ∧ coefficientSpace m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · exact ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun h0 => hd (by linear_combination -h0)⟩

theorem exists_jointly_surjective_system (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ coefficientSpace m N b l D x y ∧ coefficientSpace m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, ∑ v ∈ N, m v = s := ⟨_, rfl⟩
  induction s generalizing m with
  | zero =>
    have h0 (x y : k[X]) (hx : x.natDegree ≤ 0) (hy : y.natDegree ≤ 0) : coefficientSpace m N b l 0 x y :=
      ⟨hx, hy, fun v hWitness => by rw [Finset.sum_eq_zero_iff.1 hs v hWitness]; exact vanishesToOrder_zero_order _ _ _⟩
    exact ⟨0, 0, 1, 0, 0, 1, le_rfl, hs.symm, h0 _ _ (by simp) (by simp), h0 _ _ (by simp) (by simp), by simp⟩
  | succ s ih =>
    obtain ⟨v, hWitness, hm⟩ : ∃ v ∈ N, m v ≠ 0 := by
      by_contra! H
      rw [Finset.sum_eq_zero H] at hs
      omega
    obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + Pi.single v 1 := ⟨Function.update m v (m v - 1), funext fun w => by
      rcases eq_or_ne w v with rfl | hw
      · simp
        omega
      · simp [hw]⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', hWitness, ite_true] at hs ⊢
    obtain ⟨D, D', x, y, x', y', hD, hDs, h, h', hd⟩ := ih m (by omega)
    obtain ⟨E, E', z, w, z', w', hE, hz, hz', hLast⟩ := h.exists_raise_order_pair h' hD hd hWitness
    obtain ⟨F, F', p, q, p', q', hF, hFE, hp, hp', hpd⟩ := hz.order hz' hLast
    exact ⟨F, F', p, q, p', q', hF, by omega, hp, hp', hpd⟩

theorem exists_pair_det_eq_vanishingProduct (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ coefficientSpace m N b l D x y ∧ coefficientSpace m N b l D' x' y' ∧
      x * y' - y * x' = vanishingProduct m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hs, h, h', hd⟩ := exists_jointly_surjective_system m N b l
  obtain ⟨e, r, he, hr, hw⟩ := h.exists_det_vanishingProduct_quotient hb h' hd
  obtain rfl : e = 0 := by omega
  rw [eq_C_of_natDegree_le_zero hr] at hw
  have hc : r.coeff 0 ≠ 0 := fun h0 => hd (by rw [hw, h0, C_0, mul_zero])
  have hC : C (r.coeff 0)⁻¹ * C (r.coeff 0) = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
  exact ⟨D, D', _, _, x', y', hD, hs, h.const_mul3 (r.coeff 0)⁻¹, h',
    by linear_combination C (r.coeff 0)⁻¹ * hw + vanishingProduct m N b * hC⟩

end AuxiliaryTheory.PrimeCoordinates.WeightedSupport
