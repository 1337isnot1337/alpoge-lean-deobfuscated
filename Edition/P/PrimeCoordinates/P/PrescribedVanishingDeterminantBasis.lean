/- Reading edition
Defines the vanishing-degree predicate SatisfiesVanishing, proves x * y' - y * x' is
divisible by vanishingProduct when b is injective on N, and constructs by induction
on ∑ m two pairs with D ≤ D', D + D' = ∑ m, and determinant vanishingProduct m N b.
-/

module

public import P.PrimeCoordinates.P.ProjectivePolynomialVanishingFactors

@[expose] public section

open Polynomial
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveInterpolation

variable {k : Type} [Field k] {ι : Type}

structure SatisfiesVanishing (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop where
  hDegX3 : x.natDegree ≤ D
  hDegY4 : y.natDegree ≤ D
  vanishes : ∀ v ∈ N, VanishesToOrder (b v) D (m v) (targetPolynomial (l v) x y)

def complementPolynomial (l : OnePoint k) (x y : k[X]) : k[X] := l.elim (-y) fun _ => x

theorem targetPolynomial_mul (l : OnePoint k) (c x y : k[X]) : targetPolynomial l (c * x) (c * y) = c * targetPolynomial l x y := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change c * y - C v * (c * x) = c * (y - C v * x)
    ring

theorem target_polynomial_sub (l : OnePoint k) (x y x' y' : k[X]) :
    targetPolynomial l (x - x') (y - y') = targetPolynomial l x y - targetPolynomial l x' y' := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v =>
    change y - y' - C v * (x - x') = y - C v * x - (y' - C v * x')
    ring

theorem natDegree_targetPolynomial_le2 (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (targetPolynomial l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact hx
  | coe v => exact (natDegree_sub_le _ _).trans (max_le hy ((natDegree_C_mul_le _ _).trans hx))

theorem natDegree_complementPolynomial_le (l : OnePoint k) {D : ℕ} {x y : k[X]} (hx : x.natDegree ≤ D) (hy : y.natDegree ≤ D) :
    (complementPolynomial l x y).natDegree ≤ D := by
  induction l using OnePoint.rec with
  | infty => exact (natDegree_neg y).trans_le hy
  | coe v => exact hx

theorem det_eq_complement_target (l : OnePoint k) (x y x' y' : k[X]) :
    x * y' - y * x' = complementPolynomial l x y * targetPolynomial l x' y' - targetPolynomial l x y * complementPolynomial l x' y' := by
  induction l using OnePoint.rec with
  | infty =>
    change _ = -y * x' - x * -y'
    ring
  | coe v =>
    change _ = x * (y' - C v * x') - (y - C v * x) * x'
    ring

variable {m : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' : k[X]}

theorem iff_satisfiesVanishing_double {n : ι → ℕ} : SatisfiesJetConstraints n N b l D x y ↔ SatisfiesVanishing (fun v =>
    2 * n v) N b l D x y :=
  ⟨fun h => ⟨h.1, h.2.1, fun v hWitness => (vanishes_iff_zero_or_le_order (natDegree_targetPolynomial_le2 _ h.1 h.2.1)).2
      (h.2.2 v hWitness)⟩,
    fun h => ⟨h.hDegX3, h.hDegY4, fun v hWitness => (vanishes_iff_zero_or_le_order
        (natDegree_targetPolynomial_le2 _ h.hDegX3 h.hDegY4)).1 (h.vanishes v hWitness)⟩⟩

theorem SatisfiesVanishing.natDegree_target_le (h : SatisfiesVanishing m N b l D x y) (v : ι) : (targetPolynomial
    (l v) x y).natDegree ≤ D := natDegree_targetPolynomial_le2 _ h.hDegX3 h.hDegY4

theorem SatisfiesVanishing.mul {m' : ι → ℕ} (h : SatisfiesVanishing m N b l D x y) {E : ℕ} {c : k[X]} (hc : c.natDegree ≤ E) {e : ι → ℕ}
    (he : ∀ v ∈ N, VanishesToOrder (b v) E (e v) c) (hm : ∀ v ∈ N, m' v ≤ e v + m v) :
    SatisfiesVanishing m' N b l (E + D) (c * x) (c * y) :=
  ⟨natDegree_mul_le.trans (add_le_add hc h.hDegX3), natDegree_mul_le.trans (add_le_add hc h.hDegY4), fun v hWitness => by
    rw [targetPolynomial_mul]
    exact (VanishesToOrder.mul hc (h.natDegree_target_le v) (he v hWitness) (h.vanishes
        v hWitness)).mono (hm v hWitness)⟩

theorem SatisfiesVanishing.const_mul3 (h : SatisfiesVanishing m N b l D x y) (a : k) : SatisfiesVanishing m N b l D (C a * x) (C a * y) :=
  ⟨(natDegree_C_mul_le _ _).trans h.hDegX3, (natDegree_C_mul_le _ _).trans h.hDegY4, fun v hWitness => by
    rw [targetPolynomial_mul]
    exact (h.vanishes v hWitness).const_mul3 a⟩

theorem SatisfiesVanishing.sub2 (h : SatisfiesVanishing m N b l D x y) (h' : SatisfiesVanishing m N b l D x' y') :
    SatisfiesVanishing m N b l D (x - x') (y - y') :=
  ⟨(natDegree_sub_le _ _).trans (max_le h.hDegX3 h'.hDegX3), (natDegree_sub_le _ _).trans (max_le h.hDegY4 h'.hDegY4),
    fun v hWitness => by
      rw [target_polynomial_sub]
      exact (h.vanishes v hWitness).sub2 (h'.vanishes v hWitness)⟩

theorem SatisfiesVanishing.exists_det_vanishingProduct_quotient (hb : Set.InjOn b N) (h : SatisfiesVanishing m N b l D x y)
    (h' : SatisfiesVanishing m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∃ (e : ℕ) (r : k[X]), D + D' = ∑ v ∈ N, m v + e ∧ r.natDegree ≤ e ∧
      x * y' - y * x' = vanishingProduct m N b * r := by
  refine exists_vanishingProduct_quotient m b N hb hd ((natDegree_sub_le _ _).trans (max_le
    (natDegree_mul_le.trans (add_le_add h.hDegX3 h'.hDegY4)) (natDegree_mul_le.trans (add_le_add h.hDegY4 h'.hDegX3))))
    fun v hWitness => ?_
  rw [det_eq_complement_target (l v)]
  refine VanishesToOrder.sub2 ?_ ?_
  · simpa using VanishesToOrder.mul (natDegree_complementPolynomial_le (l v) h.hDegX3 h.hDegY4) (h'.natDegree_target_le v)
      (vanishesToOrder_zero_order _ _ _) (h'.vanishes v hWitness)
  · exact VanishesToOrder.mul (m' := 0) (h.natDegree_target_le v) (natDegree_complementPolynomial_le
      (l v) h'.hDegX3 h'.hDegY4) (h.vanishes v hWitness) (vanishesToOrder_zero_order _ _ _)

theorem SatisfiesVanishing.sum_order_le_add_deg_of_det_ne (hb : Set.InjOn b N) (h : SatisfiesVanishing m N b l D x y) (h' :
    SatisfiesVanishing m N b l D' x' y')
    (hd : x * y' - y * x' ≠ 0) : ∑ v ∈ N, m v ≤ D + D' := by
  obtain ⟨e, -, he, -⟩ := h.exists_det_vanishingProduct_quotient hb h' hd
  omega

section Step
variable [DecidableEq ι] {v : ι}

theorem SatisfiesVanishing.raise_order_of_vanishing (h : SatisfiesVanishing m N b l D x y) (hWitness :
    VanishesToOrder (b v) D (m v + 1) (targetPolynomial (l v) x y)) :
    SatisfiesVanishing (m + Pi.single v 1) N b l D x y :=
  ⟨h.hDegX3, h.hDegY4, fun w hw => by
    by_cases e : w = v
    · subst e
      simpa using hWitness
    · simpa [e] using h.vanishes w hw⟩

theorem SatisfiesVanishing.mul_pointFactor_raise_order (h : SatisfiesVanishing m N b l D x y) (v : ι) :
    SatisfiesVanishing (m + Pi.single v 1) N b l (1 + D) (pointFactor (b v) * x) (pointFactor (b v) * y) := by
  refine h.mul (natDegree_pointFactor_le (b v)) (e := Pi.single v 1) (fun w _ => ?_) fun w _ => by simp [add_comm]
  by_cases e : w = v
  · subst e
    simpa using vanishesToOrder_pointFactor_pow (b w) 1
  · simpa [e] using vanishesToOrder_zero_order _ _ _

theorem SatisfiesVanishing.exists_raise_order_pair (h : SatisfiesVanishing m N b l D x y) (h' :
    SatisfiesVanishing m N b l D' x' y') (hD : D ≤ D') (hd : x * y' - y * x' ≠ 0)
    (hWitness : v ∈ N) : ∃ (E E' : ℕ) (z w z' w' : k[X]), E + E' = D + D' + 1 ∧ SatisfiesVanishing (m + Pi.single v 1) N b l E z w ∧
      SatisfiesVanishing (m + Pi.single v 1) N b l E' z' w' ∧ z * w' - w * z' ≠ 0 := by
  have hl : pointFactor (b v) * (x * y' - y * x') ≠ 0 := mul_ne_zero (pointFactor_monic _).ne_zero hd
  by_cases hx : VanishesToOrder (b v) D (m v + 1) (targetPolynomial (l v) x y)
  · refine ⟨D, 1 + D', _, _, _, _, by omega, h.raise_order_of_vanishing hx, h'.mul_pointFactor_raise_order v, fun e => hl ?_⟩
    rw [← e]
    ring
  · obtain ⟨e, rfl⟩ : ∃ e, D' = e + D := ⟨D' - D, by omega⟩
    have hu : SatisfiesVanishing m N b l (e + D) (localUnitPolynomial (b v) e * x) (localUnitPolynomial (b v) e * y) :=
      h.mul (natDegree_localUnitPolynomial_le _ _) (e := 0) (fun w _ => vanishesToOrder_zero_order _ _ _) fun w _ => by simp
    have hu' : ¬ VanishesToOrder (b v) (e + D) (m v + 1) (targetPolynomial (l v) (localUnitPolynomial (b v) e *
        x) (localUnitPolynomial (b v) e * y)) := by
      rwa [targetPolynomial_mul, VanishesToOrder, localPolynomial_mul _ (natDegree_localUnitPolynomial_le _ _)
          (h.natDegree_target_le v), localPolynomial_localUnit_eq_one, one_mul]
    obtain ⟨a, ha⟩ := (hu.vanishes v hWitness).exists_const_sub_raise_order
        (h'.vanishes v hWitness) hu'
    rw [← targetPolynomial_mul, ← target_polynomial_sub] at ha
    refine ⟨1 + D, e + D, _, _, _, _, by omega, h.mul_pointFactor_raise_order v,
        (h'.sub2 (hu.const_mul3 a)).raise_order_of_vanishing ha, fun e => hl ?_⟩
    rw [← e]
    ring

end Step

theorem SatisfiesVanishing.order (h : SatisfiesVanishing m N b l D x y) (h' : SatisfiesVanishing m N b l D' x' y') (hd : x * y' - y * x' ≠ 0) :
    ∃ (E E' : ℕ) (z w z' w' : k[X]), E ≤ E' ∧ E + E' = D + D' ∧ SatisfiesVanishing m N b l E z w ∧ SatisfiesVanishing m N b l E' z' w' ∧
      z * w' - w * z' ≠ 0 := by
  rcases le_total D D' with hD | hD
  · exact ⟨D, D', x, y, x', y', hD, rfl, h, h', hd⟩
  · refine ⟨D', D, x', y', x, y, hD, add_comm _ _, h', h, fun e => hd ?_⟩
    rw [← neg_eq_zero, ← e]
    ring

theorem exists_pair_det_ne_zero (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ SatisfiesVanishing m N b l D x y ∧ SatisfiesVanishing m N b l D' x' y' ∧
      x * y' - y * x' ≠ 0 := by
  classical
  induction hs : ∑ v ∈ N, m v generalizing m with
  | zero =>
    have hm : ∀ v ∈ N, m v = 0 := Finset.sum_eq_zero_iff.1 hs
    refine ⟨0, 0, 1, 0, 0, 1, le_rfl, rfl, ⟨by simp, by simp, fun v hWitness => ?_⟩, ⟨by simp, by simp, fun v hWitness => ?_⟩,
      by simp⟩
    all_goals
      rw [hm v hWitness]
      exact vanishesToOrder_zero_order _ _ _
  | succ s ih =>
    obtain ⟨v, hWitness, hm⟩ : ∃ v ∈ N, m v ≠ 0 := Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    obtain ⟨m', rfl⟩ : ∃ m' : ι → ℕ, m = m' + Pi.single v 1 := by
      refine ⟨m - Pi.single v 1, funext fun w => ?_⟩
      by_cases e : w = v
      · subst e
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [e]
    have hs' : ∑ w ∈ N, m' w = s := by
      simpa [Finset.sum_add_distrib, Finset.sum_pi_single', hWitness] using hs
    obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := ih m' hs'
    obtain ⟨E, E', z, w, z', w', hE, g, g', hWitnessRelation⟩ := h.exists_raise_order_pair h' hD hd hWitness
    obtain ⟨F, F', p, q, p', q', hF, hF', f, f', fd⟩ := g.order g' hWitnessRelation
    exact ⟨F, F', p, q, p', q', hF, by omega, f, f', fd⟩

theorem exists_pair_det_eq_vanishingProduct (m : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (hb : Set.InjOn b N) :
    ∃ (D D' : ℕ) (x y x' y' : k[X]), D ≤ D' ∧ D + D' = ∑ v ∈ N, m v ∧ SatisfiesVanishing m N b l D x y ∧ SatisfiesVanishing m N b l D' x' y' ∧
      x * y' - y * x' = vanishingProduct m N b := by
  obtain ⟨D, D', x, y, x', y', hD, hsum, h, h', hd⟩ := exists_pair_det_ne_zero m N b l
  obtain ⟨e, r, he, hr, hRemainderRelation⟩ := h.exists_det_vanishingProduct_quotient hb h' hd
  obtain ⟨c, rfl⟩ : ∃ c, C c = r := natDegree_eq_zero.1 (by omega)
  have hc : c ≠ 0 := fun e => hd (by rw [hRemainderRelation, e, C_0, mul_zero])
  refine ⟨D, D', x, y, C c⁻¹ * x', C c⁻¹ * y', hD, hsum, h, h'.const_mul3 _, ?_⟩
  calc x * (C c⁻¹ * y') - y * (C c⁻¹ * x') = C c⁻¹ * (x * y' - y * x') := by ring
    _ = vanishingProduct m N b * C (c * c⁻¹) := by rw [hRemainderRelation, C_mul]; ring
    _ = vanishingProduct m N b := by rw [mul_inv_cancel₀ hc, C_1, mul_one]

end AuxiliaryTheory.PrimeCoordinates.ProjectiveInterpolation
