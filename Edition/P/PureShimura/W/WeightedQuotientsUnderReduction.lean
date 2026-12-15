/- Reading edition
Develops reductions of quotients of homogeneous elements with a weight, proving closure
under sums, products, quotients, powers and determinants, and showing that derivations
lower the weight by one.
-/

import P.PureShimura.R.ResidueDerivationsAndPthRoots

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModPFrobenius.P
open PureShimura2.MatrixGroup Matrix Polynomial
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext

variable {T : AuxiliaryBounds} {m m' : T.termModel} {V : ValuationSubring ℂ} {p j l : ℕ} {κ κ' : Type} [Field κ] [Field κ'] {r : m.A V ⊤ →+* κ}
  {r' : m'.A V ⊤ →+* κ'} {y y' : κ}
theorem weighted_of_homogeneous {a : m.A V ⊤} (h : T.extendedDegree j a.1) : iteratedPderiv4 r j (r a) := ⟨0, a, 1, (zero_add j).symm ▸ h, fun s x => by simp, by simp, by simp⟩
theorem weighted_mul3 (h : iteratedPderiv4 r j y) (h' : iteratedPderiv4 r l y') : iteratedPderiv4 r (j + l) (y * y') := by
  obtain ⟨⟨d, a, b, a1, a2, a3, hMulEq13⟩, d', a', b', b1, b2, hDenNeZeroSnd, hMulEqSnd⟩ := h, h'
  exact ⟨d + d', a * a', b * b', add_add_add_comm d j d' l ▸ degree_mul4 a1 b1, degree_mul4 a2 b2, by simp [a3, hDenNeZeroSnd], by
    rw [map_mul, map_mul, ← hMulEq13, ← hMulEqSnd]; ring⟩
theorem weighted_add2 (h : iteratedPderiv4 r j y) (h' : iteratedPderiv4 r j y') : iteratedPderiv4 r j (y + y') := by
  obtain ⟨⟨d, a, b, a1, a2, a3, hMulEq13⟩, d', a', b', b1, b2, hDenNeZeroSnd, hMulEqSnd⟩ := h, h'
  exact ⟨d + d', a * b' + b * a', b * b', fun s x => by
    simp only [Subring.coe_add, Subring.coe_mul, map_add, map_mul, a1 s x, a2 s x, b1 s x, b2 s x]; ring, degree_mul4 a2 b2,
    by simp [a3, hDenNeZeroSnd], by simp only [map_add, map_mul, ← hMulEq13, ← hMulEqSnd]; ring⟩
theorem weighted_intCast (n : ℤ) : iteratedPderiv4 r 0 n := map_intCast r n ▸ weighted_of_homogeneous fun s x => by simp
theorem weighted_div (h : iteratedPderiv4 r (l + j) y) (h' : iteratedPderiv4 r l y') : iteratedPderiv4 r j (y / y') := by
  obtain rfl | z := eq_or_ne y' 0
  · rw [div_zero, ← map_zero r]
    exact weighted_of_homogeneous fun s x => by simp
  obtain ⟨⟨d, a, b, a1, a2, a3, hMulEq13⟩, d', a', b', b1, b2, hDenNeZeroSnd, hMulEqSnd⟩ := h, h'
  exact ⟨d + (d' + l), a * b', b * a', (show d + (l + j) + d' = d + (d' + l) + j by ring) ▸ degree_mul4 a1 b2, degree_mul4 a2 b1,
    by simp [a3, ← hMulEqSnd, hDenNeZeroSnd, z], by rw [map_mul, map_mul, ← hMulEq13, ← hMulEqSnd]; field_simp⟩
theorem weighted_pow (h : iteratedPderiv4 r j y) (n : ℕ) : iteratedPderiv4 r (j * n) (y ^ n) :=
  n.rec (by simpa using weighted_intCast 1) fun n ih => by rw [pow_succ]; exact weighted_mul3 ih h
theorem weighted_det_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) κ} (h : ∀ i j, iteratedPderiv4 r 0 (A i j)) : iteratedPderiv4 r 0 A.det := by
  rw [det_apply']
  exact Finset.sum_induction _ _ (fun _ _ => weighted_add2) (by simpa using weighted_intCast 0) fun σ _ => weighted_mul3 (weighted_intCast _)
    (Finset.prod_induction _ (iteratedPderiv4 r 0) (fun _ _ => weighted_mul3) (by simpa using weighted_intCast 1) fun i _ => h _ _)

theorem homogeneous_left_of_mul {f g : T.R} (h : T.extendedDegree (l + j) (f * g)) (h' : T.extendedDegree l g) (z : g ≠ 0) : T.extendedDegree j f := fun s x => by
  have : T.indicatorWeight f = monomial j f := mul_right_cancel₀ (b := monomial l g) (by simpa) (by
    rw [monomial_mul_monomial, add_comm, ← torusCoaction_homogeneous h, ← torusCoaction_homogeneous h', map_mul])
  exact (torusCoaction_eval f x s).symm.trans (by rw [this, eval₂_monomial, mul_comm]; rfl)
theorem homogeneous_degree_of_index (I : LayeredIndex m) : T.extendedDegree (T.k * (T.n + 1) + 1) (m.J I) := by
  choose t ht using fun b : Fin T.n => (T.mem_const_range_iff _).2 ⟨1, _, _, m.hOneLeZ2 (I b.succ), m.hOneLeZ2 (I 0), rfl⟩
  have e := m.jac I t ht
  rw [detPowerForm] at e
  obtain ⟨d, f, g, f1, g1, q⟩ := (T.mem_const_range_iff _).1 ⟨T.h * (of fun a b => T.d a (t b)).det ^ T.k, rfl⟩
  rw [q] at e
  obtain rfl | z := eq_or_ne g 0
  · rw [show m.J I = 0 by simpa using e]
    exact fun s x => by simp
  refine homogeneous_left_of_mul ?_ g1 z
  rw [iota_injective (a₁ := m.J I * g) (a₂ := f * (m.z (I 0) ^ (T.k * (T.n + 1)) * T.ν)) (by
    have : T.ι g ≠ 0 := by simpa using z
    simp only [map_mul, map_pow, e]
    field_simp)]
  simpa using degree_mul4 f1 (degree_mul4 (extended_degree_pow (m.hOneLeZ2 (I 0)) _) T.hNeZeroUnit.2)
theorem homogeneous_term_degree (c : m.κ →₀ ℕ) (I : LayeredIndex m) : T.extendedDegree (c.degree + (1 + (T.k * (T.n + 1) + 1))) (logHeight2 m c I) :=
  degree_mul4 (m.monomial_homogeneous c) (degree_mul4 (m.hOneLeZ2 _) (homogeneous_degree_of_index I))
theorem lift_coordinate_eq_monomial (i : m.κ) : polynomialExtension r (intCastMatrixHom m V i) = monomial 1 (r (intCastMatrixHom m V i)) := gradedPoly_of_homogeneous (m.hOneLeZ2 i)

theorem lam (R : LevelFunction r) : ∃ Λ : κ →+* RatFunc κ, (∀ a, Λ (r a) = algebraMap _ _ (polynomialExtension r a)) ∧
    ∀ j y, iteratedPderiv4 r j y ↔ Λ y = RatFunc.C y * RatFunc.X ^ j := by
  have i := IsFractionRing.injective κ[X] (RatFunc κ)
  obtain ⟨Λ, h⟩ := kerFixedField R ((algebraMap κ[X] (RatFunc κ)).comp (polynomialExtension r)) fun a => ((map_eq_zero_iff _ i).trans
    ⟨fun z => by rw [← gradedPoly_eval_one, z, eval_zero], fun z => (gradedPoly_congr R (z.trans (map_zero r).symm)).trans (map_zero _)⟩).trans (R.1 a)
  refine ⟨Λ, h, fun j y => ?_⟩
  obtain ⟨a, a', z, q⟩ := rescaleUnit R y
  rw [← mul_left_inj' ((_root_.map_ne_zero Λ).2 z), ← map_mul, q, h, h, ← RatFunc.algebraMap_monomial, RingHom.comp_apply,
    RingHom.comp_apply, ← map_mul, i.eq_iff]
  exact ⟨fun d => (weightedRatio_iff_monomial_mul R).1 d a a' q, weightedRatio_of_monomial_mul R z q⟩
theorem weighted_map_of_control (R : LevelFunction r) {χ : κ' →+* κ} {N : ℕ} (g : AdditiveUnits r r' χ N) {y : κ'} (h : iteratedPderiv4 r' j y) : iteratedPderiv4 r j (χ y) := by
  obtain ⟨Λ, -, k⟩ := lam R
  have e : ∀ j (a : m'.A V ⊤), T.extendedDegree j a.1 → iteratedPderiv4 r j (χ (r' a)) := fun j a h => (k _ _).2 ((ringHom_ext_of_const_and_generators (f := (Λ.comp χ).comp r')
    (g := (eval₂RingHom (RatFunc.C.comp χ) RatFunc.X).comp (polynomialExtension r')) (fun a c => by
      obtain ⟨b, b1, b2⟩ := g.2.2.le ⟨_, ⟨a, c, rfl⟩, rfl⟩
      simpa [gradedPoly_of_homogeneous (degree_zero_of_mem_constantLift c), b2] using (k _ _).1 (weighted_of_homogeneous (degree_zero_of_mem_constantLift b1)))
    (fun i => by simpa [lift_coordinate_eq_monomial] using (k _ _).1 (g.1 i)) a).trans (by simp [gradedPoly_of_homogeneous h]))
  obtain ⟨d, a, b, a1, a2, a3, hMulEq13⟩ := h
  rw [eq_div_of_mul_eq a3 hMulEq13, map_div₀]
  exact weighted_div (e _ a a1) (e _ b a2)
theorem exists_graded_scaling {L : Type} [Field L] (χ : κ →+* L) (t : L) {O : Subring L} (c : ∀ a, a.1 ∈ T.constantLift V ⊤ → χ (r a) ∈ O)
    (z : ∀ i, χ (r (intCastMatrixHom m V i)) * t ∈ O) (a : m.A V ⊤) : (polynomialExtension r a).eval₂ χ t ∈ O := by
  obtain ⟨b, h, e⟩ := m.aLeM (S := (O.comap ((eval₂RingHom χ t).comp (polynomialExtension r))).map (m.A V ⊤).subtype)
    (fun b k => ⟨⟨_, m.algebraMap_mem5 k⟩, by simpa [gradedPoly_of_homogeneous (a := ⟨_, m.algebraMap_mem5 k⟩) (homogeneous_algebraMap b)] using c _ ⟨b, ⟨k, trivial⟩, rfl⟩, rfl⟩)
    (fun i => ⟨intCastMatrixHom m V i, by simpa [lift_coordinate_eq_monomial] using z i, rfl⟩) a.2
  exact (Subtype.ext e : b = a) ▸ h
theorem exists_unit_coeff (G : TaggedIndex m V p) (cp : m.MonomialRadical V) {L : Type} [Field L] (χ : κ →+* L) (t : L) {O : ValuationSubring L}
    (c : ∀ a, a.1 ∈ T.constantLift V ⊤ → χ (r a) ∈ O) (z : ∀ i, χ (r (intCastMatrixHom m V i)) * t ∈ O) (i : m.κ) (u : O.valuation (χ (r (intCastMatrixHom m V i)) * t) = 1) :
    ∃ c ∈ m.χ, ∃ I, O.valuation ((polynomialExtension r ⟨_, monomial_mem3 G c I⟩).eval₂ χ t) = 1 ∧
      O.valuation (χ (r ⟨_, jacobian_mem_coordAlgebra G I⟩) * t ^ (T.k * (T.n + 1) + 1)) = 1 := by
  have s := exists_graded_scaling (O := O.toSubring) χ t c z
  have h := chart2 G ((eval₂RingHom χ t).comp (polynomialExtension r)) s
  obtain ⟨c₀, hc, k⟩ := h.2 i cp (by simpa [lift_coordinate_eq_monomial] using u)
  obtain ⟨I, k⟩ := h.1 c₀ hc k
  have := (valuation_eq_one_of_mul2 (s (⟨_, m.monomial_mem2 V c₀⟩ * intCastMatrixHom m V (I 0))) (s ⟨_, jacobian_mem_coordAlgebra G I⟩) (by
    rw [← eval₂_mul, ← map_mul, mul_assoc]; exact k)).2
  rw [gradedPoly_of_homogeneous (a := ⟨_, jacobian_mem_coordAlgebra G I⟩) (homogeneous_degree_of_index I), eval₂_monomial] at this
  exact ⟨c₀, hc, I, k, this⟩
theorem exists_monomial_ne_zero2 (G : TaggedIndex m V p) (R : LevelFunction r) : ∃ c ∈ m.χ, ∃ I, r ⟨_, monomial_mem3 G c I⟩ ≠ 0 := by
  obtain ⟨_, _, _, -, g⟩ := G.2
  obtain ⟨w, u⟩ := g.exists_adapted_valuation
  obtain ⟨c, hc, I, k⟩ := exists_unit_monomial_value G u
  exact ⟨c, hc, I, fun z => ((u _).2.2 ((R.1 _).1 z)).ne k⟩
theorem image_factorization (G : TaggedIndex m V p) (c) (I : LayeredIndex m) : r ⟨_, monomial_mem3 G c I⟩ = r ⟨_, m.monomial_mem2 V c⟩ * (r (intCastMatrixHom m V (I 0)) * r ⟨_, jacobian_mem_coordAlgebra G I⟩) := by
  rw [← map_mul, ← map_mul]; rfl

variable {c : m.κ →₀ ℕ} {I : LayeredIndex m} {D : Fin (T.n + 1) → Derivation ℤ κ κ} (d : right2 p r c I D)
include d
theorem vanishing_of_lattice_translates {L : Type} [Field L] (χ : κ →+* L) (δ : Fin (T.n + 1) → Derivation ℤ L L) (u : Fin (T.n + 1) → κ) :
    (of fun i b => δ i (χ (u b))).det = (of fun i b => δ i (χ (r (intCastMatrixHom m V (I b))))).det * χ (of fun i b => D i (u b)).det := by
  rw [χ.map_det, ← det_mul]
  exact congrArg det (Matrix.ext fun i b => d.span L χ ((δ i).toLinearMap.toAddMonoidHom.comp χ.toAddMonoidHom)
    (fun a b => (congrArg (δ i) (map_mul χ a b)).trans ((δ i).leibniz _ _)) (u b))
theorem det_deriv_mul_weight_zero {t : κ} (h : iteratedPderiv4 r 0 t) {u : Fin (T.n + 1) → κ} (h' : ∀ b, iteratedPderiv4 r 1 (u b)) :
    (of fun i b => D i (u b * t)).det = t ^ (T.n + 1) * (of fun i b => D i (u b)).det := by
  obtain rfl | z := eq_or_ne t 0
  · rw [zero_pow T.n.succ_ne_zero, zero_mul]
    exact det_eq_zero_of_row_eq_zero 0 fun j => by simp
  have e := det_one_add_replicateCol_mul_replicateRow (ι := Unit) (fun i => D i t / t) fun i => r (intCastMatrixHom m V (I i))
  rw [dotProduct, Finset.sum_congr rfl fun i _ => mul_div_assoc' _ _ _, ← Finset.sum_div, d.eulerDerivation3 0 t h, Nat.cast_zero, zero_mul,
    zero_div, add_zero] at e
  rw [← one_mul (det (of fun i b => D i (u b))), ← congrArg (· * _) e, ← det_mul, ← congrArg (t ^ ·) (Fintype.card_fin (T.n + 1)),
    ← det_smul, add_mul, one_mul, Matrix.mul_assoc]
  refine congrArg det (Matrix.ext fun i b => ?_)
  simp [mul_apply, d.eulerDerivation3 1 _ (h' b)]
  field_simp
  ring
theorem weighted_deriv_pred (G : TaggedIndex m V p) (R : LevelFunction r) (hc : c ∈ m.χ) (h0 : r ⟨_, monomial_mem3 G c I⟩ ≠ 0) (h : iteratedPderiv4 r (j + 1) y) (i : Fin (T.n + 1)) :
    iteratedPderiv4 r j (D i y) := by
  obtain ⟨Λ, k, e⟩ := lam R
  let : Differential κ := ⟨D i⟩
  have s : ∀ j (a : m.A V ⊤), T.extendedDegree j a.1 → RatFunc.C (D i (r a)) * RatFunc.X ^ j = RatFunc.X * Λ (D i (r a)) := fun j a h => by
    have := derivation_vanishes_of_coords G R hc h0 Λ (.mk' (fun a => algebraMap _ _ (Differential.mapCoeffs (polynomialExtension r a)) - RatFunc.X * Λ (D i (r a)))
      fun a b => by simp only [map_add]; ring) (fun a b => by
        simp only [AddMonoidHom.mk'_apply, map_mul, Derivation.leibniz, smul_eq_mul, map_add, k]; ring) (fun b => by
        have : D i (r (intCastMatrixHom m V (I b))) = if i = b then 1 else 0 := congrFun₂ d.dual i b
        rw [AddMonoidHom.mk'_apply, lift_coordinate_eq_monomial, Differential.mapCoeffs_monomial, show Differential.deriv _ = _ from this, this]
        split_ifs <;> simp) a
    rwa [AddMonoidHom.mk'_apply, gradedPoly_of_homogeneous h, Differential.mapCoeffs_monomial, RatFunc.algebraMap_monomial, sub_eq_zero] at this
  have hForward := (e _ _).1 h
  obtain ⟨n, a, b, a1, a2, a3, hMulEq13⟩ := h
  have s1 := s _ a a1
  simp only [← hMulEq13, Derivation.leibniz, smul_eq_mul, map_add, map_mul, hForward, (e _ _).1 (weighted_of_homogeneous a2)] at s1
  exact (e _ _).2 (mul_left_cancel₀ (mul_ne_zero ((_root_.map_ne_zero RatFunc.C).2 a3) (pow_ne_zero (n + 1) RatFunc.X_ne_zero)) (by
    linear_combination (RatFunc.C y * RatFunc.X ^ (j + 1)) * s _ b a2 - s1))

end PureShimura2.ModPFrobenius.P
