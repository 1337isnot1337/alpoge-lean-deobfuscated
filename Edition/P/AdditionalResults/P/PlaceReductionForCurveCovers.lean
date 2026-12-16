/- Reading edition
Studies reduction of projective points at places of a function field, proving scaling and
composition rules, degree and proportionality of coordinate polynomials, and finiteness
and mapping of reduction sets.
-/

import P.AdditionalResults.I.InvariantPlaceFiberCardinality
import P.AdditionalResults.P.PeriodicPointsToBoundedHeightChains
set_option autoImplicit false

namespace SupplementaryConditions.C
open ArithmeticBackground MvPolynomial TwoEmbeddingInterpolation
noncomputable section
section
variable {k Φ ι κ : Type} [Field k] [Field Φ] [Algebra k Φ] [Fintype ι] [Fintype κ] {v O : IndexSet k Φ} {x : Φ}
  {y : ι → Φ} {p : ι → k}
omit [Fintype ι] in
theorem reducesTo_of_smul {h : Φ} (c : v.orthogonalCore (h • y) p) : v.orthogonalCore y p :=
  ⟨c.1, c.2.elim fun a e => ⟨a * h, fun i => by rw [mul_assoc]; exact e i⟩⟩
omit [Fintype κ] in
theorem orthogonalCore_homogeneous_map (c : v.orthogonalCore y p) {G : κ → MvPolynomial ι k} {a : ℕ} (hG : ∀ i, (G i).IsHomogeneous a)
    (nd : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) : v.orthogonalCore (fun i => aeval y (G i)) fun i => eval p (G i) :=
  ⟨fun e => c.1 (nd p (congrFun e)), c.2.elim fun s e => ⟨s ^ a, fun i => by
    rw [← aeval_smul_of_is_homogeneous (hG i)]; exact dominates_aeval_sub_eval zero_le_one e _⟩⟩
theorem aeval_dehomogenize_one [Infinite k] {A : MvPolynomial (Fin 2) k} {m : ℕ} (hA : A.IsHomogeneous m) (hx : Transcendental k x)
    (h : aeval ![x, 1] A = 0) : A = 0 := by
  have ev : ∀ {L : Type} [CommRing L] [Algebra k L] (c : L),
      Polynomial.aeval c (aeval ![Polynomial.X, 1] A : Polynomial k) = aeval ![c, 1] A := fun c => by
    rw [comp_aeval_apply]
    exact congrArg (aeval · A) (_root_.funext (Fin.forall_fin_two.2 (by simp)))
  have h1 := _root_.transcendental_iff.1 hx _ ((ev x).trans h)
  refine (mul_eq_zero.1 (MvPolynomial.funext fun y => ?_)).resolve_right (X_ne_zero 1)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro n
  have h2 := ev ((y 1)⁻¹ * y 0)
  rw [h1, map_zero, ← show (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] from
    _root_.funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩), aeval_smul_of_is_homogeneous hA] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (inv_ne_zero n))
theorem reducesTo_of_consistent {c : k} (h : consistentBlockSum v x c) : v.orthogonalCore ![x, 1] ![c, 1] :=
  ⟨fun e => one_ne_zero (congrFun e 1), 1, Fin.forall_fin_two.2 ⟨by simpa [consistentBlockSum] using h, by simp⟩⟩
theorem reducesTo_infinity_of_neg (h : O.ord2 x < 0) : O.orthogonalCore ![x, 1] ![1, 0] :=
  have x0 : x ≠ 0 := fun e => by simp [e] at h
  ⟨fun e => one_ne_zero (congrFun e 0), x⁻¹, Fin.forall_fin_two.2
    ⟨by simp [x0], by simpa using (O.ordGe_ord_self x⁻¹).mono (m := 1) (by rw [O.order_inv2]; omega)⟩⟩
omit [Fintype ι] in
theorem reducesTo_smul (c : v.orthogonalCore y p) {a : k} (a0 : a ≠ 0) : v.orthogonalCore y (a • p) :=
  ⟨smul_ne_zero a0 c.1, c.2.elim fun u e => ⟨a • u, fun j => by
    convert (e j).smul a using 1
    rw [smul_sub, smul_mul_assoc, Pi.smul_apply, smul_eq_mul, map_mul, ← Algebra.smul_def]⟩⟩
theorem MinimalPoleFunction.placeOrder3 (h : MinimalPoleFunction O x) : O.placeOrder3 ![x, 1] = O.ord2 x ∧ ∀ v, v ≠ O → v.placeOrder3 ![x, 1] = 0 :=
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  ⟨IndexSet.minOrd_eq_of_attained (i := 0) (Fin.forall_fin_two.2 ⟨O.ordGe_ord_self x, O.ordGe_zero_one.mono h.neg.le⟩) (by simp [O.ordGe_iff_le_ord x0]),
    fun v hWitness => IndexSet.minOrd_eq_of_attained (i := 1) (Fin.forall_fin_two.2 ⟨h.reg v hWitness, v.ordGe_zero_one⟩) (by simp [IndexSet.ordGe_iff])⟩

variable [IsAlgClosed k] [CharZero k] [OneVariableFunctionField k Φ]
theorem vectorToMatrix (hy : y ≠ 0) {G : κ → MvPolynomial ι k} {a : ℕ} (hG : ∀ i, (G i).IsHomogeneous a)
    (nd : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) (v : IndexSet k Φ) :
    (fun i => aeval y (G i)) ≠ 0 ∧ v.placeOrder3 (fun i => aeval y (G i)) = a * v.placeOrder3 y := by
  obtain ⟨t, ht⟩ := v.exists_lift_of_ne_zero hy
  obtain ⟨i, hi⟩ := not_forall.1 (mt (nd t) ht.1)
  rw [← ht.vanishes_iff_zero_or_le_order (hG i), IndexSet.vanishes_iff_zero_or_le_order (hG i)] at hi
  exact ⟨fun e => hi ((congrFun e i).symm ▸ v.order_ge_zero_left _), IndexSet.minOrd_eq_of_attained (i := i)
    (fun j => by simpa using (IndexSet.vanishes_iff_zero_or_le_order (hG j)).1 (v.vanishesToOrder_zero y _)) hi⟩
theorem MinimalPoleFunction.exists_place_orthogonal (h : MinimalPoleFunction O x) {t : Fin 2 → k} (ht : t ≠ 0) : ∃ v : IndexSet k Φ, v.orthogonalCore ![x, 1] t := by
  by_cases e : t 1 = 0
  · refine ⟨O, ?_⟩
    convert reducesTo_smul (reducesTo_infinity_of_neg h.neg) (a := t 0) fun s => ht (_root_.funext (Fin.forall_fin_two.2 ⟨s, e⟩))
    exact _root_.funext (Fin.forall_fin_two.2 (by simp [e]))
  obtain ⟨a1, -, -⟩ := h.sub2 (t 0 / t 1)
  obtain ⟨T, t1, t2⟩ := exists_zero_places_sum_eq_degree (k := k) (x - algebraMap k Φ (t 0 / t 1))
  obtain ⟨v, hWitness, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (t2.trans_ne (by have := a1.neg; rw [a1.reg.compatible_pairing_sum_formula]; omega))
  refine ⟨v, ?_⟩
  convert reducesTo_smul (reducesTo_of_consistent (v.ordGe_iff.2 (.inr ((t1 v).1 hWitness)))) e
  exact _root_.funext (Fin.forall_fin_two.2 (by simp [mul_div_cancel₀ _ e]))
theorem MinimalPoleFunction.exists_homogeneous_aeval_eq (h : MinimalPoleFunction O x) (h1 : O.ord2 x = -1) (N : ℕ) : ∀ b, weightedSimplex O b → O.OrderGE b (-N) →
    ∃ A : MvPolynomial (Fin 2) k, A.IsHomogeneous N ∧ aeval ![x, 1] A = b := by
  induction N with
  | zero =>
    intro b r e
    obtain ⟨c, rfl⟩ := r.const ((dominatesIterates_iff_le_of_nonpos O le_rfl).1 e)
    exact ⟨C c, isHomogeneous_C _ c, aeval_C _ c⟩
  | succ N ih =>
    intro b r e
    obtain ⟨c, hc⟩ := reduce2 (pow_ne_zero (N + 1) fun e : x = 0 => by simp [e] at h1) (e.mono (by simp [h1]))
    obtain ⟨A, a1, a2⟩ := ih _ (fun v hWitness => (r v hWitness).sub2 ((h.reg.pow _ v hWitness).smul c)) (hc.mono (by simp [h1]))
    exact ⟨_, (a1.mul (isHomogeneous_X k 1)).add ((isHomogeneous_X_pow 0 _).C_mul c), by simp [a2, Algebra.smul_def]⟩
end

variable {K : Type} [Field K] [NumberField K] {P P' : CoordinateFamily (PrimeFieldClosure K) 2}
theorem exists_descent_of_galois_scalar {ι τ : Type} (A : ι → MvPolynomial τ (PrimeFieldClosure K)) {j : ι} (h0 : A j ≠ 0)
    (h : ∀ σ : PrimeFieldClosure K ≃ₐ[K] PrimeFieldClosure K, ∃ c, ∀ i, map (σ : PrimeFieldClosure K →+* PrimeFieldClosure K) (A i) = C c * A i) :
    ∃ (s : PrimeFieldClosure K) (B : ι → MvPolynomial τ K), s ≠ 0 ∧ ∀ i, map (algebraMap K (PrimeFieldClosure K)) (B i) = C s * A i := by
  obtain ⟨α, a0⟩ := exists_coeff_ne_zero h0
  choose B hB using fun i => (mem_range_map_iff_coeffs_subset (f := algebraMap K (PrimeFieldClosure K))
    (x := C ((A j).coeff α)⁻¹ * A i)).2 fun t ht => (InfiniteGalois.mem_range_algebraMap_iff_fixed t).2 fun σ => by
      obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 ht
      obtain ⟨c, hc⟩ := h σ
      have e : ∀ i β, σ ((A i).coeff β) = c * (A i).coeff β := fun i β => by
        rw [← coeff_C_mul, ← hc, coeff_map]; rfl
      have c0 : c ≠ 0 := left_ne_zero_of_mul (e j α ▸ (map_ne_zero σ).2 a0)
      rw [coeff_C_mul, map_mul, map_inv₀, e, e, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ c0]
  exact ⟨_, B, inv_ne_zero a0, hB⟩
omit [NumberField K] in
theorem AuxiliaryBounds.map {σ : PrimeFieldClosure K ≃ₐ[K] PrimeFieldClosure K} {τ : P.Φ →+* P.Φ} (t : AuxiliaryBounds P σ τ) {ι : Type} {y : ι → P.Φ} (h : ∀ i, τ (y i) = y i)
    (A : MvPolynomial ι (PrimeFieldClosure K)) : τ (MvPolynomial.aeval y A) = MvPolynomial.aeval y (map (σ : PrimeFieldClosure K →+* PrimeFieldClosure K) A) := by
  induction A using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, aeval_C, t.1]; rfl
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, map_X, aeval_X, a, h]
theorem exists_rational_scalar_multiple (d : sectionDefect P) : ∃ (s : PrimeFieldClosure K) (q : ProjPolynomial K 2), s ≠ 0 ∧ map (algebraMap K (PrimeFieldClosure K)) q = C s * P.H := by
  obtain ⟨s, B, a, b⟩ := exists_descent_of_galois_scalar (fun _ : Unit => P.H) (j := ()) P.curveEq_isForm.1 fun σ => by
    obtain ⟨τ, t⟩ := d σ
    have h1 := P.curveEq_isForm.2.map (σ : PrimeFieldClosure K →+* PrimeFieldClosure K)
    obtain ⟨R, e⟩ := (P.homogeneous_aeval_eq_zero_iff h1).1 (by
      rw [← t.map t.2, (P.homogeneous_aeval_eq_zero_iff P.curveEq_isForm.2).2 dvd_rfl, map_zero])
    rcases eq_or_ne R 0 with rfl | hLowerPos
    · exact ⟨0, fun _ => by rw [e, mul_zero, C_0, zero_mul]⟩
    have h2 := h1.totalDegree_le
    rw [e, totalDegree_mul_of_isDomain P.curveEq_isForm.1 hLowerPos, add_le_iff_nonpos_right, Nat.le_zero,
      totalDegree_eq_zero_iff_eq_C] at h2
    exact ⟨_, fun _ => by rw [e, mul_comm, ← h2]⟩
  exact ⟨s, _, a, b ()⟩

def boxTensor {ι : Type} (m : ℕ) (A : ι → ProjPolynomial K 1) : Prop :=
  (∀ i, (A i).IsHomogeneous m) ∧ ∀ t, (∀ i, eval t (map (algebraMap K (PrimeFieldClosure K)) (A i)) = 0) → t = 0
def map_aeval15 {ι : Type} (x : P.Φ) (A : ι → ProjPolynomial K 1) (i : ι) : P.Φ := aeval ![x, 1] (map (algebraMap K (PrimeFieldClosure K)) (A i))
variable {O : IndexSet (PrimeFieldClosure K) P.Φ} {x : P.Φ}

theorem exists_box_tensor_eval (d : sectionDefect P) (hO : Invariant2 P O) (h : FiniteCoords P O x) (h1 : O.ord2 x = -1) :
    ∃ (A : Fin 3 → ProjPolynomial K 1) (u : P.Φ), boxTensor P.e A ∧ map_aeval15 x A = u • P.y := by
  classical
  have hValNe := O.transcendental_of_ord_ne_zero h.1.neg.ne
  obtain ⟨_, ⟨u, ⟨u0, u1⟩, rfl⟩, hGreatest⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ u, (u ≠ 0 ∧ ∀ i, weightedSimplex O (u * P.y i)) ∧ O.ord2 u = n)
    ⟨0, fun _ ⟨u, a, e⟩ => e ▸ by simpa [P.one] using (a.2 P.b).le⟩ (by
      choose p p0 p1 p2 _ using fun i => h.1.clear (P.y i)
      refine ⟨_, ∏ i, p i, ⟨Finset.prod_ne_zero_iff.2 fun i _ => p0 i, fun i v hWitness => ?_⟩, rfl⟩
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
      simpa using (IndexSet.OrderGE.abelianProd (s := Finset.univ.erase i) (n := fun _ => 0) fun j _ => p1 j v hWitness).mul (p2 i v hWitness))
  have k1_2 : ∀ v, v ≠ O → v.placeOrder3 (u • P.y) = 0 := fun v hWitness => by
    obtain ⟨i, hi⟩ : ∃ i, ¬ v.OrderGE (u * P.y i) 1 := by_contra fun n => by
      obtain ⟨z, hTraceBounds, topGram, hRatioBound, hDerivFourth⟩ := exists_degree_one_function (fun s => s O x h.1.reg h1) hWitness
      have z0 : z⁻¹ ≠ 0 := inv_ne_zero fun e => by simp [e] at topGram
      have := hGreatest _ ⟨z⁻¹ * u, ⟨mul_ne_zero z0 u0, fun i w hw => by
        rw [mul_assoc, IndexSet.ordGe_mul_iff z0, w.order_inv2]
        by_cases e : w = v
        · rw [e, hRatioBound]; exact by_contra fun s => n ⟨i, s⟩
        · rw [hDerivFourth w e hw]; exact u1 i w hw⟩, rfl⟩
      rw [O.order_mul6 z0 u0, O.order_inv2] at this
      omega
    exact IndexSet.minOrd_eq_of_attained (i := i) (fun j => u1 j v hWitness) hi
  have hCardLt3 : O.placeOrder3 (u • P.y) = -P.e := by
    rw [P.evalExpand, ← height_smul P.y u0, ArithmeticBackground.ht, finsum_eq_single _ O fun v hWitness => by rw [k1_2 v hWitness, neg_zero], neg_neg]
  choose A a1 a2 using fun i => h.1.exists_homogeneous_aeval_eq h1 P.e _ (u1 i) (hCardLt3 ▸ O.ordGe_minOrd (u • P.y) i)
  obtain ⟨s, B, s0, b⟩ := exists_descent_of_galois_scalar A (j := P.b) (fun e => u0 (by simpa [e, P.one] using (a2 P.b).symm)) fun σ => by
    obtain ⟨τ, t⟩ := d σ
    obtain ⟨c, hc⟩ := weightedSimplex.const (O := O) (a := τ u / u) (fun v hWitness => by
      obtain ⟨i, i0, hMinOrd⟩ := v.exists_coord_attaining_minOrd (smul_ne_zero u0 P.coords_ne_zero2)
      have r := (hO.reg2 t (u1 i) v hWitness).mul (v.ordGe_ord_self (u * P.y i)⁻¹)
      rwa [v.order_inv2, show v.ord2 (u * P.y i) = 0 from hMinOrd.trans (k1_2 v hWitness), map_mul, t.2, ← div_eq_mul_inv,
        mul_div_mul_right _ _ (right_ne_zero_of_mul i0)] at r)
      (by rw [O.order_div2 ((map_ne_zero τ).2 u0) u0, hO σ τ t, sub_self])
    refine ⟨c, fun i => sub_eq_zero.1 (aeval_dehomogenize_one (((a1 i).map _).sub ((a1 i).C_mul c)) hValNe ?_)⟩
    rw [map_sub, ← t.map (Fin.forall_fin_two.2 ⟨h.2 σ τ t, map_one τ⟩), map_mul, aeval_C, a2, ← hc, map_mul, t.2,
      ← mul_assoc, div_mul_cancel₀ _ u0, sub_self]
  refine ⟨B, algebraMap _ _ s * u, ⟨fun i => IsHomogeneous.of_map (algebraMap K (PrimeFieldClosure K)).injective
    (b i ▸ (a1 i).C_mul s), fun t ht => by_contra fun n => ?_⟩,
    _root_.funext fun i => by rw [map_aeval15, b, map_mul, aeval_C, a2, ← mul_assoc]; rfl⟩
  obtain ⟨v, hWitness⟩ := h.1.exists_place_orthogonal n
  obtain ⟨i, i0, hMinOrd⟩ := v.exists_coord_attaining_minOrd (smul_ne_zero u0 P.coords_ne_zero2)
  have r := (hWitness.vanishes_iff_zero_or_le_order (a1 i)).2 (by simpa [b, s0] using ht i)
  rw [IndexSet.vanishes_iff_zero_or_le_order (a1 i), a2] at r
  replace r := ((v.ordGe_iff_le_ord i0).1 r).trans_eq hMinOrd
  by_cases e : v = O
  · rw [e, hCardLt3, h.1.placeOrder3.1, h1] at r; omega
  · rw [k1_2 v e, h.1.placeOrder3.2 v e] at r; omega

theorem degree_eq_proportional_of_same_image (h : MinimalPoleFunction O x) {A B : Fin 3 → ProjPolynomial K 1} {a b : ℕ} (hA : boxTensor a A) (hB : boxTensor b B) {α β : P.Φ}
    {u : Fin 3 → P.Φ} (e : map_aeval15 x A = α • u) (e' : map_aeval15 x B = β • u) : a = b ∧ ∃ c : K, ∀ i, A i = C c * B i := by
  have n1 : (![x, 1] : Fin 2 → P.Φ) ≠ 0 := fun s => one_ne_zero (congrFun s 1)
  have k1_2 : ∀ v : IndexSet (PrimeFieldClosure K) P.Φ, map_aeval15 x A ≠ 0 ∧ v.placeOrder3 (map_aeval15 x A) = _ := vectorToMatrix n1 (fun i => (hA.1 i).map _) hA.2
  have hCardLt3 : ∀ v : IndexSet (PrimeFieldClosure K) P.Φ, map_aeval15 x B ≠ 0 ∧ v.placeOrder3 (map_aeval15 x B) = _ := vectorToMatrix n1 (fun i => (hB.1 i).map _) hB.2
  obtain ⟨a0, u0⟩ := smul_ne_zero_iff.1 (e ▸ (k1_2 O).1)
  obtain ⟨hScalarNe, -⟩ := smul_ne_zero_iff.1 (e' ▸ (hCardLt3 O).1)
  have hValEq := fun v : IndexSet (PrimeFieldClosure K) P.Φ => (v.minOrd_smul u0 a0).symm.trans (e ▸ (k1_2 v).2)
  have hValEqAlt := fun v : IndexSet (PrimeFieldClosure K) P.Φ => (v.minOrd_smul u0 hScalarNe).symm.trans (e' ▸ (hCardLt3 v).2)
  obtain ⟨c, c0, rfl⟩ := eq_smul_of_valuations_eq O a0 hScalarNe fun v hWitness => by
    have := hValEq v
    have := hValEqAlt v
    rw [h.placeOrder3.2 v hWitness] at *
    omega
  obtain rfl : a = b := by
    have s := hValEq O
    rw [O.order_mul6 ((map_ne_zero _).2 c0) hScalarNe, O.order_algebra_map, zero_add, hValEqAlt, h.placeOrder3.1] at s
    exact_mod_cast (mul_right_cancel₀ h.neg.ne s).symm
  have hAMapEq : ∀ i, map (algebraMap K (PrimeFieldClosure K)) (A i) = C c * map (algebraMap K (PrimeFieldClosure K)) (B i) := fun i =>
    sub_eq_zero.1 (aeval_dehomogenize_one (((hA.1 i).map _).sub (((hB.1 i).map _).C_mul c)) (O.transcendental_of_ord_ne_zero h.neg.ne) (by
      rw [map_sub, map_mul, aeval_C, sub_eq_zero]
      exact (congrFun e i).trans ((mul_assoc _ _ _).trans (congrArg _ (congrFun e' i).symm))))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (hCardLt3 O).1
  obtain ⟨γ, hCoeffNe⟩ := exists_coeff_ne_zero (show B j ≠ 0 from fun s => hj (by simp [map_aeval15, s]))
  refine ⟨rfl, (A j).coeff γ / (B j).coeff γ, fun i => map_injective _ (algebraMap K (PrimeFieldClosure K)).injective ?_⟩
  rw [hAMapEq, map_mul, map_C, map_div₀, ← coeff_map _ (A j), hAMapEq, coeff_C_mul, coeff_map,
    mul_div_cancel_right₀ _ ((map_ne_zero _).2 hCoeffNe)]

omit [NumberField K] in
theorem HomogeneousSelfMap.auxNode {m : ℕ} (ψ : HomogeneousSelfMap K 1 m) : boxTensor m ψ.F := ⟨ψ.hom, fun t h => ψ.hTrivialZero t fun i => by
  rw [aeval_def, ← eval_map]; exact h i⟩
omit [NumberField K] in
theorem aeval_map_bind {L ι τ : Type} [CommRing L] [Algebra (PrimeFieldClosure K) L] (y : τ → L) (F : ι → MvPolynomial τ K) (G : MvPolynomial ι K) :
    aeval y (map (algebraMap K (PrimeFieldClosure K)) (bind₁ F G)) =
      aeval (fun i => aeval y (map (algebraMap K (PrimeFieldClosure K)) (F i))) (map (algebraMap K (PrimeFieldClosure K)) G) := by
  rw [map_bind₁, aeval_bind₁]

theorem degree_relation_proportional_lift {δ m : ℕ} (f : ProjectiveEndomorphism K δ) (δ0 : 0 < δ) (o : Over (planeMapOverAlgebraicClosure f δ0) P P') (h : MinimalPoleFunction O x) {z : P'.Φ}
    (ψ : HomogeneousSelfMap K 1 m) (hψ : map_aeval15 x ψ.F 0 = map_aeval15 x ψ.F 1 * o.φ z) {A A' : Fin 3 → ProjPolynomial K 1} {u : P.Φ} {u' : P'.Φ}
    (n : boxTensor P.e A) (e : map_aeval15 x A = u • P.y) (n' : boxTensor P'.e A') (e' : map_aeval15 z A' = u' • P'.y) :
    m * P'.e = δ * P.e ∧ ∃ c : K, ∀ i, bind₁ ψ.F (A' i) = C c * bind₁ A (f.F i) := by
  rw [mul_comm δ]
  refine degree_eq_proportional_of_same_image h ⟨fun i => (n'.1 i).aeval _ ψ.hom, fun t s => (HomogeneousSelfMap.auxNode ψ).2 t (congrFun (n'.2 _ fun i =>
      (aeval_map_bind t _ _).symm.trans (s i)))⟩ ⟨fun i => (f.hom i).aeval _ n.1, fun t s => n.2 t (congrFun
      ((planeMapOverAlgebraicClosure f δ0).hSolutions _ fun i => (aeval_map_bind t _ _).symm.trans (s i)))⟩ (α := map_aeval15 x ψ.F 1 ^ P'.e * (o.φ u' * o.c))
    (β := u ^ δ) (u := (planeMapOverAlgebraicClosure f δ0).map_mem2 P.y) (_root_.funext fun i => ?_) (_root_.funext fun i => ?_)
  · have k : map_aeval15 x ψ.F = map_aeval15 x ψ.F 1 • fun i => o.φ (![z, 1] i) :=
      _root_.funext (Fin.forall_fin_two.2 ⟨hψ, by simp⟩)
    refine (aeval_map_bind _ _ _).trans ((congrArg (aeval · _) k).trans ?_)
    rw [aeval_smul_of_is_homogeneous ((n'.1 i).map _), ← algHom_aeval, show aeval _ _ = u' * P'.y i from congrFun e' i, map_mul, o.eq,
      Pi.smul_apply, smul_eq_mul, mul_assoc, mul_assoc]
  · exact (aeval_map_bind _ _ _).trans ((congrArg (aeval · _) e).trans (aeval_smul_of_is_homogeneous ((f.hom i).map _) _ _))

def paired_common_condition_proof (x : P.Φ) (S : Set (IndexSet (PrimeFieldClosure K) P.Φ)) : Set (CoordSpace K 1) :=
  projCoords '' {a | ∃ v ∈ S, v.orthogonalCore ![x, 1] (up (projCoords a))}
omit [NumberField K] in
theorem exists_smul_of_up_eq_smul {ι : Type} {t t' : ι → K} {c : PrimeFieldClosure K} (h : up t' = c • up t) : ∃ a : K, t' = a • t := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact ⟨0, _root_.funext fun i => (algebraMap K (PrimeFieldClosure K)).injective (by simpa [up] using congrFun h i)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  refine ⟨t' i / t i, _root_.funext fun j => (algebraMap K (PrimeFieldClosure K)).injective ?_⟩
  have a : algebraMap K (PrimeFieldClosure K) (t' i) = c * algebraMap K _ (t i) := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, a, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hi)]
  exact congrFun h j
omit [NumberField K] in
theorem reductionSet_finite_zero_not_mem {S : Set (IndexSet (PrimeFieldClosure K) P.Φ)} (h : S.Finite) : (paired_common_condition_proof x S).Finite ∧ 0 ∉ paired_common_condition_proof x S := by
  refine ⟨((h.biUnion fun v _ => Set.Subsingleton.finite (s := {a | v.orthogonalCore ![x, 1] (up (projCoords a))})
    fun a s b s' => ?_).subset fun a z => ?_).image _, ?_⟩
  · obtain ⟨c, e⟩ := (s.unique2 s').elim fun _ => exists_smul_of_up_eq_smul
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    clear e s s'
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd (e1.trans (mul_zero c)) one_ne_zero
    · obtain rfl : 0 = c := e1.trans (mul_one c)
      exact absurd (e0.trans (zero_mul a)) one_ne_zero
    · obtain rfl : 1 = c := e1.trans (mul_one c)
      exact congrArg some (e0.trans (one_mul a)).symm
  · exact z.elim fun v s => Set.mem_iUnion₂.2 ⟨v, s.1, s.2⟩
  · rintro ⟨a, ⟨v, -, s⟩, e⟩
    exact s.1 (by rw [e]; exact _root_.funext fun _ => map_zero _)
theorem FiniteCoords.orthogonalCore_eval (h : FiniteCoords P O x) (d : sectionDefect P) {v : IndexSet (PrimeFieldClosure K) P.Φ} (hWitness : Invariant2 P v) :
    ∃ a, v.orthogonalCore ![x, 1] (up (projCoords a)) := by
  by_cases e : v = O
  · exact ⟨none, by
      convert e ▸ reducesTo_infinity_of_neg h.1.neg
      exact _root_.funext (Fin.forall_fin_two.2 ⟨map_one _, map_zero _⟩)⟩
  obtain ⟨c, hc⟩ := v.exists_const_order_sub_ge_one (h.1.reg v e)
  obtain ⟨a, rfl⟩ := h.val d hWitness hc
  exact ⟨some a, by
    convert reducesTo_of_consistent hc
    exact _root_.funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)⟩
omit [NumberField K] in
theorem boxTensor.orthogonalCore_eval {ι : Type} {m : ℕ} {A : ι → ProjPolynomial K 1} (n : boxTensor m A) {v : IndexSet (PrimeFieldClosure K) P.Φ} {t : CoordSpace K 1}
    (h : v.orthogonalCore ![x, 1] (up t)) : v.orthogonalCore (map_aeval15 x A) (up fun i => eval t (A i)) := by
  rw [show (up fun i => eval t (A i)) = fun i => eval (up t) (map (algebraMap K (PrimeFieldClosure K)) (A i)) from
    _root_.funext fun i => MvPolynomial.map_eval (algebraMap K (PrimeFieldClosure K)) t (A i)]
  exact orthogonalCore_homogeneous_map h (fun i => (n.1 i).map _) n.2
theorem mapsTo_reductionSet {m : ℕ} (φ : P'.Φ →ₐ[PrimeFieldClosure K] P.Φ) {O' : IndexSet (PrimeFieldClosure K) P'.Φ} {z : P'.Φ} (h : FiniteCoords P' O' z) (d : sectionDefect P')
    (ψ : HomogeneousSelfMap K 1 m) (hψ : map_aeval15 x ψ.F 0 = map_aeval15 x ψ.F 1 * φ z) {S : Set (IndexSet (PrimeFieldClosure K) P.Φ)} {S' : Set (IndexSet (PrimeFieldClosure K) P'.Φ)}
    (hS : ∀ v ∈ S, upper_companion φ v ∈ S' ∧ Invariant2 P' (upper_companion φ v)) : ψ.MapsToProj (paired_common_condition_proof x S) (paired_common_condition_proof z S') := by
  rintro _ ⟨a, ⟨v, hWitness, s⟩, rfl⟩
  obtain ⟨b, hb⟩ := h.orthogonalCore_eval d (hS v hWitness).2
  have k1_2 := (HomogeneousSelfMap.auxNode ψ).orthogonalCore_eval s
  rw [show map_aeval15 x ψ.F = map_aeval15 x ψ.F 1 • fun i => φ (![z, 1] i) from
    _root_.funext (Fin.forall_fin_two.2 ⟨hψ, by simp⟩)] at k1_2
  obtain ⟨c, e⟩ := ((reducesTo_of_smul k1_2).unique2 ⟨hb.1, hb.2.elim fun u e => ⟨φ u, fun i => by
    simpa only [map_sub, map_mul, AlgHom.commutes] using (ordGe_one_map_iff φ v _).2 (e i)⟩⟩).elim fun _ => exists_smul_of_up_eq_smul
  exact ⟨c, fun n => hb.1 (by rw [e, n, zero_smul]; exact _root_.funext fun _ => map_zero _), b,
    ⟨_, (hS v hWitness).1, hb⟩, e⟩

end
end SupplementaryConditions.C
