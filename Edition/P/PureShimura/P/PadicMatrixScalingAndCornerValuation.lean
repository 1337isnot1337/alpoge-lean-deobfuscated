/- Reading edition
Defines when a p-adic matrix becomes integral after scaling by a power of l, proves its
algebraic and topological properties, and studies a determinant valuation attached to
central idempotent corners.
-/

import P.PureShimura.T.TraceDualBasesOfMatrixAlgebras

set_option autoImplicit false
noncomputable section
namespace PureShimura2.HasPermutationExpansion
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]
section
variable {K : Type} [Field K] {A : Subalgebra K (Matrix ι ι K)}
def subalgebraCenter (A : Subalgebra K (Matrix ι ι K)) : Subalgebra K (Matrix ι ι K) := A ⊓ Subalgebra.centralizer K (A : Set (Matrix ι ι K))
theorem idempotent_trace_det_eq_pow {e : Matrix ι ι K} (h : e * e = e) : ∃ d : ℕ, e.trace = d ∧ ∀ c : K, (c • e + (1 - e)).det = c ^ d := by
  have p : LinearMap.IsProj (LinearMap.range e.toLin') e.toLin' :=
    ⟨fun x => ⟨x, rfl⟩, by rintro _ ⟨x, rfl⟩; rw [toLin'_apply, toLin'_apply, mulVec_mulVec, h]⟩
  refine ⟨_, by rw [← p.trace, trace_toLin'_eq], fun c => ?_⟩
  have : (c • e + (1 - e)).toLin' = (Submodule.prodEquivOfIsCompl _ _ p.isCompl).conj ((c • LinearMap.id).prodMap LinearMap.id) := by
    rw [map_add, map_sub, map_smul, toLin'_one, ← (Submodule.prodEquivOfIsCompl _ _ p.isCompl).conj_id]
    refine (congrArg (fun f => c • f + (_ - f)) p.eq_conj_prodMap).trans ?_
    rw [← map_smul, ← map_sub, ← map_add]
    congr 1; ext <;> simp
  rw [← LinearMap.det_toLin', this, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap]
  simp
def IsPrimitiveCentralIdempotent (A : Subalgebra K (Matrix ι ι K)) (e : Matrix ι ι K) : Prop :=
  e ∈ subalgebraCenter A ∧ e * e = e ∧ e ≠ 0 ∧ ∀ f ∈ subalgebraCenter A, f * f = f → f * e = 0 ∨ f * e = e
theorem exists_primitive_decomposition [CharZero K] (k : ℕ) : ∀ e ∈ subalgebraCenter A, e * e = e → e ≠ 0 → e.trace = k → ∃ (Λ : Type) (_ : Fintype Λ)
    (ε : Λ → Matrix ι ι K), Fintype.card Λ ≤ k ∧ ∑ i, ε i = e ∧ (∀ i, IsPrimitiveCentralIdempotent A (ε i) ∧ ε i * e = ε i) ∧
      Pairwise fun i j => ε i * ε j = 0 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro e e1 e2 e0 hInd
  by_cases p : IsPrimitiveCentralIdempotent A e
  · obtain ⟨a, a0, -, a1⟩ := idempotent_trace_pos_le_card e2 e0
    exact ⟨Unit, inferInstance, fun _ => e, by rwa [← Nat.cast_injective (a1.symm.trans hInd)], by simp, fun _ => ⟨p, e2⟩,
      Subsingleton.pairwise⟩
  simp only [IsPrimitiveCentralIdempotent, e1, e2, true_and, not_and, not_forall, not_or] at p
  obtain ⟨f, f1, f2, hCombined3, hfSpec⟩ := p e0
  have c := e1.2 f f1.1
  have g1 : f * e * (f * e) = f * e := by linear_combination (norm := noncomm_ring) f2 * e * e + f * e2 - f * c * e
  have hFee : f * e * e = f * e := by rw [mul_assoc, e2]
  have m := mul_mem f1 e1
  generalize f * e = u at *
  have hEU : e * u = u := (m.2 e e1.1).trans hFee
  have g2 : (e - u) * (e - u) = e - u := by linear_combination (norm := noncomm_ring) e2 + g1 - hFee - hEU
  obtain ⟨a, a0, -, a1⟩ := idempotent_trace_pos_le_card g1 hCombined3
  obtain ⟨b, hbProp, -, hbRest⟩ := idempotent_trace_pos_le_card g2 (sub_ne_zero.2 (Ne.symm hfSpec))
  obtain rfl : k = a + b := Nat.cast_injective (R := K) (by rw [Nat.cast_add, ← hInd, ← a1, ← hbRest, trace_sub, add_sub_cancel])
  obtain ⟨Λ, _, ε, h1, h2, h3, h4⟩ := ih a (by omega) u m g1 hCombined3 a1
  obtain ⟨Λ', _, ε', hAdjoint, hkAddTwo, hLower, hWeightedMul⟩ := ih b (by omega) _ (sub_mem e1 m) g2 (sub_ne_zero.2 (Ne.symm hfSpec)) hbRest
  have o : ∀ i j, ε i * ε' j = 0 := fun i j => by
    rw [← (h3 i).2, ← (hLower j).2, ← (hLower j).1.1.2 _ (sub_mem e1 m).1, mul_assoc, ← mul_assoc u, mul_sub, hFee, g1]; simp
  refine ⟨Λ ⊕ Λ', inferInstance, Sum.elim ε ε', by rw [Fintype.card_sum]; omega, by simp [h2, hkAddTwo], ?_, ?_⟩
  · rintro (i | i)
    · exact ⟨(h3 i).1, show ε i * e = ε i by rw [← (h3 i).2, mul_assoc, hFee]⟩
    · exact ⟨(hLower i).1, show ε' i * e = ε' i by rw [← (hLower i).2, mul_assoc, sub_mul, hFee, e2]⟩
  · rintro (i | i) (j | j) n
    exacts [h4 fun z => n (congrArg _ z), o i j, ((h3 j).1.1.2 _ (hLower i).1.1.1).trans (o j i), hWeightedMul fun z => n (congrArg _ z)]
variable {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι K} (d : IsTraceDualBasisPair A.toSubmodule b b') {e : Matrix ι ι K} (p : IsPrimitiveCentralIdempotent A e)
include d p
theorem IsPrimitiveCentralIdempotent.inv2 {x : Matrix ι ι K} (m : x ∈ subalgebraCenter A) (n : x * e ≠ 0) : ∃ y ∈ subalgebraCenter A, y * x = e := by
  obtain ⟨f, y, f1, heMulY, -, f2, hCombined3, y2⟩ := d.exists_fitting_idempotent m.1 m.2
  refine ⟨e * y, mul_mem p.1 heMulY, ?_⟩
  rw [mul_assoc, y2, mul_sub, f1.2 e p.1.1, (p.2.2.2 f f1 f2).resolve_right fun z => n (by
    rw [← z, ← mul_assoc, hCombined3, zero_mul]), mul_one, sub_zero]
theorem IsPrimitiveCentralIdempotent.eq_zero_or_eq_zero_of_mul_sandwich [CharZero K] {x y : Matrix ι ι K} (m : x ∈ A) (x1 : x * e = x) (heMulY : e * y = y) (h : ∀ a ∈ A, x * a * y = 0) :
    x = 0 ∨ y = 0 := by
  obtain ⟨w, hWidthBound, -, hWLast⟩ := d.exists_central_inv_casimir
  refine or_iff_not_imp_right.2 fun n => d.auxNode m fun a k => ?_
  have c : ∑ j, b j * (w * a * x) * b' j ∈ subalgebraCenter A :=
    ⟨sum_mem fun j _ => mul_mem (mul_mem (d.m' j).1 (mul_mem (mul_mem hWidthBound k) m)) (d.m' j).2, fun _ k => d.lieCenter k _⟩
  have := d.trace_averaged_mul_central (w * a * x) e p.1.2
  have z0 : (∑ j, b j * (w * a * x) * b' j) * e = 0 := by_contra fun z => n (by
    obtain ⟨u, -, k⟩ := p.inv2 d c z
    rw [← heMulY, ← k, mul_assoc, Finset.sum_mul]
    simp only [mul_assoc, ← mul_assoc x, h _ (d.m' _).2, mul_zero, Finset.sum_const_zero])
  rw [z0, trace_zero, ← mul_assoc, mul_assoc _ x, x1, trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 hWLast, one_mul, trace_mul_comm] at this
  exact this.symm
end
variable {l : ℕ} [Fact l.Prime] {x y n n' e : Matrix ι ι ℚ_[l]}
abbrev padicIntMatrices (l : ℕ) [Fact l.Prime] : Subring (Matrix ι ι ℚ_[l]) := (PadicInt.subring l).matrix
def xs2 (a : ℤ) (x : Matrix ι ι ℚ_[l]) : Prop := (l : ℚ_[l]) ^ a • x ∈ padicIntMatrices l
theorem prime_cast_ne_zero4 : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem pow_mul_mem_padicInt_iff {a : ℤ} {c : ℚ_[l]} (h : c ≠ 0) : (l : ℚ_[l]) ^ a * c ∈ PadicInt.subring l ↔ 0 ≤ a + c.valuation := by
  rw [PadicInt.mem_subring_iff, Padic.norm_le_one_iff_val_nonneg, Padic.valuation_mul (zpow_ne_zero _ prime_cast_ne_zero4) h,
    Padic.valuation_zpow, Padic.valuation_p, mul_one]
theorem isScaledIntegral_iff_valuation {a : ℤ} : xs2 a x ↔ ∀ i j, x i j ≠ 0 → 0 ≤ a + (x i j).valuation := forall₂_congr fun i j =>
  ⟨fun h n => (pow_mul_mem_padicInt_iff n).1 h, fun h => (em (x i j = 0)).elim (fun z => by simp [z]) fun n => (pow_mul_mem_padicInt_iff n).2 (h n)⟩
theorem scaledIntegral_mono {a b : ℤ} (h : xs2 a x) (k : a ≤ b) : xs2 b x := isScaledIntegral_iff_valuation.2 fun i j n => by have := isScaledIntegral_iff_valuation.1 h i j n; omega
theorem scaledIntegral_zero_iff : xs2 0 x ↔ x ∈ padicIntMatrices l := by rw [xs2, _root_.zpow_zero, one_smul]
theorem isScaledIntegral_smul_zpow_iff {a b : ℤ} : xs2 a ((l : ℚ_[l]) ^ b • x) ↔ xs2 (a + b) x := by rw [xs2, xs2, smul_smul, zpow_add₀ prime_cast_ne_zero4]
theorem isScaledIntegral_mul {a b : ℤ} (h : xs2 a x) (k : xs2 b y) : xs2 (a + b) (x * y) := by
  have := mul_mem h k; rwa [smul_mul_assoc, mul_smul_comm, smul_smul, ← zpow_add₀ prime_cast_ne_zero4] at this
theorem isScaledIntegral_add {a : ℤ} (h : xs2 a x) (k : xs2 a y) : xs2 a (x + y) := by rw [xs2, smul_add]; exact add_mem h k
theorem exists_isScaledIntegral (x : Matrix ι ι ℚ_[l]) : ∃ a : ℕ, xs2 a x := by
  obtain ⟨a, h⟩ := (Set.finite_range fun p : ι × ι => (x p.1 p.2).valuation.natAbs).bddAbove
  exact ⟨a, isScaledIntegral_iff_valuation.2 fun i j _ => by have : (x i j).valuation.natAbs ≤ a := h ⟨(i, j), rfl⟩; omega⟩
theorem exists_minimal_scale (h : x ≠ 0) : ∃ a, xs2 a x ∧ ¬xs2 (a - 1) x := by
  obtain ⟨i, k⟩ := Function.ne_iff.1 h
  obtain ⟨j, k⟩ := Function.ne_iff.1 k
  obtain ⟨a, b, c⟩ := Int.exists_least_of_bdd (P := fun a => xs2 a x) ⟨-(x i j).valuation, fun a z => by
    have := isScaledIntegral_iff_valuation.1 z i j k; omega⟩ ((exists_isScaledIntegral x).elim fun a z => ⟨a, z⟩)
  exact ⟨a, b, fun z => by have := c _ z; omega⟩
theorem isClopen_isScaledIntegral (a : ℤ) : IsClopen {x : Matrix ι ι ℚ_[l] | xs2 a x} := by
  have : {x : Matrix ι ι ℚ_[l] | xs2 a x} = ⋂ i, ⋂ j, (fun x => (l : ℚ_[l]) ^ a * x i j) ⁻¹' Metric.closedBall 0 1 := by
    ext x; simp only [Set.mem_iInter, Set.mem_preimage, mem_closedBall_zero_iff]; rfl
  rw [this]
  exact isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
    (IsUltrametricDist.isClopen_closedBall _ one_ne_zero).preimage (by fun_prop)
theorem det_valuation_lower_bound {a : ℤ} (h : xs2 a x) (n : x.det ≠ 0) : 0 ≤ a * Fintype.card ι + x.det.valuation := by
  rw [← pow_mul_mem_padicInt_iff n, _root_.zpow_mul, _root_.zpow_natCast, ← det_smul, det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => h _ _)
def encodedChartWitness (x : Matrix ι ι ℚ_[l]) : Prop := ∃ s : ℕ, ∀ k, xs2 s (x ^ k)
def cornerValuation (e n : Matrix ι ι ℚ_[l]) : ℤ := (n * e + (1 - e)).det.valuation
variable {A : Subalgebra ℚ_[l] (Matrix ι ι ℚ_[l])} (p : IsPrimitiveCentralIdempotent A e)
section
include p
theorem corner_mul_eq (m : y ∈ A) : x * y * e + (1 - e) = (x * e + (1 - e)) * (y * e + (1 - e)) := by
  linear_combination (norm := noncomm_ring) (x - 1) * p.1.2 y m * e + (x - 1 - x * y + y) * p.2.1
theorem det_corner_ne_zero_of_mul (m : y ∈ A) (h : x * y * e = e) : (x * e + (1 - e)).det ≠ 0 ∧ (y * e + (1 - e)).det ≠ 0 := by
  rw [← mul_ne_zero_iff, ← det_mul, ← corner_mul_eq p m, h]; simp
theorem cornerValuation_mul (m : y ∈ A) (a : (x * e + (1 - e)).det ≠ 0) (b : (y * e + (1 - e)).det ≠ 0) :
    cornerValuation e (x * y) = cornerValuation e x + cornerValuation e y := by rw [cornerValuation, corner_mul_eq p m, det_mul, Padic.valuation_mul a b]; rfl
theorem cornerDegree_add_eq_zero_of_inverse (m : y ∈ A) (h : x * y * e = e) : cornerValuation e x + cornerValuation e y = 0 := by
  rw [← cornerValuation_mul p m (det_corner_ne_zero_of_mul p m h).1 (det_corner_ne_zero_of_mul p m h).2, cornerValuation, h]; simp
theorem cornerDegree_smul_zpow : ∃ d : ℕ, 0 < d ∧ d ≤ Fintype.card ι ∧ e.trace = d ∧ ∀ (a : ℤ), ∀ y ∈ A, (y * e + (1 - e)).det ≠ 0 →
    ((l : ℚ_[l]) ^ a • y * e + (1 - e)).det ≠ 0 ∧ cornerValuation e ((l : ℚ_[l]) ^ a • y) = a * d + cornerValuation e y := by
  obtain ⟨d, d1, d2⟩ := idempotent_trace_det_eq_pow p.2.1
  obtain ⟨c, c0, c1, c2⟩ := idempotent_trace_pos_le_card p.2.1 p.2.2.1
  obtain rfl : c = d := Nat.cast_injective (c2.symm.trans d1)
  refine ⟨c, c0, c1, c2, fun a y m n => ?_⟩
  have z := pow_ne_zero c (zpow_ne_zero a (prime_cast_ne_zero4 (l := l)))
  rw [cornerValuation, ← smul_one_mul _ y, corner_mul_eq p m, det_mul, smul_one_mul, d2, Padic.valuation_mul z n, Padic.valuation_pow,
    Padic.valuation_zpow, Padic.valuation_p, mul_one, mul_comm a]
  exact ⟨mul_ne_zero z n, rfl⟩
theorem cornerDegree_nonneg_of_bounded_powers (m : x ∈ A) (a : (x * e + (1 - e)).det ≠ 0) (h : encodedChartWitness x) : 0 ≤ cornerValuation e x := by
  obtain ⟨s, h⟩ := h
  obtain ⟨t, t1⟩ := exists_isScaledIntegral e
  obtain ⟨u, u1⟩ := exists_isScaledIntegral (1 - e)
  have k : ∀ k, x ^ k * e + (1 - e) = (x * e + (1 - e)) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_succ, corner_mul_eq p m, ih]
  have := det_valuation_lower_bound (a := (s + t + u : ℕ)) (isScaledIntegral_add (scaledIntegral_mono (isScaledIntegral_mul (h ((s + t + u) * Fintype.card ι + 1)) t1) (by omega))
    (scaledIntegral_mono u1 (by omega))) (by rw [k, det_pow]; exact pow_ne_zero _ a)
  rw [k, det_pow, Padic.valuation_pow, ← Nat.cast_mul] at this
  generalize (s + t + u) * Fintype.card ι = j at this
  by_contra! c
  rw [cornerValuation] at c
  push_cast at this; nlinarith
theorem exists_scaled_integral_of_valuation_nonneg {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ_[l]} (d : IsTraceDualBasisPair A.toSubmodule b b') {O : Set (Matrix ι ι ℚ_[l])}
    (o : A.toSubmodule = Submodule.span ℚ_[l] O) (s₀ : ℕ) : ∃ s : ℕ, ∀ n ∈ A, ∀ n' ∈ A, n * n' = 1 →
      (∀ a ∈ O, xs2 s₀ (n * a * n')) →
      0 ≤ cornerValuation e n → xs2 s (n * e) := by
  obtain ⟨S, hS⟩ : ∃ S, S = ({x | xs2 0 x} \ {x | xs2 (-1) x}) ∩ ((A.toSubmodule : Set _) ∩ {x | x * e = x}) := ⟨_, rfl⟩
  have c : IsCompact S := (isCompact_univ_pi fun _ : ι => isCompact_univ_pi fun _ : ι =>
    isCompact_closedBall (0 : ℚ_[l]) 1).of_isClosed_subset (hS ▸ ((isClopen_isScaledIntegral 0).diff (isClopen_isScaledIntegral _)).isClosed.inter
      (A.toSubmodule.closed_of_finiteDimensional.inter (isClosed_eq (by fun_prop) continuous_id)))
    fun x h i _ j _ => mem_closedBall_zero_iff.2 (scaledIntegral_zero_iff.1 (hS ▸ h).1.1 i j)
  obtain ⟨t, ht⟩ := (c.prod c).elim_directed_cover (fun t : ℕ => ⋃ a ∈ O, (fun q => q.1 * a * q.2) ⁻¹' {x | xs2 (-t) x}ᶜ)
    (fun t => isOpen_biUnion fun a _ => (isClopen_isScaledIntegral _).compl.isOpen.preimage (by fun_prop)) (fun q ⟨h, h'⟩ => by
      rw [hS] at h h'
      obtain ⟨a, m, z⟩ : ∃ a ∈ O, q.1 * a * q.2 ≠ 0 := by
        by_contra! z
        refine (p.eq_zero_or_eq_zero_of_mul_sandwich d h.2.1 h.2.2 ((p.1.2 _ h'.2.1).symm.trans h'.2.2) fun a m => Submodule.span_le (p := LinearMap.ker
          (LinearMap.mulRight _ q.2 ∘ₗ LinearMap.mulLeft _ q.1)).2 z (o.le m)).elim (fun k => h.1.2 ?_) fun k => h'.1.2 ?_ <;>
          simp [k, xs2]
      obtain ⟨t, -, k⟩ := exists_minimal_scale z
      exact Set.mem_iUnion.2 ⟨(t - 1).natAbs, Set.mem_biUnion m fun u => k (scaledIntegral_mono u (by omega))⟩)
    (Monotone.directed_le fun s t h => Set.iUnion₂_mono fun a _ q k u => k (scaledIntegral_mono u (by omega)))
  obtain ⟨s, s1⟩ := exists_isScaledIntegral e
  obtain ⟨u, u1⟩ := exists_isScaledIntegral (1 - e)
  obtain ⟨r, hrMem, -, -, r1⟩ := cornerDegree_smul_zpow p
  have k : ∀ n ∈ A, ∀ n', n' * n = 1 → ∃ a : ℤ, (l : ℚ_[l]) ^ a • n * e ∈ S := fun n m n' h => by
    obtain ⟨a, a1, a2⟩ := exists_minimal_scale (x := n * e) fun z => p.2.2.1 (by rw [← one_mul e, ← h, mul_assoc, z, mul_zero])
    refine ⟨a, hS ▸ ⟨?_, A.mul_mem (A.smul_mem m _) p.1.1, (mul_assoc _ _ _).trans (congrArg _ p.2.1)⟩⟩
    rw [smul_mul_assoc]
    exact ⟨scaledIntegral_zero_iff.2 a1, fun z => a2 (by simpa only [neg_add_eq_sub] using isScaledIntegral_smul_zpow_iff.1 z)⟩
  refine ⟨t + (s₀ + s) + u * Fintype.card ι, fun n m n' m' h i v => ?_⟩
  obtain ⟨a, a1⟩ := k n m n' (mul_eq_one_comm.1 h)
  obtain ⟨a', a2⟩ := k n' m' n h
  obtain ⟨w, hWidthBound, hwMem⟩ := Set.mem_iUnion₂.1 (ht (Set.mk_mem_prod a1 a2))
  rw [hS] at a1 a2
  have h' : n * n' * e = e := by rw [h, one_mul]
  have f := det_valuation_lower_bound (isScaledIntegral_add (scaledIntegral_mono a2.1.1 (by omega)) u1) (r1 a' n' m' (det_corner_ne_zero_of_mul p m' h').2).1
  rw [← cornerValuation, (r1 a' n' m' (det_corner_ne_zero_of_mul p m' h').2).2] at f
  have g := cornerDegree_add_eq_zero_of_inverse p m' h'
  have : a + a' - t < s₀ + s := by_contra fun z => hwMem (by
    have : (l : ℚ_[l]) ^ a • n * e * w * ((l : ℚ_[l]) ^ a' • n' * e) = (l : ℚ_[l]) ^ a' • (l : ℚ_[l]) ^ a • (n * w * n' * e) := by
      simp only [smul_mul_assoc, mul_smul_comm]
      rw [mul_assoc n e, ← p.1.2 w (o.ge (Submodule.subset_span hWidthBound)), p.1.2 n' m', mul_assoc (n * w), p.1.2 n' m']
      simp only [mul_assoc, ← mul_assoc e e, p.2.1]
    change xs2 _ (_ * w * _)
    rw [this, isScaledIntegral_smul_zpow_iff, isScaledIntegral_smul_zpow_iff]
    exact scaledIntegral_mono (isScaledIntegral_mul (i w hWidthBound) s1) (by omega))
  have q := a1.1.1
  rw [smul_mul_assoc] at q
  refine scaledIntegral_mono (isScaledIntegral_smul_zpow_iff.1 q) ?_
  have : -(u * Fintype.card ι : ℤ) ≤ a' := by_contra fun z => by
    have : (0 : ℤ) ≤ u * Fintype.card ι := by positivity
    nlinarith [mul_nonneg (show 0 ≤ -a' by linarith) (show (0 : ℤ) ≤ r - 1 by omega)]
  push_cast; omega
end

end PureShimura2.HasPermutationExpansion
