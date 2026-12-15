/- Reading edition
Uses finite spans of shifted powers to bound algebraic relations for power series and
their derivatives and derives a vanishing criterion from divisibility by powers of X.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Polynomial ArithmeticCore.V.Vojta
open scoped Pointwise

variable {L : Type} [Field L]

private noncomputable instance : DecidableEq (PowerSeries L) := Classical.decEq _

private def HasBoundedRelation2 (n : ℕ) (f : PowerSeries L) : Prop :=
  ∃ W : L[X][X], W ≠ 0 ∧ DegreeLe2 W n ∧ W.eval₂ Polynomial.coeToPowerSeries.ringHom f = 0

private lemma HasBoundedRelation2.mono {n n' : ℕ} {f : PowerSeries L} (h : HasBoundedRelation2 n f) (hn : n ≤ n') :
    HasBoundedRelation2 n' f := by
  obtain ⟨W, hW, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨W, hW, ⟨h1.trans hn, fun i => (h2 i).trans hn⟩, h3⟩

private def shiftedSpan (T : Finset (PowerSeries L)) (D : ℕ) : Submodule L (PowerSeries L) :=
  Submodule.span L ((Finset.image (fun p : ℕ × PowerSeries L => PowerSeries.X ^ p.1 * p.2)
    (Finset.range (D + 1) ×ˢ T) : Finset (PowerSeries L)) : Set (PowerSeries L))

private lemma X_pow_mul_mem_tensor_span {T : Finset (PowerSeries L)} {D D' : ℕ} (i : ℕ) (hD : D + i ≤ D')
    {y : PowerSeries L} (hy : y ∈ shiftedSpan T D) : PowerSeries.X ^ i * y ∈ shiftedSpan T D' := by
  unfold shiftedSpan at *
  induction hy using Submodule.span_induction with
  | mem z hz =>
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range] at hz
    obtain ⟨⟨k, t⟩, ⟨hk, ht⟩, rfl⟩ := hz
    apply Submodule.subset_span
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
      Finset.mem_range]
    exact ⟨(i + k, t), ⟨by omega, ht⟩, by simp [pow_add, mul_assoc]⟩
  | zero => simp
  | add a b _ _ ha hb => simpa only [mul_add] using add_mem ha hb
  | smul a b _ hb => simpa only [mul_smul_comm] using Submodule.smul_mem _ a hb

private lemma bounded_relation_of_powers_in_span {T : Finset (PowerSeries L)} {D : ℕ} {δ x : PowerSeries L}
    (hδ : δ ≠ 0) (h : ∀ j ≤ T.card, δ * x ^ j ∈ shiftedSpan T D) :
    HasBoundedRelation2 (T.card * D + T.card) x := by
  set M := T.card
  set N := M * D
  set v : Fin (N + 1) × Fin (M + 1) → PowerSeries L :=
    fun p => δ * (PowerSeries.X ^ (p.1 : ℕ) * x ^ (p.2 : ℕ))
  have hmem (p : Fin (N + 1) × Fin (M + 1)) : v p ∈ shiftedSpan T (N + D) := by
    have := p.1.2
    simpa only [v, mul_left_comm] using X_pow_mul_mem_tensor_span (D' := N + D) (p.1 : ℕ) (by omega)
      (h p.2 (Nat.lt_succ_iff.mp p.2.2))
  have hNotLinearIndependent : ¬ LinearIndependent L v := by
    intro hli
    have : FiniteDimensional L (shiftedSpan T (N + D)) := by
      unfold shiftedSpan
      exact FiniteDimensional.span_finset L _
    have hc := (LinearIndependent.of_comp (shiftedSpan T (N + D)).subtype
      (v := fun p => (⟨v p, hmem p⟩ : shiftedSpan T (N + D))) hli).fintype_card_le_finrank
    have hr : Module.finrank L (shiftedSpan T (N + D)) ≤ (N + D + 1) * M :=
      (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp [M]))
    simp only [Fintype.card_prod, Fintype.card_fin] at hc
    have : (N + D + 1) * M < (N + 1) * (M + 1) := by
      simp only [N]
      nlinarith
    omega
  obtain ⟨c, hc, p₀, hp₀⟩ := Fintype.not_linearIndependent_iff.mp hNotLinearIndependent
  refine ⟨∑ p, C (C (c p) * X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ), fun hW => hp₀ ?_, ⟨?_, fun j => ?_⟩, ?_⟩
  · have h0 := congrArg (fun W : L[X][X] => (W.coeff (p₀.2 : ℕ)).coeff (p₀.1 : ℕ)) hW
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at h0
    rw [Finset.sum_eq_single p₀ (fun p _ hp => ?_) (by simp)] at h0
    · simpa using h0
    split_ifs with h2
    · rw [coeff_C_mul_X_pow, ite_eq_right_iff]
      exact fun h1 => absurd (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)) hp
    · exact coeff_zero _
  · refine natDegree_sum_le_of_forall_le _ _ fun p _ => (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_X_pow]
    exact (Nat.lt_succ_iff.mp p.2.2).trans (Nat.le_add_left _ _)
  · rw [finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_X_pow]
      exact (Nat.lt_succ_iff.mp p.1.2).trans (Nat.le_add_right _ _)
    · simp
  · have hsum : δ * ∑ p, c p • (PowerSeries.X ^ (p.1 : ℕ) * x ^ (p.2 : ℕ)) = 0 := by
      rw [Finset.mul_sum]
      simpa only [v, mul_smul_comm] using hc
    rw [← (mul_eq_zero.mp hsum).resolve_left hδ, eval₂_finsetSum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, coeToPowerSeries.ringHom_apply]
    simp only [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      PowerSeries.smul_eq_C_mul, mul_assoc]

private lemma mul_mem_tensor_span {T T' : Finset (PowerSeries L)} {D D' : ℕ} {y z : PowerSeries L}
    (hy : y ∈ shiftedSpan T D) (hz : z ∈ shiftedSpan T' D') : y * z ∈ shiftedSpan (T * T') (D + D') := by
  have hyz : y * z ∈ shiftedSpan T D * shiftedSpan T' D' := Submodule.mul_mem_mul hy hz
  unfold shiftedSpan at hyz ⊢
  rw [Submodule.span_mul_span] at hyz
  refine Submodule.span_mono ?_ hyz
  rintro _ ⟨a, ha, b, hb, rfl⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
    Finset.mem_range] at ha hb ⊢
  obtain ⟨⟨i, t⟩, ⟨hi, ht⟩, rfl⟩ := ha
  obtain ⟨⟨j, t'⟩, ⟨hj, ht'⟩, rfl⟩ := hb
  refine ⟨⟨i + j, t * t'⟩, ⟨by omega, Finset.mul_mem_mul ht ht'⟩, ?_⟩
  simp only
  ring

private lemma polynomial_mul_mem_tensor_span {T : Finset (PowerSeries L)} {D : ℕ} {p : L[X]} {t : PowerSeries L}
    (hp : p.natDegree ≤ D) (ht : t ∈ T) : (p : PowerSeries L) * t ∈ shiftedSpan T D := by
  rw [p.as_sum_range' (D + 1) (by omega)]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hmem : PowerSeries.X ^ i * t ∈ shiftedSpan T D :=
    Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨i, t⟩,
      Finset.mem_product.mpr ⟨hi, ht⟩, rfl⟩))
  have heq : ((C (p.coeff i) * X ^ i : L[X]) : PowerSeries L) * t =
      p.coeff i • (PowerSeries.X ^ i * t) := by
    rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
      PowerSeries.smul_eq_C_mul]
    ring
  rw [Polynomial.coeToPowerSeries.ringHom_apply, ← Polynomial.C_mul_X_pow_eq_monomial, heq]
  exact Submodule.smul_mem _ _ hmem
private lemma reduce_powers_in_filtration {K : Type} [CommRing K] [Algebra L K] (F : ℕ → Submodule L K)
    (hOneMem14 : (1 : K) ∈ F 0) (hmul : ∀ i j x y, x ∈ F i → y ∈ F j → x * y ∈ F (i + j))
    {v y : K} {d : ℕ} (hd : 0 < d) (c : ℕ → K) (hWitness : v ∈ F 1) (hc : ∀ r, c r ∈ F 1)
    (hrel : v * y ^ d = ∑ r ∈ Finset.range d, c r * y ^ r) :
    ∀ J m, m ≤ J → ∃ c' : ℕ → K, (∀ r, c' r ∈ F J) ∧
      v ^ J * y ^ m = ∑ r ∈ Finset.range d, c' r * y ^ r := by
  have hPowMem : ∀ k, v ^ k ∈ F k := fun k => by
    induction k with
    | zero => simpa using hOneMem14
    | succ k ih => rw [pow_succ]; exact hmul k 1 _ _ ih hWitness
  have hPowReduction : ∀ J m, m < d → ∃ c' : ℕ → K, (∀ r, c' r ∈ F J) ∧
      v ^ J * y ^ m = ∑ r ∈ Finset.range d, c' r * y ^ r := fun J m hmLtD =>
    ⟨fun r => if r = m then v ^ J else 0, fun r => by
      dsimp only; split_ifs; exacts [hPowMem J, zero_mem _],
      by simp [ite_mul, Finset.sum_ite_eq', hmLtD]⟩
  intro J
  induction J with
  | zero => exact fun m hm => hPowReduction 0 m (by omega)
  | succ J ih =>
    intro m hm
    by_cases hmLtD : m < d
    · exact hPowReduction _ m hmLtD
    obtain ⟨k, rfl⟩ : ∃ k, m = k + d := ⟨m - d, by omega⟩
    choose C hC hE using fun r => ih (k + min r (d - 1)) (by omega)
    refine ⟨fun s => ∑ r ∈ Finset.range d, c r * C r s,
      fun s => Submodule.sum_mem _ fun r _ => ?_, ?_⟩
    · rw [add_comm J 1]
      exact hmul 1 J _ _ (hc r) (hC r s)
    calc v ^ (J + 1) * y ^ (k + d)
        = ∑ r ∈ Finset.range d, c r * (v ^ J * y ^ (k + min r (d - 1))) := by
          rw [show v ^ (J + 1) * y ^ (k + d) = v ^ J * y ^ k * (v * y ^ d) by ring, hrel,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr => ?_
          have := Finset.mem_range.1 hr
          rw [min_eq_left (by omega), pow_add]
          ring
      _ = _ := by
          simp_rw [hE, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          simp_rw [mul_assoc]

private def powerSetUpTo (a : PowerSeries L) (g : ℕ) : Finset (PowerSeries L) :=
  (Finset.range (g + 1)).image (a ^ ·)

private lemma exists_denominator_for_powers {g : ℕ} {a : PowerSeries L} (h : HasBoundedRelation2 g a) :
    ∃ ℓ : L[X], ℓ ≠ 0 ∧ ∀ e m, m ≤ e →
      (ℓ : PowerSeries L) ^ e * a ^ m ∈ shiftedSpan (powerSetUpTo a g) (g * e) := by
  obtain ⟨W, hW, ⟨hd, hc⟩, hWRelation⟩ := h
  have hWDegPos : 0 < W.natDegree := Nat.pos_of_ne_zero fun h0 => hW <| by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval₂_C,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_eq_zero_iff] at hWRelation
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hWRelation, map_zero]
  have hz : ∀ {T : Finset (PowerSeries L)} {t}, t ∈ T → t ∈ shiftedSpan T 0 := fun ht =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨(0, _), Finset.mem_product.2 ⟨by simp, ht⟩, by simp⟩))
  have hOneMem14 : (1 : PowerSeries L) ∈ shiftedSpan {1} (g * 0) := by
    simpa using hz (Finset.mem_singleton_self (1 : PowerSeries L))
  have hmul : ∀ i j (x y : PowerSeries L), x ∈ shiftedSpan {1} (g * i) → y ∈ shiftedSpan {1} (g * j) →
      x * y ∈ shiftedSpan {1} (g * (i + j)) := fun i j x y hx hy => by
    simpa [mul_add] using mul_mem_tensor_span hx hy
  have hcoe : ∀ p : L[X], p.natDegree ≤ g → (p : PowerSeries L) ∈ shiftedSpan {1} (g * 1) :=
    fun p hp => by simpa using polynomial_mul_mem_tensor_span hp (Finset.mem_singleton_self (1 : PowerSeries L))
  have hrel : (W.leadingCoeff : PowerSeries L) * a ^ W.natDegree =
      ∑ r ∈ Finset.range W.natDegree, (-(W.coeff r : PowerSeries L)) * a ^ r := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hWRelation
    simp only [Polynomial.coeToPowerSeries.ringHom_apply] at hWRelation
    simp only [neg_mul, Finset.sum_neg_distrib, Polynomial.leadingCoeff]
    linear_combination hWRelation
  refine ⟨W.leadingCoeff, leadingCoeff_ne_zero.mpr hW, fun e m hm => ?_⟩
  obtain ⟨c', hc', heq⟩ := reduce_powers_in_filtration (fun i => shiftedSpan {1} (g * i)) hOneMem14 hmul hWDegPos
    (fun r => -(W.coeff r : PowerSeries L)) (hcoe _ (hc _)) (fun r => neg_mem (hcoe _ (hc r)))
    hrel e m hm
  rw [heq]
  refine Submodule.sum_mem _ fun r hr => ?_
  have hr' : a ^ r ∈ powerSetUpTo a g := Finset.mem_image.mpr
    ⟨r, Finset.mem_range.mpr (by have := Finset.mem_range.1 hr; omega), rfl⟩
  have h1 := mul_mem_tensor_span (hc' r) (hz hr')
  rwa [add_zero, Finset.singleton_mul, one_smul] at h1
private def eliminationBound2 (n g e : ℕ) : ℕ :=
  ((g + 1) ^ n * (e + 1)) ^ 2 * (n * g * e) + (g + 1) ^ n * (e + 1)

private lemma prod_mem_tensor_span {ι : Type} (s : Finset ι) (T : ι → Finset (PowerSeries L)) (D : ι → ℕ)
    (y : ι → PowerSeries L) (h : ∀ k ∈ s, y k ∈ shiftedSpan (T k) (D k)) :
    ∏ k ∈ s, y k ∈ shiftedSpan (∏ k ∈ s, T k) (∑ k ∈ s, D k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2 ⟨(0, 1), by simp, by simp⟩))
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, Finset.sum_insert hk]
    exact mul_mem_tensor_span (h k (Finset.mem_insert_self k s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma card_prod_finsets_le {ι : Type} (s : Finset ι) (T : ι → Finset (PowerSeries L)) :
    (∏ k ∈ s, T k).card ≤ ∏ k ∈ s, (T k).card :=
  Finset.le_prod_of_submultiplicative Finset.card Finset.card_one.le (fun _ _ => Finset.card_mul_le)
    s T

private def boundedEvalSpan {n : ℕ} (a : Fin n → PowerSeries L) (E : ℕ) : Submodule L (PowerSeries L) :=
  (MvPolynomial.restrictTotalDegree (Fin n) L E).map (MvPolynomial.aeval a).toLinearMap

private lemma mem_bounded_eval_span_iff {n : ℕ} {a : Fin n → PowerSeries L} {E : ℕ} {x : PowerSeries L} :
    x ∈ boundedEvalSpan a E ↔
      ∃ Q, MvPolynomial.totalDegree (R := L) Q ≤ E ∧ MvPolynomial.aeval a Q = x := by
  simp only [boundedEvalSpan, Submodule.mem_map, MvPolynomial.mem_restrictTotalDegree]
  rfl

private lemma denominator_mul_aeval_mem_span {n g : ℕ} (a : Fin n → PowerSeries L) (ℓ : Fin n → L[X])
    (hℓ : ∀ k e m, m ≤ e → (ℓ k : PowerSeries L) ^ e * a k ^ m ∈ shiftedSpan (powerSetUpTo (a k) g) (g * e))
    (E : ℕ) (Q : MvPolynomial (Fin n) L) (hQ : Q.totalDegree ≤ E) :
    (∏ k, (ℓ k : PowerSeries L) ^ E) * MvPolynomial.aeval a Q ∈
      shiftedSpan (∏ k, powerSetUpTo (a k) g) (n * (g * E)) := by
  rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    mul_left_comm (∏ k, (ℓ k : PowerSeries L) ^ E), ← Finset.prod_mul_distrib, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
    prod_mem_tensor_span Finset.univ (fun k => powerSetUpTo (a k) g) (fun _ => g * E) _ fun k _ =>
      hℓ k E (s k) ((MvPolynomial.monomial_le_degreeOf k hs).trans
        ((MvPolynomial.degreeOf_le_totalDegree Q k).trans hQ))

private lemma bounded_relation_of_algebraic_coeffs {n g e : ℕ} (a : Fin n → PowerSeries L)
    (ha : ∀ i, HasBoundedRelation2 g (a i)) (W : Polynomial (MvPolynomial (Fin n) L)) (f : PowerSeries L)
    (hDegLe102 : W.natDegree ≤ e) (hCoeffDegLe4 : ∀ j, (W.coeff j).totalDegree ≤ e)
    (hNonzero : W.map (MvPolynomial.aeval (R := L) a).toRingHom ≠ 0)
    (hf : W.eval₂ (MvPolynomial.aeval (R := L) a).toRingHom f = 0) :
    HasBoundedRelation2 (eliminationBound2 n g e) f := by
  set V := W.map (MvPolynomial.aeval (R := L) a).toRingHom with hV
  have hVEvalZero : V.eval f = 0 := by rw [hV, Polynomial.eval_map]; exact hf
  have hVDegLe : V.natDegree ≤ e := Polynomial.natDegree_map_le.trans hDegLe102
  have hWitness : V.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hNonzero
  have hd : 0 < V.natDegree := Nat.pos_of_ne_zero fun h0 => hWitness (by
    rwa [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval_C, ← h0] at hVEvalZero)
  have hrel : V.leadingCoeff * f ^ V.natDegree =
      ∑ r ∈ Finset.range V.natDegree, (-V.coeff r) * f ^ r := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ] at hVEvalZero
    simp only [neg_mul, Finset.sum_neg_distrib, Polynomial.leadingCoeff]
    linear_combination hVEvalZero
  have hcoeff : ∀ r, V.coeff r ∈ boundedEvalSpan a (e * 1) := fun r =>
    mem_bounded_eval_span_iff.2 ⟨W.coeff r, by simpa using hCoeffDegLe4 r, by rw [hV, Polynomial.coeff_map]; rfl⟩
  have hmul : ∀ i j x y, x ∈ boundedEvalSpan a (e * i) → y ∈ boundedEvalSpan a (e * j) →
      x * y ∈ boundedEvalSpan a (e * (i + j)) := by
    intro i j x y hx hy
    obtain ⟨⟨P, hP, rfl⟩, ⟨Q, hQ, rfl⟩⟩ := And.intro (mem_bounded_eval_span_iff.1 hx) (mem_bounded_eval_span_iff.1 hy)
    exact mem_bounded_eval_span_iff.2 ⟨P * Q, (P.totalDegree_mul Q).trans (by linarith), map_mul ..⟩
  have red := reduce_powers_in_filtration (fun J => boundedEvalSpan a (e * J)) (mem_bounded_eval_span_iff.2 ⟨1, by simp, map_one _⟩)
    hmul hd (fun r => -V.coeff r) (hcoeff _) (fun r => neg_mem (hcoeff r)) hrel
  choose ℓ hEllNonneg hℓ using fun k => exists_denominator_for_powers (ha k)
  set T := (∏ k, powerSetUpTo (a k) g) * powerSetUpTo f e
  set M := T.card
  have hδ : (∏ k, (ℓ k : PowerSeries L) ^ (e * M)) * V.leadingCoeff ^ M ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _
      (by rw [Ne, Polynomial.coe_eq_zero_iff]; exact hEllNonneg k)) (pow_ne_zero _ hWitness)
  have key : ∀ j ≤ M, (∏ k, (ℓ k : PowerSeries L) ^ (e * M)) * V.leadingCoeff ^ M * f ^ j ∈
      shiftedSpan T (n * (g * (e * M))) := fun j hj => by
    obtain ⟨c', hc', hReductionEq⟩ := red M j hj
    rw [mul_assoc, Polynomial.leadingCoeff, hReductionEq, Finset.mul_sum]
    refine Submodule.sum_mem _ fun r hr => ?_
    obtain ⟨Q, hQ, hCoeffRepr⟩ := mem_bounded_eval_span_iff.1 (hc' r)
    have h1 := hCoeffRepr ▸ denominator_mul_aeval_mem_span a ℓ hℓ (e * M) Q hQ
    have h2 : f ^ r ∈ shiftedSpan (powerSetUpTo f e) 0 := Submodule.subset_span <| Finset.mem_coe.2 <|
      Finset.mem_image.2 ⟨(0, f ^ r), Finset.mem_product.2 ⟨by simp, Finset.mem_image_of_mem _
        (Finset.mem_range.2 (by have := Finset.mem_range.1 hr; omega))⟩, by simp⟩
    simpa only [mul_assoc, Nat.add_zero] using mul_mem_tensor_span h1 h2
  refine (bounded_relation_of_powers_in_span hδ key).mono ?_
  have hc : ∀ (b : PowerSeries L) m, (powerSetUpTo b m).card ≤ m + 1 :=
    fun b m => Finset.card_image_le.trans (Finset.card_range _).le
  have hMCardBound : M ≤ (g + 1) ^ n * (e + 1) := Finset.card_mul_le.trans (Nat.mul_le_mul
    ((card_prod_finsets_le _ _).trans ((Finset.prod_le_pow_card _ _ _ fun k _ => hc _ _).trans (by simp)))
    (hc f e))
  rw [show M * (n * (g * (e * M))) = M ^ 2 * (n * g * e) by ring, eliminationBound2]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hMCardBound 2)) hMCardBound
private lemma polynomial_eq_zero_of_X_pow_dvd {g : ℕ} {p : L[X]} (hp : p.natDegree ≤ g)
    (hX : PowerSeries.X ^ (g + 1) ∣ (p : PowerSeries L)) : p = 0 := by
  rw [PowerSeries.X_pow_dvd_iff] at hX
  ext i
  by_cases hi : i < g + 1
  · simpa [coeff_coe] using hX i hi
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).trans (coeff_zero i).symm

private lemma eq_zero_of_X_pow_dvd {g : ℕ} {f : PowerSeries L} (h : HasBoundedRelation2 g f)
    (hX : PowerSeries.X ^ (g + 1) ∣ f) : f = 0 := by
  obtain ⟨W, hW, ⟨-, hc⟩, hf⟩ := h
  by_contra hNeZero94
  obtain ⟨Q, hQ⟩ : X ^ W.natTrailingDegree ∣ W :=
    X_pow_dvd_iff.2 fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have hConstEqTrailingCoeff : Q.coeff 0 = W.coeff W.natTrailingDegree := by
    rw [← coeff_X_pow_mul Q W.natTrailingDegree 0, zero_add, ← hQ]
  have hk : W.coeff W.natTrailingDegree ≠ 0 := mt trailingCoeff_eq_zero.1 hW
  rw [hQ, eval₂_mul, eval₂_X_pow] at hf
  have hQf := (mul_eq_zero.1 hf).resolve_left (pow_ne_zero _ hNeZero94)
  rw [← divX_mul_X_add Q, eval₂_add, eval₂_mul, eval₂_X, eval₂_C,
    coeToPowerSeries.ringHom_apply] at hQf
  exact hk (hConstEqTrailingCoeff ▸ polynomial_eq_zero_of_X_pow_dvd (hConstEqTrailingCoeff ▸ hc _) (by
    rw [eq_neg_of_add_eq_zero_right hQf]; exact (hX.mul_left _).neg_right))

private def toBivariate2 (W : L[X][X]) : MvPolynomial (Fin 2) L :=
  W.eval₂ (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private lemma aeval_to_bivariate (W : L[X][X]) (f : PowerSeries L) :
    MvPolynomial.aeval ![PowerSeries.X, f] (toBivariate2 W) = W.eval₂ coeToPowerSeries.ringHom f := by
  have h := hom_eval₂ W (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.aeval (R := L) ![PowerSeries.X, f]).toRingHom (MvPolynomial.X 1)
  have hφ : (MvPolynomial.aeval (R := L) ![PowerSeries.X, f]).toRingHom.comp
      (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) = coeToPowerSeries.ringHom := by
    ext c <;> simp [coeToPowerSeries.ringHom_apply, coe_C, coe_X]
  rw [hφ] at h
  simpa [toBivariate2] using h

private lemma total_degree_to_bivariate_le {W : L[X][X]} {n₁ n₂ : ℕ} (hd : W.natDegree ≤ n₁)
    (hc : ∀ j, (W.coeff j).natDegree ≤ n₂) : (toBivariate2 W).totalDegree ≤ n₂ + n₁ := by
  have hτ : ∀ p : L[X], p.natDegree ≤ n₂ →
      (eval₂RingHom (MvPolynomial.C (σ := Fin 2)) (MvPolynomial.X 0) p).totalDegree ≤ n₂ := by
    intro p hp
    rw [coe_eval₂RingHom, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hp)]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add]
    exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [toBivariate2, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd)]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.add_le_add (hτ _ (hc j)) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))

private lemma derivative_eval_power_series (W : L[X][X]) (f : PowerSeries L) {N : ℕ}
    (hN : W.natDegree ≤ N + 1) :
    PowerSeries.derivative (W.eval₂ coeToPowerSeries.ringHom f) =
      (∑ j ∈ Finset.range (N + 2), C (derivative (W.coeff j)) * X ^ j).eval₂
        coeToPowerSeries.ringHom f +
      (derivative W).eval₂ coeToPowerSeries.ringHom f * PowerSeries.derivative f := by
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hN), eval₂_eq_sum_range' _
    ((natDegree_derivative_le W).trans_lt (by omega : W.natDegree - 1 < N + 1)), eval₂_finsetSum,
    map_sum]
  simp only [eval₂_mul, eval₂_C, eval₂_X_pow, Derivation.leibniz, Derivation.leibniz_pow,
    coeToPowerSeries.ringHom_apply, PowerSeries.derivative_coe, coeff_derivative, smul_eq_mul,
    nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_mul]
  rw [add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ((j : L[X]) : PowerSeries L) = j := map_natCast (coeToPowerSeries.ringHom (R := L)) j
    push_cast
    rw [hj]
    ring

private lemma bounded_relation_X : HasBoundedRelation2 1 (PowerSeries.X : PowerSeries L) := by
  refine ⟨X - C X, X_sub_C_ne_zero _, ⟨?_, fun j => ?_⟩, ?_⟩
  · rw [natDegree_X_sub_C]
  · rw [coeff_sub, coeff_X, coeff_C]
    split_ifs <;> refine (natDegree_sub_le _ _).trans ?_ <;> simp
  · simp [coeToPowerSeries.ringHom_apply, coe_X]

variable [CharZero L]

private lemma bounded_relation_derivative {g : ℕ} {f : PowerSeries L} (h : HasBoundedRelation2 g f) :
    HasBoundedRelation2 (eliminationBound2 2 (g + 1) (2 * g + 1)) (PowerSeries.derivative f) := by
  classical
  have hex : ∃ k, ∃ W : L[X][X], W ≠ 0 ∧ DegreeLe2 W g ∧
      W.eval₂ coeToPowerSeries.ringHom f = 0 ∧ W.natDegree = k := by
    obtain ⟨W, h1, h2, h3⟩ := h; exact ⟨_, W, h1, h2, h3, rfl⟩
  obtain ⟨W, hWNeZero, hDegLe102, hWAux, hRadical⟩ := Nat.find_spec hex
  have hWDegNeZero : W.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, eval₂_C, coeToPowerSeries.ringHom_apply,
      coe_eq_zero_iff] at hWAux
    exact hWNeZero (by rw [eq_C_of_natDegree_eq_zero h0, hWAux, map_zero])
  have hDerivDegree : DegreeLe2 (derivative W) g := by
    refine ⟨(natDegree_derivative_le W).trans ((Nat.sub_le _ _).trans hDegLe102.1), fun j => ?_⟩
    rw [coeff_derivative]
    refine natDegree_mul_le.trans ?_
    rw [← Nat.cast_succ, natDegree_natCast, add_zero]
    exact hDegLe102.2 _
  have hDerivSeriesNe : (derivative W).eval₂ coeToPowerSeries.ringHom f ≠ 0 := fun h0 => by
    have := Nat.find_min' hex ⟨_, derivative_ne_zero.2 hWDegNeZero, hDerivDegree, h0, rfl⟩
    exact absurd (hRadical ▸ this) (not_le.2 (natDegree_derivative_lt hWDegNeZero))
  have hIdLeG := derivative_eval_power_series W f (N := g) (hDegLe102.1.trans (Nat.le_succ g))
  rw [hWAux, map_zero] at hIdLeG
  set coeffDerivative : L[X][X] := ∑ j ∈ Finset.range (g + 2), C (derivative (W.coeff j)) * X ^ j with hWAux2
  have hPolyDegree3 : coeffDerivative.natDegree ≤ g + 1 := natDegree_sum_le_of_forall_le _ _ fun j hj =>
    (natDegree_C_mul_le _ _).trans
      ((natDegree_X_pow_le j).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))
  have hCoeffDegree4 : ∀ j, (coeffDerivative.coeff j).natDegree ≤ g := fun j => by
    rw [hWAux2, finsetSum_coeff]
    simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq]
    split_ifs
    · exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hDegLe102.2 j))
    · simp
  refine bounded_relation_of_algebraic_coeffs ![PowerSeries.X, f] ?_
    (C (toBivariate2 (derivative W)) * X + C (toBivariate2 coeffDerivative)) _ ?_ ?_ ?_ ?_
  · exact Fin.forall_fin_two.2 ⟨bounded_relation_X.mono (by omega), h.mono (by omega)⟩
  · exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
      (natDegree_X_le.trans (by omega))) (by rw [natDegree_C]; omega))
  · intro j
    have h1 := total_degree_to_bivariate_le hDerivDegree.1 hDerivDegree.2
    have h2 := total_degree_to_bivariate_le hPolyDegree3 hCoeffDegree4
    rw [coeff_add, coeff_C_mul_X, coeff_C]
    split_ifs <;> simp <;> omega
  · intro h0
    have h1 := congrArg (fun p => coeff p 1) h0
    simp only [coeff_map, coeff_add, coeff_C_mul_X, coeff_C, ite_true, one_ne_zero, ite_false,
      add_zero, coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h1
    exact hDerivSeriesNe (by rw [← aeval_to_bivariate]; exact h1)
  · simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      aeval_to_bivariate]
    rw [hIdLeG]
    ring
omit [CharZero L] in
private lemma self_pow_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ^ b ≤ G b :=
  ((Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
    (hG.2 b)

omit [CharZero L] in
private lemma le_lift_of_le_pow {G G' : ℕ → ℕ} (hG : Lift G G') {g B : ℕ} (hx : 4 ≤ G g)
    (hB : B ≤ G g ^ 18) : B ≤ G' g := by
  have hy : G g ^ 6 ≤ G (G g) := ((Nat.pow_le_pow_right (by omega) (by omega)).trans
    (Nat.pow_le_pow_left (Nat.le_add_right _ 2) _)).trans (hG.1.2 (G g))
  have hFourLeIterate : 4 ≤ G (G g) := le_trans (by nlinarith [Nat.pow_le_pow_left hx 6]) hy
  have hIdLeG : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.1.2 b))
  calc B ≤ (G g ^ 6) ^ 3 := by rw [← pow_mul]; exact hB
    _ ≤ G (G g) ^ 3 := Nat.pow_le_pow_left hy 3
    _ ≤ G (G g) ^ G (G g) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[3] g := self_pow_le_growth      hG.1 _
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le hIdLeG (by norm_num) g
    _ ≤ G' g := hG.2 g

omit [CharZero L] in
private lemma elimination_estimate_le_pow {x P N : ℕ} (hx : 2 ≤ x) (hP : P ≤ x ^ 4) (hN : N ≤ x ^ 4) :
    P ^ 2 * N + P ≤ x ^ 18 :=
  calc P ^ 2 * N + P ≤ (x ^ 4) ^ 2 * x ^ 4 + x ^ 12 :=
        add_le_add (by gcongr) (hP.trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
    _ = 2 * x ^ 12 := by ring
    _ ≤ x * x ^ 12 := Nat.mul_le_mul_right _ hx
    _ = x ^ 13 := by ring
    _ ≤ x ^ 18 := Nat.pow_le_pow_right (by omega) (by norm_num)

omit [CharZero L] in
private lemma elimination_bounds_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') {n g : ℕ} (hn : n ≤ g) :
    eliminationBound2 n g g ≤ G' g ∧ eliminationBound2 2 (g + 1) (2 * g + 1) ≤ G' g := by
  have hk : (g + 2) ^ (g + 2) ≤ G g := hG.1.2 g
  have hgx : g + 2 ≤ G g := (Nat.le_self_pow (by omega) _).trans hk
  have h4 : 4 ≤ (g + 2) ^ 2 := by nlinarith
  have hx : 4 ≤ G g := h4.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans hk)
  have hsq : G g ≤ G g ^ 2 := Nat.le_self_pow (by omega) _
  refine ⟨le_lift_of_le_pow hG hx (elimination_estimate_le_pow (by omega) ?_ ?_),
    le_lift_of_le_pow hG hx (elimination_estimate_le_pow (by omega) ?_ ?_)⟩
  · calc (g + 1) ^ n * (g + 1) = (g + 1) ^ (n + 1) := by ring
      _ ≤ (g + 2) ^ (g + 2) := (Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G g ^ 4 := hk.trans (Nat.le_self_pow (by omega) _)
  · calc n * g * g ≤ G g * G g * G g := by gcongr <;> omega
      _ = G g ^ 3 := by ring
      _ ≤ G g ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  · calc (g + 1 + 1) ^ 2 * (2 * g + 1 + 1) ≤ G g ^ 2 * (G g * G g) := by gcongr; nlinarith
      _ = G g ^ 4 := by ring
  · calc 2 * (g + 1) * (2 * g + 1) ≤ G g * G g * (G g * G g) := by gcongr <;> nlinarith
      _ = G g ^ 4 := by ring

theorem power_series_bounds_of_lift : AlgebraicPowerSeriesAssembly := by
  intro G G' hG L _ _ g
  refine ⟨fun f hf hX => eq_zero_of_X_pow_dvd hf hX, fun f hf => (bounded_relation_derivative hf).mono
    (elimination_bounds_le_lift hG le_rfl).2, fun n a W f hn ha hDegLe102 hCoeffDegLe4 hNonzero hf =>
    (bounded_relation_of_algebraic_coeffs a ha W f hDegLe102 hCoeffDegLe4 hNonzero hf).mono (elimination_bounds_le_lift hG hn).1⟩

end ArithmeticResults.Curves2
