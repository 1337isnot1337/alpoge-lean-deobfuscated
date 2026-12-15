/- Reading edition
Constructs pluricanonical factorizations attaining divisor bounds at specified branch
points and combines suitable factorizations into a degree-controlled Bézout identity.
-/

module
public import P.Arithmetic.B.BranchedPolynomialPluricanonicalSections
public import P.Arithmetic.R.RiemannRochGenerationByTwoSections

@[expose] public section

noncomputable section

open coordinateData.V FunctionFields Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [hasGraphSizeBound k K]
  {ξ s η : K} {π : k[X]} {r d m w : ℕ} {a : Fin r → k}

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem valuation_aeval_le_max_pow_nat_degree (P : Place2 k K) (x : K) (q : k[X]) :
    P.1 (aeval x q) ≤ max 1 (P.1 x) ^ q.natDegree := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine mul_le_of_le_one_of_le ((P.order_nonneg_iff_valuation_le_one2 _).1 (by rw [P.order_algebraMap])) ?_
  exact (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem valuation_monic_aeval_at_simple_pole (P : Place2 k K) {x : K} (hx : P.1 x = WithZero.exp 1) {q : k[X]}
    (hq : q.Monic) : P.1 (aeval x q) = WithZero.exp (q.natDegree : ℤ) := by
  have hlt : P.1 (aeval x (∑ i ∈ Finset.range q.natDegree, C (q.coeff i) * X ^ i)) <
      WithZero.exp (q.natDegree : ℤ) := by
    rw [map_sum]
    refine Valuation.map_sum_lt _ WithZero.exp_ne_zero fun i hi => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul,
      mul_one]
    refine (mul_le_of_le_one_left' ((P.order_nonneg_iff_valuation_le_one2 _).1 (by rw [P.order_algebraMap]))).trans_lt ?_
    exact WithZero.exp_lt_exp.2 (by have := Finset.mem_range.1 hi; omega)
  conv_lhs => rw [hq.as_sum]
  rw [map_add, Valuation.map_add_eq_of_lt_left] <;>
    rw [map_pow, aeval_X, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
  exact hlt

private theorem exists_attains_of_degree_ge_two_genus {A : Divisor3 k K} (hA : 2 * (genus2 k K : ℤ) ≤ A.degree) (Q : Place2 k K) :
    ∃ f ∈ combinedStageValue A, AttainsDivisorBound A f Q := by
  have h1 := riemann_roch_eq_of_degree_ge (D := A) (by omega)
  have h2 := riemann_roch_eq_of_degree_ge (D := A - point2 Q) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at h2
  have hlt : combinedStageValue (A - point2 Q) < combinedStageValue A := Submodule.lt_of_le_of_finrank_lt_finrank
    (divisor_space_mono (sub_le_self _ (by simp))) (by change divisorSpaceDimension _ < divisorSpaceDimension _; omega)
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt hlt
  exact ⟨f, hf, valuation_eq_of_mem_not_mem_sub_point hf hf'⟩

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem neg_part_apply (D : Divisor3 k K) (P : Place2 k K) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem divisor_pos_part_apply (D : Divisor3 k K) (P : Place2 k K) : D⁺ P = max (D P) 0 := by
  rw [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [hasGraphSizeBound k K] in
private theorem valuation_lt_one_iff_order_pos (P : Place2 k K) {f : K} (hf : f ≠ 0) : P.1 f < 1 ↔ 0 < P.ord2 f := by
  rw [P.v_eq_sum_V hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

theorem IsBranchedProjectionData.exists_nonvanishing_fibre_quotient (h : IsBranchedProjectionData ξ s π d a) (hEtaNe9 : η ≠ 0) (hη : η ∈ pluricanonicalSpace k ξ w) (i : Fin r)
    (hOrdEq5 : ∀ P : Place2 k K, P.1 (aeval ξ π - algebraMap k K (a i)) < 1 → P.ord2 η + w * differentialDivisor k ξ P = 1) {e v : ℕ}
    (hWitness : 4 * d + 2 ≤ v) {Q : Place2 k K} (hQ : Q.ord2 (aeval ξ π - algebraMap k K (a i)) = e) (he : 0 < e) :
    ∃ T ∈ pluricanonicalSpace k ξ v, ∃ D ∈ pluricanonicalSpace k ξ (v + e * w), (aeval ξ π - algebraMap k K (a i)) * D = T * η ^ e ∧
      AttainsDivisorBound ((v : ℤ) • differentialDivisor k ξ) T Q := by
  obtain ⟨hTauNe6, hIndexWeightEq, -, -, -⟩ := h.fibre_degree_and_order_bounds (a i)
  set τ := aeval ξ π - algebraMap k K (a i) with hτ
  have hW := (degree_and_dimension_differentialDivisor (k := k) h.is_separating_parameter2).1
  have hg := h.two_le_genus
  let E : Divisor3 k K := (principalDivisorOfFunction k τ).mapRange (fun z => max (z - e) 0) (by simp)
  have hE : ∀ P, E P = max (P.ord2 τ - e) 0 := fun P => by simp [E, principal_divisor_apply]
  have hENonneg : 0 ≤ E := Finsupp.le_def.2 fun P => by simp [hE]
  have hc : (((8 * genus2 k K - 8) * d : ℕ) : ℤ) = (8 * (genus2 k K : ℤ) - 8) * d := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hEDegreeLe : E.degree ≤ (8 * (genus2 k K : ℤ) - 8) * d := by
    rw [← hc, ← hIndexWeightEq]
    have := coordinateData.V.DivisorTheory.degree_nonneg2 (D := (principalDivisorOfFunction k τ)⁺ - E) (Finsupp.le_def.2 fun P => by
      rw [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, divisor_pos_part_apply, hE, principal_divisor_apply]
      exact sub_nonneg.2 (max_le_max (by omega) le_rfl))
    rw [map_sub] at this
    omega
  have hv' : (4 * d + 2 : ℤ) ≤ v := by exact_mod_cast hWitness
  have hMulLe := mul_le_mul_of_nonneg_right hv' (show (0 : ℤ) ≤ 2 * genus2 k K - 2 by omega)
  obtain ⟨T, hT, hDivisor5⟩ := exists_attains_of_degree_ge_two_genus (A := (v : ℤ) • differentialDivisor k ξ - E) (by
    rw [map_sub, map_zsmul, hW, smul_eq_mul]
    nlinarith) Q
  have hEQZero : E Q = 0 := by rw [hE, hQ]; simp
  have hTNe9 : T ≠ 0 := hDivisor5.ne_zero_of_ne_zero
  have hD0 : T * η ^ e / τ ≠ 0 := div_ne_zero (mul_ne_zero hTNe9 (pow_ne_zero _ hEtaNe9)) hTauNe6
  refine ⟨T, divisor_space_mono (sub_le_self _ hENonneg) hT, T * η ^ e / τ, ?_, by field_simp, ?_⟩
  · have hEtaOrd := (mem_riemann_roch_iff_neg_le_order hEtaNe9).1 hη
    have hT' := (mem_riemann_roch_iff_neg_le_order hTNe9).1 hT
    refine (mem_riemann_roch_iff_neg_le_order hD0).2 fun P => ?_
    have hValSum : P.ord2 (T * η ^ e / τ) + P.ord2 τ = P.ord2 T + e * P.ord2 η := by
      rw [← P.order_mul3 hD0 hTauNe6, div_mul_cancel₀ _ hTauNe6, P.order_mul3 hTNe9 (pow_ne_zero _ hEtaNe9), ← zpow_natCast,
        P.order_zpow2]
    have a1 := hT' P
    have a2 := hEtaOrd P
    have a3 := hE P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at a1 a2 ⊢
    push_cast
    by_cases hz : P.1 τ < 1
    · have h1 := hOrdEq5 P hz
      have h2 := congrArg ((e : ℤ) * ·) h1
      have h3 : P.ord2 τ - e ≤ E P := by rw [a3]; exact le_max_left _ _
      linarith
    · have h1 : P.ord2 τ ≤ 0 := not_lt.1 fun c => hz ((valuation_lt_one_iff_order_pos P hTauNe6).2 c)
      have h2 : 0 ≤ (e : ℤ) * (P.ord2 η + w * differentialDivisor k ξ P) := mul_nonneg (by positivity) (by linarith)
      have h3 : 0 ≤ E P := by rw [a3]; exact le_max_right _ _
      linarith
  · unfold AttainsDivisorBound at hDivisor5 ⊢
    rw [hDivisor5, Finsupp.sub_apply, hEQZero, sub_zero]

theorem IsBranchedProjectionData.exists_fibre_power_decomposition (h : IsBranchedProjectionData ξ s π d a) (hEtaNe9 : η ≠ 0) (i : Fin r)
    (hOrdEq5 : ∀ P : Place2 k K, P.1 (aeval ξ π - algebraMap k K (a i)) < 1 → P.ord2 η + w * differentialDivisor k ξ P = 1) {c M : ℕ}
    (hc : c = (8 * genus2 k K - 8) * d) {v b : Fin c → ℕ} {T D : Fin c → K} (hT : ∀ e, T e ∈ pluricanonicalSpace k ξ (v e))
    (hD : ∀ e, D e ∈ pluricanonicalSpace k ξ (v e + (e.val + 1) * w))
    (hfac : ∀ e, (aeval ξ π - algebraMap k K (a i)) * D e = T e * η ^ (e.val + 1))
    (hex : ∀ (e : Fin c) (Q : Place2 k K), Q.ord2 (aeval ξ π - algebraMap k K (a i)) = e.val + 1 →
      AttainsDivisorBound ((v e : ℤ) • differentialDivisor k ξ) (T e) Q)
    (hb : ∀ e, 4 * d + 4 ≤ b e) (hM : ∀ e, b e + v e + (v e + (e.val + 1) * w) = 4 * M) :
    ∃ α ∈ pluricanonicalSpace k ξ (4 * M), ∃ β : Fin c → K, (∀ e, β e ∈ pluricanonicalSpace k ξ (b e)) ∧
      s ^ M = (aeval ξ π - algebraMap k K (a i)) * α + ∑ e, β e * (T e * D e) := by
  classical
  obtain ⟨hTauNe6, hIndexWeightEq, hle, hfin, -⟩ := h.fibre_degree_and_order_bounds (a i)
  set τ := aeval ξ π - algebraMap k K (a i) with hτ
  set W := differentialDivisor k ξ with hCast2
  have hW := (degree_and_dimension_differentialDivisor (k := k) h.is_separating_parameter2).1
  have hg := h.two_le_genus
  have hs0 := h.ne_zero
  have hq : (π - C (a i)).Monic := h.monic.sub_of_left (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree h.monic.ne_zero, h.natDegree_eq]; exact_mod_cast h.pos))
  have hAevalTau : aeval ξ (π - C (a i)) = τ := by rw [map_sub, aeval_C]
  have hNatDegree : (π - C (a i)).natDegree = d := by rw [natDegree_sub_C, h.natDegree_eq]
  have hValTau : ∀ P : Place2 k K, P.ord2 ξ = -1 → P.ord2 τ = -d := fun P hP => by
    have hXiNeZero : ξ ≠ 0 := by rintro rfl; simp [Place2.ord2] at hP
    have := valuation_monic_aeval_at_simple_pole P (x := ξ) (by rw [P.v_eq_sum_V hXiNeZero, hP, neg_neg]) hq
    rw [hAevalTau, hNatDegree] at this
    exact ord_eq_neg_of_valuation_eq_exp this
  have hreg : ∀ P : Place2 k K, 0 ≤ P.ord2 ξ → 0 ≤ P.ord2 τ := fun P hP => by
    have := valuation_aeval_le_max_pow_nat_degree P ξ (π - C (a i))
    rw [hAevalTau, max_eq_left ((P.order_nonneg_iff_valuation_le_one2 _).1 hP), one_pow] at this
    exact (P.order_nonneg_iff_valuation_le_one2 _).2 this
  have hsP : ∀ P : Place2 k K, P.ord2 s + 4 * W P = max (-P.ord2 ξ) 0 := fun P => by
    have := congrArg (fun D : Divisor3 k K => D P) h.chart_x_pole_divisor_eq
    simp only [neg_part_apply, Finsupp.add_apply, Finsupp.smul_apply, principal_divisor_apply, smul_eq_mul] at this
    rw [this]; push_cast; ring
  have hPowMem : ∀ n : ℕ, s ^ n ∈ combinedStageValue (((4 * n : ℕ) : ℤ) • W) := fun n =>
    (mem_riemann_roch_iff_neg_le_order (pow_ne_zero _ hs0)).2 fun P => by
      rw [← zpow_natCast, P.order_zpow2, Finsupp.smul_apply, smul_eq_mul]
      have h1 : -(4 * W P) ≤ P.ord2 s := by have := hsP P; have := le_max_right (-P.ord2 ξ) 0; linarith
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0 : ℤ) ≤ n)
      push_cast; linarith
  set U := τ * s ^ d with hUDef2
  have hUNeZero : U ≠ 0 := mul_ne_zero hTauNe6 (pow_ne_zero _ hs0)
  have hUValNonneg : ∀ P : Place2 k K, 0 ≤ P.ord2 U + 4 * d * W P ∧ (P.ord2 τ ≤ 0 → P.ord2 U + 4 * d * W P = 0) := by
    intro P
    have e1 : P.ord2 U = P.ord2 τ + d * P.ord2 s := by
      rw [hUDef2, P.order_mul3 hTauNe6 (pow_ne_zero _ hs0), ← zpow_natCast, P.order_zpow2]
    have e2 := hsP P
    rcases (h.degreeEq2 P).eq_or_lt with h1 | h1
    · have hOrdP := hValTau P h1.symm
      have hOrdS : P.ord2 s + 4 * W P = 1 := by rw [e2, ← h1]; norm_num
      have hOrdU : P.ord2 U + 4 * d * W P = 0 := by linear_combination e1 + hOrdP + (d : ℤ) * hOrdS
      exact ⟨hOrdU.ge, fun _ => hOrdU⟩
    · have hOrdP := hreg P (by omega)
      have hOrdS : P.ord2 s + 4 * W P = 0 := by rw [e2]; exact max_eq_right (by omega)
      have hOrdU : P.ord2 U + 4 * d * W P = P.ord2 τ := by linear_combination e1 + (d : ℤ) * hOrdS
      exact ⟨by rw [hOrdU]; exact hOrdP, fun h' => by rw [hOrdU]; omega⟩
  have hUMem : U ∈ combinedStageValue (((4 * d : ℕ) : ℤ) • W) := (mem_riemann_roch_iff_neg_le_order hUNeZero).2 fun P => by
    rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; linarith [(hUValNonneg P).1]
  let J : Fin c → ℤ := fun e => b e - 4 * d - 2
  let lowerIndex : ℤ := 4 * M - 4 * d - 2
  have hDivisorSum : ∀ e, ((v e : ℕ) : ℤ) • W + ((v e + (e.val + 1) * w : ℕ) : ℤ) • W + J e • W = lowerIndex • W := by
    intro e
    rw [← add_smul, ← add_smul]
    congr 1
    have := congrArg (Nat.cast : ℕ → ℤ) (hM e)
    push_cast at this ⊢
    simp only [J, lowerIndex]
    linarith
  let φ : ((e : Fin c) → combinedStageValue (J e • W)) →ₗ[k] K :=
    ∑ e, (LinearMap.mulLeft k (T e * D e)).comp ((combinedStageValue (J e • W)).subtype.comp (LinearMap.proj e))
  have hφ : ∀ u, φ u = ∑ e, T e * D e * u e := fun u => by simp [φ, mul_assoc]
  have hRangeLe2 : LinearMap.range φ ≤ combinedStageValue (lowerIndex • W) := by
    rintro _ ⟨u, rfl⟩
    rw [hφ]
    exact Submodule.sum_mem _ fun e _ => hDivisorSum e ▸ mul_mem_combinedStageValue (mul_mem_combinedStageValue (hT e) (hD e)) (u e).2
  have hS : {P : Place2 k K | P.1 τ < 1}.Finite := Set.finite_coe_iff.1 hfin
  have hnot : ∀ Q ∈ hS.toFinset, ¬LinearMap.range φ ≤ combinedStageValue (lowerIndex • W - point2 Q) := by
    intro Q hQ hle'
    rw [Set.Finite.mem_toFinset] at hQ
    have hn := (valuation_lt_one_iff_order_pos Q hTauNe6).1 hQ
    have hnc : Q.ord2 τ ≤ c := by rw [hc]; exact hle Q
    let e0 : Fin c := ⟨(Q.ord2 τ - 1).toNat, by omega⟩
    have he0 : Q.ord2 τ = e0.val + 1 := by simp only [e0]; omega
    have hDivisor5 := hex e0 Q he0
    have hTNe9 := hDivisor5.ne_zero_of_ne_zero
    have hD0 : D e0 ≠ 0 := fun h0 => by
      have := hfac e0
      rw [h0, mul_zero] at this
      exact mul_ne_zero hTNe9 (pow_ne_zero _ hEtaNe9) this.symm
    have hAttainsE0 : AttainsDivisorBound (((v e0 + (e0.val + 1) * w : ℕ) : ℤ) • W) (D e0) Q := (nonvanishing_iff_order_eq hD0).2 (by
      have e1 := congrArg Q.ord2 (hfac e0)
      rw [Q.order_mul3 hTauNe6 hD0, Q.order_mul3 hTNe9 (pow_ne_zero _ hEtaNe9), ← zpow_natCast, Q.order_zpow2] at e1
      have e2 := (nonvanishing_iff_order_eq hTNe9).1 hDivisor5
      have hOrdP := hOrdEq5 Q hQ
      simp only [Finsupp.smul_apply, smul_eq_mul] at e2 ⊢
      push_cast at e1 ⊢
      linear_combination e1 - he0 + e2 + ((e0.val : ℤ) + 1) * hOrdP)
    have hJ2 : 2 ≤ J e0 := by simp only [J]; have := hb e0; omega
    obtain ⟨u0, hu0, hu0Spec2⟩ := exists_attains_of_degree_ge_two_genus (A := J e0 • W) (by
      rw [map_zsmul, hW, smul_eq_mul]
      nlinarith) Q
    have hx : T e0 * D e0 * u0 ∈ LinearMap.range φ :=
      ⟨Pi.single e0 ⟨u0, hu0⟩, by
        rw [hφ, Finset.sum_eq_single e0 (fun e _ he => by simp [Pi.single_eq_of_ne he]) (by simp),
          Pi.single_eq_same]⟩
    have hxQ := (hDivisor5.mul hAttainsE0).mul hu0Spec2
    rw [hDivisorSum e0] at hxQ
    exact not_mem_sub_point_of_valuation_eq hxQ (hle' hx)
  obtain ⟨V, hV, hVSpec⟩ := exists_simultaneous_valuation_eq hRangeLe2 hS.toFinset hnot
  obtain ⟨P₀, hP₀⟩ : ∃ P : Place2 k K, P.1 τ < 1 := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have h0 : (principalDivisorOfFunction k τ)⁺ = 0 := Finsupp.ext fun P => by
      rw [divisor_pos_part_apply, Finsupp.zero_apply, principal_divisor_apply]
      exact max_eq_right (not_lt.1 fun c => (not_lt.2 (hno P)) ((valuation_lt_one_iff_order_pos P hTauNe6).2 c))
    rw [h0, map_zero] at hIndexWeightEq
    exact (Nat.cast_ne_zero.2 (Nat.mul_pos (by omega) h.pos).ne') hIndexWeightEq.symm
  have hV0 : V ≠ 0 := AttainsDivisorBound.ne_zero_of_ne_zero (A := lowerIndex • W) (P := P₀)
    (hVSpec P₀ (by rw [Set.Finite.mem_toFinset]; exact hP₀))
  have hAttainsOr : ∀ P, AttainsDivisorBound (((4 * d : ℕ) : ℤ) • W) U P ∨ AttainsDivisorBound (lowerIndex • W) V P := fun P => by
    by_cases hz : P.1 τ < 1
    · exact .inr (hVSpec P (by rw [Set.Finite.mem_toFinset]; exact hz))
    · refine .inl ((nonvanishing_iff_order_eq hUNeZero).2 ?_)
      have := (hUValNonneg P).2 (not_lt.1 fun c => hz ((valuation_lt_one_iff_order_pos P hTauNe6).2 c))
      rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; linarith
  have hsup := riemann_roch_eq_sup_of_no_common_zero (D := ((4 * M : ℕ) : ℤ) • W) hUMem (hRangeLe2 hV) hUNeZero hV0 hAttainsOr (by
    rw [← sub_smul, ← sub_smul, map_zsmul, hW, smul_eq_mul]
    have : ((4 * M : ℕ) : ℤ) - ((4 * d : ℕ) : ℤ) - lowerIndex = 2 := by simp only [lowerIndex]; push_cast; ring
    rw [this]; omega)
  have hPowMMem : s ^ M ∈ combinedStageValue (((4 * M : ℕ) : ℤ) • W) := hPowMem M
  rw [hsup] at hPowMMem
  obtain ⟨y, ⟨al, hAl, rfl⟩, z, ⟨be, hbe, rfl⟩, hyz⟩ := Submodule.mem_sup.1 hPowMMem
  obtain ⟨u, rfl⟩ := hV
  refine ⟨s ^ d * al, ?_, fun e => u e * be, fun e => ?_, ?_⟩
  · have := mul_mem_combinedStageValue (hPowMem d) hAl
    rwa [add_sub_cancel] at this
  · have := mul_mem_combinedStageValue (u e).2 hbe
    refine divisor_space_mono (le_of_eq ?_) this
    rw [← sub_smul, ← add_smul]
    congr 1
    simp only [J, lowerIndex]; push_cast; ring
  · rw [← hyz, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, hφ, Finset.sum_mul, hUDef2, mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring

end ArithmeticCore.FrobeniusProjectiveFiltration
