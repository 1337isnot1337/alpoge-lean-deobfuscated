/- Reading edition
Identifies heights of rational tuples with their standard logarithmic height, enumerates
rationals of bounded height, and descends polynomials to subfields to derive a bound on
active keys.
-/

import P.AdditionalResults.H.HeightDescentStepStatements
set_option autoImplicit false

namespace ValuationHeights3.ActiveKeyBounds
open MvPolynomial BoundContext ArithmeticBackground DerivationHeights SupplementaryConsequences Height
noncomputable section
attribute [local irreducible] SupplementaryConsequences.slotDegree

theorem coe_algebraMap_rat (K : IntermediateField ℚ Qbar) (a : ℚ) : ((algebraMap ℚ K a : K) : Qbar) = (a : Qbar) :=
  (IsScalarTower.algebraMap_apply ℚ K Qbar a).symm.trans (eq_ratCast _ a)

theorem affineHeight_ratCast2 {ι : Type} [Fintype ι] (q : ι → ℚ) : algebraicTupleLogHeight (fun i => (q i : Qbar)) = logHeight q := by
  let K := HeightElimination.gen (fun i => (q i : Qbar))
  have h1 := affineHeight_comp_embedding K (fun i => algebraMap ℚ K.F (q i))
  have h2 := logHeight_algebraMap_eq_mul (K := ℚ) (L := K.F) q
  have e : (fun i => ((algebraMap ℚ K.F (q i) : K.F) : Qbar)) = fun i => (q i : Qbar) :=
    funext fun i => coe_algebraMap_rat K.F (q i)
  rw [e] at h1
  rw [h1, h2]
  have hd : (Module.finrank ℚ K.F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  field_simp

def boundedHeightRats (u : ℕ) : Finset ℚ :=
  (Finset.Icc (1 : ℕ) (3 ^ u) ×ˢ Finset.Icc (-((3 ^ u : ℕ) : ℤ)) ((3 ^ u : ℕ) : ℤ)).image fun p => (p.2 : ℚ) / p.1

theorem mem_boundedHeightRats (u : ℕ) (r : ℚ) (h : logHeight₁ r ≤ u) : r ∈ boundedHeightRats u := by
  have hH : mulHeight₁ r ≤ (3 : ℝ) ^ u := by
    have e : mulHeight₁ r = Real.exp (logHeight₁ r) := by
      rw [logHeight₁_eq_log_mulHeight₁, Real.exp_log (mulHeight₁_pos r)]
    rw [e]
    calc Real.exp (logHeight₁ r) ≤ Real.exp u := Real.exp_le_exp.mpr h
      _ = Real.exp 1 ^ u := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ u := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) u
  rw [Rat.mulHeight₁_eq_max] at hH
  have h1 : (r.num.natAbs : ℝ) ≤ 3 ^ u := le_trans (by exact_mod_cast le_max_left r.num.natAbs r.den) hH
  have h2 : (r.den : ℝ) ≤ 3 ^ u := le_trans (by exact_mod_cast le_max_right r.num.natAbs r.den) hH
  have hNumBound : r.num.natAbs ≤ 3 ^ u := by exact_mod_cast h1
  have h2' : r.den ≤ 3 ^ u := by exact_mod_cast h2
  have h3 : |r.num| ≤ ((3 ^ u : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hNumBound
  exact Finset.mem_image.mpr ⟨(r.den, r.num), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt r.pos, h2'⟩,
    Finset.mem_Icc.mpr ⟨(abs_le.mp h3).1, (abs_le.mp h3).2⟩⟩, Rat.num_div_den r⟩

theorem card_le_four_pow (u : ℕ) : (boundedHeightRats u).card ≤ 4 ^ (2 * u + 1) := by
  unfold boundedHeightRats
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Nat.card_Icc, Int.card_Icc]
  have h3 : 3 ^ u ≤ 4 ^ u := Nat.pow_le_pow_left (by norm_num) u
  have h1 : 1 ≤ 3 ^ u := Nat.one_le_pow _ _ (by norm_num)
  generalize 3 ^ u = B at h3 h1 ⊢
  have e : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
  rw [e, Nat.add_sub_cancel]
  calc B * (2 * B + 1) ≤ 4 ^ u * (4 * 4 ^ u) := Nat.mul_le_mul h3 (by linarith)
    _ = 4 ^ (2 * u + 1) := by ring

theorem exists_linear_form_vanishing2 {M κ δ : ℕ} (D : depth4 M κ δ) (s : ProjCoords M) :
    ∃ l : FinSuccPolynomial M Qbar, l.IsHomogeneous 1 ∧ l ∉ D.I ∧ ∀ c : Qbar, eval (c • s) l = 0 := by
  by_contra hno
  have key : ∀ l : FinSuccPolynomial M Qbar, l.IsHomogeneous 1 → (∀ c : Qbar, eval (c • s) l = 0) → l ∈ D.I :=
    fun l hl hlCond => by_contra fun hn => hno ⟨l, hl, hn, hlCond⟩
  obtain ⟨i0, a, ha⟩ : ∃ (i0 : Fin (M + 1)) (a : Fin (M + 1) → Qbar), ∀ j (c : Qbar),
      eval (c • s) (X j - MvPolynomial.C (a j) * X i0 : FinSuccPolynomial M Qbar) = 0 := by
    by_cases hs : s = 0
    · exact ⟨0, 0, fun j c => by simp [hs]⟩
    · obtain ⟨i0, hInvNonneg4⟩ := Function.ne_iff.mp hs
      have hPivotNe3 : s i0 ≠ 0 := hInvNonneg4
      refine ⟨i0, fun j => s j / s i0, fun j c => ?_⟩
      have e : s j / s i0 * (c * s i0) = c * s j := by
        rw [mul_comm c (s i0), ← mul_assoc, div_mul_cancel₀ _ hPivotNe3, mul_comm]
      simp only [map_sub, map_mul, eval_X, eval_C, Pi.smul_apply, smul_eq_mul]
      rw [e, sub_self]
  have hh : ∀ j, (X j - MvPolynomial.C (a j) * X i0 : FinSuccPolynomial M Qbar).IsHomogeneous 1 := fun j => by
    rw [← mem_homogeneousSubmodule, C_mul']
    exact Submodule.sub_mem _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X (R := Qbar) (i := j)))
      (Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X (R := Qbar) (i := i0))))
  have hI : ∀ j, (X j - MvPolynomial.C (a j) * X i0 : FinSuccPolynomial M Qbar) ∈ D.I := fun j => key _ (hh j) (ha j)
  let mk := Ideal.Quotient.mkₐ Qbar D.I
  have hx : ∀ j, mk (X j) = a j • mk (X i0) := fun j => by
    have h0 : mk (X j - MvPolynomial.C (a j) * X i0) = 0 := by
      rw [Ideal.Quotient.mkₐ_eq_mk]; exact Ideal.Quotient.eq_zero_iff_mem.mpr (hI j)
    have hc : mk (MvPolynomial.C (a j)) = algebraMap Qbar _ (a j) := mk.commutes (a j)
    rw [map_sub, map_mul, hc, ← Algebra.smul_def, sub_eq_zero] at h0
    exact h0
  let φ : Polynomial Qbar →ₐ[Qbar] (FinSuccPolynomial M Qbar ⧸ D.I) := Polynomial.aeval (mk (X i0))
  let ψ : FinSuccPolynomial M Qbar →ₐ[Qbar] Polynomial Qbar := aeval fun j => Polynomial.C (a j) * Polynomial.X
  have hc : φ.comp ψ = mk := by
    apply MvPolynomial.algHom_ext; intro j
    simp only [AlgHom.comp_apply, ψ, φ, aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    rw [hx j, Algebra.smul_def]
  have hs : Function.Surjective φ := fun z => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective Qbar D.I z
    exact ⟨ψ P, by rw [← AlgHom.comp_apply, hc]⟩
  have h1 := trdeg_le_of_surjective φ hs
  rw [Polynomial.trdeg_of_isDomain, D.dim] at h1
  have h2 : κ + 1 ≤ 1 := by exact_mod_cast h1
  have := D.pos
  omega

theorem false_of_activeKeysBounded {M κ δ : ℕ} (D : depth4 M κ δ) (k G : ℕ) (ok : D.withinBounds k G) (u : ℕ) (hu : SupplementaryConsequences.T 6 (k + u) ≤ G)
    (hl : D.ActiveKeysBounded 1 u) : False := by
  classical
  let S : Finset (ProjCoords M) := (Fintype.piFinset fun _ : Fin (M + 1) => boundedHeightRats u).image fun r j => (r j : Qbar)
  choose l hOneLe23 hTwoLe20 hLogBound9 using exists_linear_form_vanishing2 D
  have hH : (∏ s ∈ S, l s).IsHomogeneous S.card := by
    rw [Finset.card_eq_sum_ones]; exact IsHomogeneous.prod S l _ fun s _ => hOneLe23 s
  have hProdNotMem : (∏ s ∈ S, l s) ∉ D.I := fun h => by
    obtain ⟨s, _, hs⟩ := (Ideal.IsPrime.prod_mem_iff (hp := D.prime)).mp h
    exact hTwoLe20 s hs
  have hk : M + 1 ≤ k := by have := ok.le; have := D.two; omega
  have hR : k + u ≤ SupplementaryConsequences.T 0 (k + u) := SupplementaryConsequences.self_le_T 0 (k + u)
  have hT : 4 ^ ((2 * u + 1) * (M + 1)) ≤ SupplementaryConsequences.T 6 (k + u) := by
    refine SupplementaryConsequences.boostedConfig 4 0 ?_
    refine SupplementaryConsequences.Le.pow SupplementaryConsequences.Le.discriminant_estimates_le_bound ?_
    refine SupplementaryConsequences.Le.of_le2 (b := (4 * SupplementaryConsequences.T 0 (k + u)) * SupplementaryConsequences.T 0 (k + u)) ?_
      ((SupplementaryConsequences.Le.mul SupplementaryConsequences.Le.discriminant_estimates_le_bound (SupplementaryConsequences.Le.pairSub le_rfl)).mul (SupplementaryConsequences.Le.mono (k := 1) (SupplementaryConsequences.Le.pairSub (j := 0) le_rfl) (by norm_num)))
    exact Nat.mul_le_mul (by omega) (by omega)
  have hcard : S.card ≤ G := by
    calc S.card ≤ (boundedHeightRats u).card ^ (M + 1) := by
          refine Finset.card_image_le.trans ?_
          rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ (4 ^ (2 * u + 1)) ^ (M + 1) := Nat.pow_le_pow_left (card_le_four_pow u) _
      _ = 4 ^ ((2 * u + 1) * (M + 1)) := (pow_mul _ _ _).symm
      _ ≤ SupplementaryConsequences.T 6 (k + u) := hT
      _ ≤ G := hu
  obtain ⟨x, hxP, hx⟩ := ok.dense _ ⟨hProdNotMem, S.card, hcard, hH⟩
  apply hx
  choose q hq using hxP.2.2.1
  have hxq : x = fun j => (q j : Qbar) := funext hq
  have hqNeZero : q ≠ 0 := fun h => hxP.1 (by rw [hxq, h]; funext j; simp)
  obtain ⟨i0, hInvNonneg4⟩ := Function.ne_iff.mp hqNeZero
  have hPivotNe3 : q i0 ≠ 0 := hInvNonneg4
  set r : Fin (M + 1) → ℚ := (q i0)⁻¹ • q with hrDef2
  have hr0 : r i0 = 1 := by simp [hrDef2, hPivotNe3]
  have hgr : logHeight r ≤ u := by
    rw [hrDef2, logHeight_smul_eq_logHeight q (inv_ne_zero hPivotNe3), ← affineHeight_ratCast2, ← hxq]
    simpa [Matrix.one_mulVec] using hl x (D.lower_left_trace_eq_zero (le_trans (le_trans (by norm_num) (SupplementaryConsequences.large_T _ _)) hu) hxP)
  have hrR : ∀ j, r j ∈ boundedHeightRats u := fun j => mem_boundedHeightRats u (r j) (by
    rw [logHeight₁_eq_logHeight]
    have e : ![r j, 1] = r ∘ ![j, i0] := by funext i; fin_cases i <;> simp [hr0]
    rw [e]; exact (logHeight_comp_le _ _).trans hgr)
  have hsS : (fun j => (r j : Qbar)) ∈ S := Finset.mem_image.mpr ⟨r, Fintype.mem_piFinset.mpr hrR, rfl⟩
  have hc : (q i0 : Qbar) ≠ 0 := by exact_mod_cast hPivotNe3
  have hxs : x = (q i0 : Qbar) • fun j => (r j : Qbar) := by
    rw [hxq]; funext j; simp [hrDef2, hc]
  rw [map_prod]
  exact Finset.prod_eq_zero hsS (by rw [hxs]; exact hLogBound9 _ _)

theorem exists_descent_of_coeffs_mem {σ : Type} (K : IntermediateField ℚ Qbar) (P : MvPolynomial σ Qbar) (h : ∀ d, P.coeff d ∈ K) :
    ∃ P' : MvPolynomial σ K, map (algebraMap K Qbar) P' = P := by
  classical
  refine ⟨∑ d ∈ P.support, monomial d ⟨P.coeff d, h d⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [P.as_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [map_monomial]; rfl

theorem isHomogeneous_of_map2 {σ : Type} (K : IntermediateField ℚ Qbar) {P : MvPolynomial σ K} {n : ℕ}
    (h : (map (algebraMap K Qbar) P).IsHomogeneous n) : P.IsHomogeneous n := fun d hd =>
  h (by rwa [coeff_map, map_ne_zero_iff _ (algebraMap K Qbar).injective])

theorem aeval_coe_map {σ : Type} (K : IntermediateField ℚ Qbar) (P : MvPolynomial σ K) (y : σ → K) :
    aeval (fun i => (y i : Qbar)) (map (algebraMap K Qbar) P) = ((eval y P : K) : Qbar) := by
  apply MvPolynomial.induction_on P
  · intro a; rw [map_C, aeval_C, eval_C]; rfl
  · intro p q hp hq; simp only [map_add, hp, hq] <;> rfl
  · intro p i hp; simp only [map_mul, map_X, aeval_X, eval_X, hp] <;> rfl

theorem ideal_le_vanishing_map {M κ δ : ℕ} (D : depth4 M κ δ) {z : ProjCoords M} (h : D.I ≤ defectIdeal Qbar z) : D.I ≤ defectIdeal Qbar (map_mem2 D.F z) :=
  fun P hP => by
    have := h (D.maps P hP)
    rw [defectIdeal, RingHom.mem_ker] at this ⊢
    rw [aeval_bind₁] at this; exact this

theorem exists_activeKeysBound (bounded_integral_coefficient_space : EffectiveNullstellensatz5) {M κ δ : ℕ} (D : depth4 M κ δ) (k G : ℕ) (ok : D.withinBounds k G) : ∃ U : ℝ, D.ActiveKeysBounded 1 U := by
  classical
  obtain ⟨t, -, polyFamily, hG⟩ := bounded_integral_coefficient_space M κ δ D k G ok
  let poly : Fin (M + 1) ⊕ (Fin (M + 1) × Fin (M + 1)) → FinSuccPolynomial M Qbar := Sum.elim D.F fun p => polyFamily p.1 p.2
  let c : (Σ o, (poly o).support) → Qbar := fun z => (poly z.1).coeff z.2.1
  have hcf : ∀ o d, (poly o).coeff d ∈ (HeightElimination.gen c).F := fun o d => by
    by_cases h : d ∈ (poly o).support
    · exact HeightElimination.mem_gen2 c ⟨o, d, h⟩
    · have : (poly o).coeff d = 0 := by by_contra h'; exact h (mem_support_iff.mpr h')
      rw [this]; exact zero_mem _
  set K := HeightElimination.gen c with hKEq
  choose F' hF' using fun j => exists_descent_of_coeffs_mem K.F (D.F j) (hcf (Sum.inl j))
  choose G' hG' using fun i j => exists_descent_of_coeffs_mem K.F (polyFamily i j) (hcf (Sum.inr (i, j)))
  have hGHomog : ∀ i j, (G' i j).IsHomogeneous t := fun i j => isHomogeneous_of_map2 K.F (by rw [hG' i j]; exact (hG i).2 j)
  have hEvalProp : ∀ (P : FinSuccPolynomial M K.F) (y : Fin (M + 1) → K.F),
      aeval (fun i => (y i : Qbar)) (map (algebraMap K.F Qbar) P) = ((eval y P : K.F) : Qbar) :=
    fun P y => aeval_coe_map K.F P y
  have happ : ∀ y : Fin (M + 1) → K.F, map_mem2 D.F (fun i => (y i : Qbar)) = fun j => ((eval y (F' j) : K.F) : Qbar) :=
    fun y => by funext j; simp only [map_mem2]; rw [← hF' j, hEvalProp]
  have hDefectProp : ∀ y : Fin (M + 1) → K.F, D.I ≤ defectIdeal Qbar (fun i => (y i : Qbar)) →
      ∀ i, ∑ j, eval y (G' i j) * eval y (F' j) = y i ^ (t + δ) := fun y hy i => by
    have hm := hy (hG i).1
    rw [defectIdeal, RingHom.mem_ker, map_sub, map_pow, aeval_X, map_sum] at hm
    simp only [map_mul, ← hG', ← hF', hEvalProp] at hm
    rw [sub_eq_zero] at hm
    apply Subtype.ext
    push_cast
    exact hm.symm
  obtain ⟨C0, hHeightLower⟩ := logHeight_eval_ge' (K := K.F) (ι := Fin (M + 1)) (ι' := Fin (M + 1)) (M := t) (N := δ)
    (q := fun p => G' p.1 p.2) fun p => hGHomog p.1 p.2
  have hd : (0 : ℝ) < Module.finrank ℚ K.F := Nat.cast_pos.mpr Module.finrank_pos
  obtain ⟨C1, hC1Bound⟩ : ∃ C1 : ℝ, ∀ y : Fin (M + 1) → K.F, D.I ≤ defectIdeal Qbar (fun i => (y i : Qbar)) →
      C1 + δ * algebraicTupleLogHeight (fun i => (y i : Qbar)) ≤ algebraicTupleLogHeight (map_mem2 D.F fun i => (y i : Qbar)) := by
    refine ⟨C0 / Module.finrank ℚ K.F, fun y hy => ?_⟩
    have h1 := hHeightLower F' (x := y) (hDefectProp y hy)
    rw [happ y, affineHeight_comp_embedding K, affineHeight_comp_embedding K]
    calc _ = (C0 + δ * logHeight y) / (Module.finrank ℚ K.F : ℝ) := by ring
      _ ≤ _ := by gcongr
  refine ⟨2 + |C1|, fun x hxP => ?_⟩
  rw [Matrix.one_mulVec]
  choose q hq using hxP.2.2.1
  have hx0 : x = fun i => ((algebraMap ℚ K.F (q i) : K.F) : Qbar) := funext fun i => by rw [hq i, coe_algebraMap_rat]
  have hIterRep : ∀ n, ∃ y : Fin (M + 1) → K.F, (map_mem2 D.F)^[n] x = (fun i => (y i : Qbar)) ∧
      D.I ≤ defectIdeal Qbar (fun i => (y i : Qbar)) ∧ (fun i => (y i : Qbar)) ≠ 0 := by
    intro n
    induction n with
    | zero => exact ⟨_, hx0, by rw [← hx0]; exact hxP.2.1, by rw [← hx0]; exact hxP.1⟩
    | succ n ih =>
      obtain ⟨y, hy, hyI, hy0⟩ := ih
      refine ⟨fun j => eval y (F' j), ?_, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hy, happ]
      · rw [← happ y]; exact ideal_le_vanishing_map D hyI
      · rw [← happ y]; exact fun h => hy0 (D.nd _ hyI h)
  have hHeightStep : ∀ n, C1 + δ * algebraicTupleLogHeight ((map_mem2 D.F)^[n] x) ≤ algebraicTupleLogHeight ((map_mem2 D.F)^[n + 1] x) := fun n => by
    obtain ⟨y, hy, hyI, -⟩ := hIterRep n
    rw [Function.iterate_succ_apply', hy]; exact hC1Bound y hyI
  obtain ⟨n, h⟩ := hxP.2.2.2.relfinrank_bounds_of_orbit_card D.two algebraicTupleLogHeight (C := 0) fun _ => (add_zero _).ge
  have h1 := hHeightStep n
  rw [Function.iterate_succ_apply'] at h1
  rcases h with h | h <;> linarith [abs_nonneg C1, neg_abs_le C1]

theorem active_keys_bound_large_of_nullstellensatz (bounded_integral_coefficient_space : EffectiveNullstellensatz5) : ActiveKeysBoundIsLarge := fun M κ δ D k G ok => ⟨exists_activeKeysBound bounded_integral_coefficient_space D k G ok, fun u hu hl => false_of_activeKeysBounded D k G ok u hu hl⟩

end
end ValuationHeights3.ActiveKeyBounds
