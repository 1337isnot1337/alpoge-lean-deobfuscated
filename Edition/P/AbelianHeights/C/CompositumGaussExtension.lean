/- Reading edition
Proves Gauss valuations agree on constants and are attained by some monomial, algebraic
elements have powers with base valuation ratios, and uses compositum facts to extend the
Gauss property.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.C.CompositumSymmetryProof
public import P.AbelianHeights.C.CompositumProductSpans

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual IntermediateField
open scoped NNReal

private theorem gauss_valuation_algebraMap {E F : Type} [Field E] [Field F] [Algebra E F] {g : ℕ} {T : Fin g → F}
    {u : Valuation E ℝ≥0} {v : Valuation F ℝ≥0} (h : IsGaussValuation u v T) (r : E) : v (algebraMap E F r) = u r := by
  classical
  have hr := h (MvPolynomial.C r)
  rw [MvPolynomial.aeval_C] at hr
  rw [hr]
  by_cases h0 : r = 0
  · simp [h0]
  · rw [MvPolynomial.C_apply, MvPolynomial.support_monomial, if_neg h0, Finset.sup_singleton,
      MvPolynomial.coeff_monomial, if_pos rfl]

private theorem gauss_aeval_eq_coeff_valuation {E F : Type} [Field E] [Field F] [Algebra E F] {g : ℕ} {T : Fin g → F}
    {u : Valuation E ℝ≥0} {v : Valuation F ℝ≥0} (h : IsGaussValuation u v T) {P : MvPolynomial (Fin g) E} (hP : P ≠ 0) :
    ∃ d ∈ P.support, v (MvPolynomial.aeval T P) = u (P.coeff d) := by
  rw [h P]
  exact Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hP)) _

private theorem exists_pow_valuation_eq_ratio {K L : Type} [Field K] [Field L] [Algebra K L] (w : Valuation L ℝ≥0) {y : L}
    (hy : IsAlgebraic K y) (hy0 : w y ≠ 0) : ∃ n : ℕ, 0 < n ∧ ∃ c d : K, w (algebraMap K L d) ≠ 0 ∧
      w y ^ n * w (algebraMap K L d) = w (algebraMap K L c) := by
  classical
  obtain ⟨p, hp0, hp⟩ := hy
  set t : ℕ → L := fun i => algebraMap K L (p.coeff i) * y ^ i
  have hWNe : ∀ i ∈ p.support, w (t i) ≠ 0 := fun i hi => by
    simp only [t, map_mul, map_pow]
    exact mul_ne_zero ((Valuation.ne_zero_iff w).2 ((map_ne_zero _).2 (Polynomial.mem_support_iff.1 hi)))
      (pow_ne_zero _ hy0)
  have hsum : ∑ i ∈ p.support, t i = 0 := by
    rw [← hp, Polynomial.aeval_eq_sum_range]
    simp only [t, Algebra.smul_def]
    exact (Finset.sum_subset (fun i hi => Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi)))
      fun i _ hi => by simp [Polynomial.notMem_support_iff.1 hi]).trans rfl
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image p.support (fun i => w (t i)) (Polynomial.nonempty_support_iff.2 hp0)
  obtain ⟨i₁, hi₁, hi1Ne, hle⟩ : ∃ i₁ ∈ p.support, i₁ ≠ i₀ ∧ w (t i₀) ≤ w (t i₁) := by
    by_contra hcon
    push_neg at hcon
    have hlt : w (∑ i ∈ p.support.erase i₀, t i) < w (t i₀) :=
      Valuation.map_sum_lt w (hWNe i₀ hi₀) fun i hi => hcon i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
    have h := Valuation.map_add_eq_of_lt_left w hlt
    rw [Finset.add_sum_erase _ _ hi₀, hsum, map_zero] at h
    exact hWNe i₀ hi₀ h.symm
  have heq : w (t i₁) = w (t i₀) := le_antisymm (hmax i₁ hi₁) hle
  have key : ∀ i j, i ∈ p.support → j ∈ p.support → i < j → w (t i) = w (t j) → ∃ n : ℕ, 0 < n ∧ ∃ c d : K,
      w (algebraMap K L d) ≠ 0 ∧ w y ^ n * w (algebraMap K L d) = w (algebraMap K L c) := by
    intro i j hi hj hij h
    refine ⟨j - i, Nat.sub_pos_of_lt hij, p.coeff i, p.coeff j,
      (Valuation.ne_zero_iff w).2 ((map_ne_zero _).2 (Polynomial.mem_support_iff.1 hj)), ?_⟩
    have hpos : w y ^ i ≠ 0 := pow_ne_zero _ hy0
    simp only [t, map_mul, map_pow] at h
    apply mul_right_cancel₀ hpos
    rw [h, mul_comm (w y ^ (j - i)), mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]
  rcases lt_or_gt_of_ne hi1Ne with h | h
  · exact key i₁ i₀ hi₁ hi₀ h heq
  · exact key i₀ i₁ hi₀ hi₁ h heq.symm

private theorem values_in_base_of_algebraic {s : FinitePlace5} {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] (K : IntermediateField AlgebraicNumbers3 Ω)
    [Algebra.IsAlgebraic K Ω] (w : Valuation Ω ℝ≥0) (hc : ∀ c, w (algebraMap AlgebraicNumbers3 Ω c) = s.v c)
    (hK : ∀ x ∈ K, ∃ c, w x = s.v c) : isValueCompatible s w := by
  refine ⟨hc, fun y => ?_⟩
  by_cases hy0 : w y = 0
  · exact ⟨0, by simp [hy0]⟩
  obtain ⟨n, hn, c, d, hd, h⟩ := exists_pow_valuation_eq_ratio (K := K) w (Algebra.IsAlgebraic.isAlgebraic y) hy0
  obtain ⟨c', hc'⟩ := hK _ c.2
  obtain ⟨d', hd'⟩ := hK _ d.2
  change w (d : Ω) ≠ 0 at hd
  change w y ^ n * w (d : Ω) = w (c : Ω) at h
  rw [hc', hd'] at h
  rw [hd'] at hd
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (c' / d') hn
  refine ⟨r, (pow_left_inj₀ zero_le zero_le hn.ne').1 ?_⟩
  rw [← map_pow s.v, hr, map_div₀, ← h, mul_div_cancel_right₀ _ hd]

public theorem compositum_gauss_extension : ValuationExtensionStep2 := by
  classical
  intro hF hFG F E Ω _ _ _ _ _ _ a b s g v u hP ⟨T, hT⟩ hu
  have hPAux := Compositum2.compositum_symm_holds _ _ _ _ _ _ _ _ hP
  set K₀ : IntermediateField AlgebraicNumbers3 F := adjoin AlgebraicNumbers3 (Set.range T) with hK₀
  set E' : IntermediateField AlgebraicNumbers3 Ω := adjoin AlgebraicNumbers3 (Set.range b ∪ a '' (K₀ : Set F))
  have hbMem : ∀ x, b x ∈ E' := fun x => subset_adjoin _ _ (Or.inl ⟨x, rfl⟩)
  have haMem : ∀ k : K₀, a k ∈ E' := fun k => subset_adjoin _ _ (Or.inr ⟨k, k.2, rfl⟩)
  let j₁ : E →+* E' := (b : E →+* Ω).codRestrict E' hbMem
  letI : Algebra E E' := j₁.toAlgebra
  haveI : IsScalarTower AlgebraicNumbers3 E E' := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    change algebraMap AlgebraicNumbers3 Ω c = b (algebraMap AlgebraicNumbers3 E c)
    exact (b.commutes c).symm)
  let β : K₀ →+* E' := ((a : F →+* Ω).comp (algebraMap K₀ F)).codRestrict E' haMem
  have hTMem : ∀ i, T i ∈ K₀ := fun i => subset_adjoin _ _ ⟨i, rfl⟩
  let T' : Fin g → E' := fun i => β ⟨T i, hTMem i⟩
  have hAevalMap : ∀ P : MvPolynomial (Fin g) E, algebraMap E' Ω (MvPolynomial.aeval T' P) =
      ∑ d ∈ P.support, b (P.coeff d) * a (∏ i ∈ d.support, T i ^ d i) := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    simp only [map_sum, map_mul, map_prod, map_pow]
    rfl
  have hLinIndep : LinearIndependent AlgebraicNumbers3 (fun d : Fin g →₀ ℕ => ∏ i ∈ d.support, T i ^ d i) := by
    have := (MvPolynomial.basisMonomials (Fin g) AlgebraicNumbers3).linearIndependent.map' (MvPolynomial.aeval T).toLinearMap
      (LinearMap.ker_eq_bot.2 hT.frame.basis.1)
    convert this using 1
    funext d
    simp [MvPolynomial.coe_basisMonomials, MvPolynomial.aeval_monomial, Finsupp.prod]
  have hind : AlgebraicIndependent E T' := by
    rw [algebraicIndependent_iff]
    intro P hP0
    let e := P.support.equivFin
    have hInj := hLinIndep.comp _ (Subtype.val_injective.comp e.symm.injective)
    rw [Fintype.linearIndependent_iff] at hInj
    have hCoeffSum : ∀ c : Fin P.support.card → AlgebraicNumbers3, ∑ j, algebraMap AlgebraicNumbers3 F (c j) *
        (∏ i ∈ (e.symm j : Fin g →₀ ℕ).support, T i ^ (e.symm j : Fin g →₀ ℕ) i) = 0 → ∀ j, c j = 0 :=
      fun c hc => hInj c (by simpa [Algebra.smul_def] using hc)
    have hl := hP.2.1 _ (fun j => ∏ i ∈ (e.symm j : Fin g →₀ ℕ).support, T i ^ (e.symm j : Fin g →₀ ℕ) i)
      (by
        letI : Algebra AlgebraicNumbers3 F := (algebraMap AlgebraicNumbers3 F).toAlgebra
        exact Fintype.linearIndependent_iff.2 fun c hc => hCoeffSum c (by
          simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hc))
    have h3 : ∑ j, b (P.coeff (e.symm j)) *
        a (∏ i ∈ (e.symm j : Fin g →₀ ℕ).support, T i ^ (e.symm j : Fin g →₀ ℕ) i) = 0 := by
      rw [e.symm.sum_comp (fun d : P.support =>
          b (P.coeff d) * a (∏ i ∈ (d : Fin g →₀ ℕ).support, T i ^ (d : Fin g →₀ ℕ) i)),
        Finset.sum_coe_sort P.support (fun d => b (P.coeff d) * a (∏ i ∈ d.support, T i ^ d i)), ← hAevalMap, hP0,
        map_zero]
    letI : Algebra E Ω := (b : E →+* Ω).toAlgebra
    have hz := Fintype.linearIndependent_iff.1 hl (fun j => P.coeff (e.symm j))
      (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h3)
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [MvPolynomial.coeff_zero]
    by_contra hd
    have h4 := hz (e ⟨d, MvPolynomial.mem_support_iff.2 hd⟩)
    simp only [Equiv.symm_apply_apply] at h4
    exact hd h4
  have htop : adjoin E (Set.range T') = ⊤ := by
    let Q : IntermediateField AlgebraicNumbers3 Ω := ((adjoin E (Set.range T')).restrictScalars AlgebraicNumbers3).map E'.val
    have haTMem : ∀ i, a (T i) ∈ Q := fun i => (IntermediateField.mem_map _).2
      ⟨T' i, (IntermediateField.mem_restrictScalars AlgebraicNumbers3).2 (subset_adjoin E _ ⟨i, rfl⟩), rfl⟩
    have hMapLe : K₀.map a ≤ Q := by
      rw [hK₀, IntermediateField.adjoin_map]
      exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact haTMem i)
    have hELeQ : E' ≤ Q := IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (by
        rintro _ ⟨x, rfl⟩
        exact (IntermediateField.mem_map _).2 ⟨algebraMap E E' x,
          (IntermediateField.mem_restrictScalars AlgebraicNumbers3).2 ((adjoin E (Set.range T')).algebraMap_mem x), rfl⟩)
      (by rintro _ ⟨k, hk, rfl⟩; exact hMapLe ⟨k, hk, rfl⟩))
    refine eq_top_iff.2 fun e _ => ?_
    obtain ⟨m, hm, hEq⟩ := (IntermediateField.mem_map _).1 (hELeQ e.2)
    have hME : m = e := Subtype.ext hEq
    rw [← hME]
    exact (IntermediateField.mem_restrictScalars AlgebraicNumbers3).1 hm
  obtain ⟨w, hw⟩ := hF.dual_imported_fact E E' g T' u hind htop
  have hAevalComm : ∀ P : MvPolynomial (Fin g) AlgebraicNumbers3,
      E'.val (MvPolynomial.aeval T' P) = a (MvPolynomial.aeval T P) := by
    intro P
    rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
    rfl
  have hValEq : ∀ P : MvPolynomial (Fin g) AlgebraicNumbers3, v (MvPolynomial.aeval T P) = w (MvPolynomial.aeval T' P) := by
    intro P
    rw [hT.auxiliaryValue2 P, ← MvPolynomial.aeval_map_algebraMap E, hw,
      MvPolynomial.support_map_of_injective _ (algebraMap AlgebraicNumbers3 E).injective]
    refine Finset.sup_congr rfl fun d _ => ?_
    rw [MvPolynomial.coeff_map, hu.1]
  have hValK : ∀ k : K₀, v (algebraMap K₀ F k) = w (β k) := by
    intro k
    obtain ⟨r, hr, q, hq, hk⟩ := IntermediateField.mem_adjoin_iff_div.1 k.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hq
    have hMemEval : ∀ P : MvPolynomial (Fin g) AlgebraicNumbers3, ∀ h : MvPolynomial.aeval T P ∈ K₀,
        β ⟨_, h⟩ = MvPolynomial.aeval T' P := fun P h => Subtype.ext (hAevalComm P).symm
    have hAllMem : ∀ P : MvPolynomial (Fin g) AlgebraicNumbers3, MvPolynomial.aeval T P ∈ K₀ := fun P =>
      IntermediateField.algebra_adjoin_le_adjoin AlgebraicNumbers3 _ (by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
    have hk' : k = ⟨_, hAllMem P⟩ / ⟨_, hAllMem Q⟩ := Subtype.ext (by rw [hk]; rfl)
    rw [hk']
    simp only [map_div₀, hMemEval]
    exact congrArg₂ (· / ·) (hValEq P) (hValEq Q)
  letI : Algebra K₀ E' := β.toAlgebra
  have hb : ∀ k, algebraMap E' Ω (β k) = a k := fun k => rfl
  have hb' : ∀ k, ((β k : E') : Ω) = a k := fun k => rfl
  have hcomp : IsCompositum2 (algebraMap K₀ F) (algebraMap K₀ E') (a : F →+* Ω) (algebraMap E' Ω) := by
    refine ⟨RingHom.ext fun k => rfl, fun n x hx => ?_, ?_⟩
    · letI := (a : F →+* Ω).toAlgebra
      rw [Fintype.linearIndependent_iff] at hx ⊢
      have key := Compositum2.compositum_coefficients_proof AlgebraicNumbers3 E F Ω b a K₀ hPAux n (fun j => algebraMap E' Ω (x j))
        (fun j => (x j).2)
        (fun c hc => funext fun j => hx c ((algebraMap E' Ω).injective (by
          rw [map_sum, map_zero]
          simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hb, hb'] using hc)) j)
      intro f hf
      exact congrFun (key f (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hf))
    · rw [eq_top_iff, ← hPAux.2.2]
      exact Subfield.closure_mono (Set.union_subset_union_right _ (by rintro _ ⟨x, rfl⟩; exact ⟨j₁ x, rfl⟩))
  haveI : FiniteDimensional K₀ F := hT.frame.basis.2
  have halg : Algebra.IsAlgebraic K₀ F := inferInstance
  obtain ⟨w', hwExt, hwProp⟩ := hF.dual_auxiliary_step K₀ F E' Ω (algebraMap K₀ F) (algebraMap K₀ E') a (algebraMap E' Ω) v w hcomp
    ⟨fun x => by obtain ⟨p, hp, h⟩ := halg.isAlgebraic x; exact ⟨p, hp, h⟩⟩ hValK
  have hu' : ∀ x, w' (b x) = u x := fun x => by
    rw [show b x = algebraMap E' Ω (algebraMap E E' x) from rfl, hwProp]
    exact gauss_valuation_algebraMap hw x
  have hEvalValRange : ∀ P : MvPolynomial (Fin g) E, ∃ c, w (MvPolynomial.aeval T' P) = s.v c := by
    intro P
    by_cases hP0 : P = 0
    · exact ⟨0, by simp [hP0]⟩
    obtain ⟨d, -, hd⟩ := gauss_aeval_eq_coeff_valuation hw hP0
    obtain ⟨c, hc⟩ := hu.2 (P.coeff d)
    exact ⟨c, hd.trans hc⟩
  have hValRange : ∀ x ∈ E', ∃ c, w' x = s.v c := by
    intro x hx
    have hx' : (⟨x, hx⟩ : E') ∈ adjoin E (Set.range T') := htop ▸ IntermediateField.mem_top
    obtain ⟨r, hr, q, hq, hk⟩ := IntermediateField.mem_adjoin_iff_div.1 hx'
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hq
    obtain ⟨c₁, h₁⟩ := hEvalValRange P
    obtain ⟨c₂, h₂⟩ := hEvalValRange Q
    refine ⟨c₁ / c₂, ?_⟩
    rw [show x = algebraMap E' Ω ⟨x, hx⟩ from rfl, hwProp, hk, map_div₀, map_div₀]
    exact congrArg₂ (· / ·) h₁ h₂
  have hAlgebraic10 : Algebra.IsAlgebraic E' Ω := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ Subfield.closure (Set.range (a : F →+* Ω) ∪ Set.range (algebraMap E' Ω)) := by
      rw [hcomp.2.2]
      exact Subfield.mem_top y
    refine mem_algebraicClosure_iff.1 ((Subfield.closure_le (t := (algebraicClosure E' Ω).toSubfield)).2 ?_ hy)
    rintro _ (⟨x, rfl⟩ | ⟨z, rfl⟩)
    · exact mem_algebraicClosure_iff'.2 ((Algebra.IsIntegral.isIntegral (R := K₀) x).map_of_comp_eq
        (algebraMap K₀ E') (a : F →+* Ω) rfl)
    · exact (algebraicClosure E' Ω).algebraMap_mem z
  have hwValid : isValueCompatible s w' := values_in_base_of_algebraic E' w' (fun c => by
      rw [← b.commutes c, hu', hu.1]) hValRange
  have hCompEq : segmentPoint w' a = v := Valuation.ext fun x => hwExt x
  have hwSpec : isGaussUnitVia b w' (a ∘ T) := by
    letI : Algebra E Ω := (b : E →+* Ω).toAlgebra
    intro P
    have hP : MvPolynomial.aeval (a ∘ T) P = algebraMap E' Ω (MvPolynomial.aeval T' P) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
      exact congrArg₂ (fun f t => MvPolynomial.eval₂ f t P) (RingHom.ext fun _ => rfl) (funext fun _ => rfl)
    rw [hP, hwProp, hw P]
    exact Finset.sup_congr rfl fun d _ => (hu' _).symm
  exact ⟨w', hwValid, hCompEq, Valuation.ext fun x => hu' x,
    hFG F E Ω a b s w' hwValid g T ⟨T, hCompEq ▸ hT⟩ hwSpec⟩

end ArithmeticCore.AbelianHeights2.Semistable2
