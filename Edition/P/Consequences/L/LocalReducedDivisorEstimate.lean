/- Reading edition
Combines local derivative and codimension-two estimates to bound reduced divisor
contributions at finite places using denominator clearing and logarithmic ratio
inequalities.
-/

module
public import P.Consequences.A.ArithmeticSmallnessClosure
public import P.Consequences.R.ReducedDivisorDerivativeDimensionBound
public import P.Consequences.N.NumberFieldPlaceEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Module MvPolynomial

namespace LocalReducedDivisorReduction

section Values
variable {K F : Type} [Field K] [Field F]

private lemma val_mul8 (z : ArithmeticCore.V.RationalPoint2 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [ArithmeticCore.V.RationalPoint2.val, hx, hy, mul_mem hx hy, dite_true, ← map_mul]
  rfl

private lemma val_one2 (z : ArithmeticCore.V.RationalPoint2 K F) : z.val 1 = 1 := by
  simp only [ArithmeticCore.V.RationalPoint2.val, one_mem, dite_true, ← map_one z.φ]
  rfl

private lemma val_ne_zero_of_inv_mem (z : ArithmeticCore.V.RationalPoint2 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x ≠ 0 := fun h =>
  one_ne_zero (by rw [← val_one2 z, ← mul_inv_cancel₀ h0, val_mul8 z hx hx', h, zero_mul] : (1 : F) = 0)

private lemma val_zero2 (z : ArithmeticCore.V.RationalPoint2 K F) : z.val 0 = 0 := by
  simp only [ArithmeticCore.V.RationalPoint2.val, zero_mem, dite_true, ← map_zero z.φ]
  rfl

private lemma val_nat_cast3 (z : ArithmeticCore.V.RationalPoint2 K F) (n : ℕ) : z.val (n : K) = n := by
  have h : (n : K) ∈ z.A := natCast_mem z.A n
  simp only [ArithmeticCore.V.RationalPoint2.val, h, dite_true]
  rw [show (⟨(n : K), h⟩ : z.A) = (n : z.A) from Subtype.ext (by simp), map_natCast]

private lemma aeval_mem_and_val_aeval9 {k σ : Type} [Field k] [Algebra k K] (z : ArithmeticCore.V.RationalPoint2 K F)
    (hk : ∀ c : k, algebraMap k K c ∈ z.A) {x : σ → K} (hx : ∀ l, x l ∈ z.A) (p : MvPolynomial σ k) :
    aeval x p ∈ z.A ∧
      z.val (aeval x p) = eval₂ (z.φ.comp ((algebraMap k K).codRestrict z.A hk)) (fun l => z.val (x l)) p := by
  set xA : σ → z.A := fun l => ⟨x l, hx l⟩
  have h1 : ((eval₂ ((algebraMap k K).codRestrict z.A hk) xA p : z.A) : K) = aeval x p := by
    rw [aeval_def]
    exact eval₂_comp_left z.A.subtype _ xA p
  have h2 := eval₂_comp_left z.φ ((algebraMap k K).codRestrict z.A hk) xA p
  have hWitness : ∀ y : z.A, z.val y = z.φ y := fun y => by simp [ArithmeticCore.V.RationalPoint2.val]
  refine ⟨h1 ▸ (eval₂ _ xA p).2, ?_⟩
  rw [← h1, hWitness, h2]
  exact congrArg (fun y => eval₂ _ y p) (funext fun l => (hWitness (xA l)).symm)

end Values

private lemma finite_place_eval_le_one {k F σ : Type} [Field k] [Field F] [NumberField F] (w : FinitePlace F)
    (φ : k →+* F) (p : MvPolynomial σ k) (y : σ → F) (hc : ∀ m, w (φ (p.coeff m)) ≤ 1) (hy : ∀ l, w (y l) ≤ 1) :
    w (eval₂ φ y p) ≤ 1 := by
  rw [MvPolynomial.eval₂_eq]
  refine SimultaneousNonintegrality.finite_place_sum_le w _ _ zero_le_one fun m _ => ?_
  rw [map_mul]
  have hMon : w (∏ l ∈ m.support, y l ^ m l) ≤ 1 := by
    rw [map_prod]
    exact Finset.prod_le_one₀ (fun l _ => apply_nonneg w _)
      fun l _ => by rw [map_pow]; exact pow_le_one₀ (apply_nonneg w _) (hy l)
  exact mul_le_one₀ (hc m) (apply_nonneg w _) hMon

private lemma exists_common_integral_multiplier {k : Type} [Field k] [NumberField k] (S : Finset k) :
    ∃ R : ℕ, 0 < R ∧ ∀ c ∈ S, IsIntegral ℤ ((R : k) * c) := by
  classical
  have hEstimate20 : ∀ n : ℕ, IsIntegral ℤ (n : k) := fun n => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := k) (x := (n : ℤ))
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S ha ih =>
    obtain ⟨R, hR, hRS⟩ := ih
    obtain ⟨d, hd, hda⟩ := SimultaneousNonintegrality.exists_pos_integral_multiple (F := k) a
    refine ⟨d * R, Nat.mul_pos hd hR, fun c hc => ?_⟩
    rcases Finset.mem_insert.1 hc with rfl | hc
    · have e : ((d * R : ℕ) : k) * c = (R : k) * ((d : k) * c) := by push_cast; ring
      rw [e]
      exact (hEstimate20 R).mul hda
    · have e : ((d * R : ℕ) : k) * c = (d : k) * ((R : k) * c) := by push_cast; ring
      rw [e]
      exact (hEstimate20 d).mul (hRS c hc)

private lemma exists_finite_place_log_correction {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {ι₀ : Type} [Finite ι₀]
    (P : ι₀ → Prop) (hFixedPair : F) (hf : hFixedPair ≠ 0) (g d : ι₀ → F) (hP : ∀ i, g i ≠ 0 → P i) (hg : ∀ i, w (g i) ≤ 1)
    (hgd : ∀ i, w (g i) ≤ w (d i)) (N : ℝ) (hN : 0 ≤ Real.log N) :
    ∃ c : Option {i // P i}, -Real.log (w hFixedPair) - Real.log N ≤
      -Real.log (⨆ j : Option ι₀, w (j.elim hFixedPair g)) +
        (Real.log (w (c.elim 1 fun β => d β.1 / hFixedPair)) -
          if ∃ _ : Unit, w (c.elim 1 fun _ => hFixedPair) ≠ 1 then Real.log N else 0) := by
  classical
  have hS : 0 < w hFixedPair := FinitePlace.pos_iff.2 hf
  have hbdd : BddAbove (Set.range fun j : Option ι₀ => w (j.elim hFixedPair g)) := (Set.finite_range _).bddAbove
  have hSM : w hFixedPair ≤ ⨆ j : Option ι₀, w (j.elim hFixedPair g) := le_ciSup hbdd none
  by_cases hc : ∃ i, w hFixedPair < w (g i)
  · obtain ⟨i, hi⟩ := hc
    have hMemSpan : w (g i) ≤ ⨆ j : Option ι₀, w (j.elim hFixedPair g) := le_ciSup hbdd (some i)
    obtain ⟨j₀, hjZero⟩ := exists_eq_ciSup_of_finite (f := fun j : Option ι₀ => w (j.elim hFixedPair g))
    cases j₀ with
    | none =>
      change w hFixedPair = _ at hjZero
      exact absurd hi (not_lt.2 (hMemSpan.trans hjZero.ge))
    | some i₀ =>
      change w (g i₀) = _ at hjZero
      have hMPos : 0 < ⨆ j : Option ι₀, w (j.elim hFixedPair g) := hS.trans (hi.trans_le hMemSpan)
      have hMAux4 : (⨆ j : Option ι₀, w (j.elim hFixedPair g)) ≤ w (d i₀) := by rw [← hjZero]; exact hgd i₀
      have hg0 : g i₀ ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hjZero
        linarith
      have hdNonneg : 0 < w (d i₀) := hMPos.trans_le hMAux4
      have hNonzero : w hFixedPair ≠ 1 := by
        have h1 := hi.trans_le hMemSpan
        rw [← hjZero] at h1
        exact (h1.trans_le (hg i₀)).ne
      refine ⟨some ⟨i₀, hP i₀ hg0⟩, ?_⟩
      have hif : ∃ _ : Unit, w hFixedPair ≠ 1 := ⟨(), hNonzero⟩
      simp only [Option.elim_some, hif, if_true, map_div₀]
      rw [Real.log_div hdNonneg.ne' hS.ne']
      have := Real.log_le_log hMPos hMAux4
      linarith
  · push_neg at hc
    have hMLe4 : (⨆ j : Option ι₀, w (j.elim hFixedPair g)) ≤ w hFixedPair := ciSup_le fun j => by
      cases j with
      | none => exact le_rfl
      | some i => exact hc i
    refine ⟨none, ?_⟩
    simp only [Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const, if_false, sub_zero,
      zero_add, add_zero]
    rw [le_antisymm hMLe4 hSM]
    linarith

open Classical in
private lemma place_log_jacobian_sum_eq_finset_sum {F B ι₀ : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → ι₀ → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (c : FinitePlace F → Option B) (hc : ∀ w ∉ T, c w = none) :
    ArithmeticCore.V.placeLogSum j u (fun _ => none) c =
      ∑ w ∈ T, (Real.log (w (j (c w))) -
        if ∃ i, w (u (c w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
  classical
  rw [ArithmeticCore.V.placeLogSum]
  simp only [hj, map_one, Real.log_one, mul_zero, Finset.sum_const_zero, zero_add]
  refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
  by_contra hTEstimate
  apply hw
  simp [hc w hTEstimate, hj, hu]

end LocalReducedDivisorReduction

open LocalReducedDivisorReduction in
theorem local_reduced_divisor_reduction : LocalReducedDivisorReduction := by
  classical
  intro hLocalAux2 codim_bound_aux k _ _ r ι ρ hρ ω K _ _ o ξ Φ homogeneous_eq_span_variable_pow b hb hXiAux2 s hs hMemRadical
  set x : Fin (r + 1) → K := fun l => ξ l / ξ b
  set f : K := aeval x s
  obtain ⟨h, hh⟩ := nonempty_lift_int Φ hb
  let δ : Fin Φ.n → Derivation k (MvPolynomial (Fin (r + 1)) k) (MvPolynomial (Fin (r + 1)) k) :=
    fun i => polynomialVectorField (h i)
  have hδ : ∀ i y, aeval x (δ i y) = Φ.D i (aeval x y) := fun i y => aeval_polynomial_vector_field (Φ.D i) (hh i) y
  obtain ⟨R, hRBound, hR⟩ := exists_common_integral_multiplier
    (Finset.univ.biUnion fun i => (δ i s).support.image fun m => (δ i s).coeff m)
  have hWeighted2 : ∀ i m, IsIntegral ℤ ((R : k) * (δ i s).coeff m) := by
    intro i m
    by_cases hm : m ∈ (δ i s).support
    · exact hR _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩)
    · rw [MvPolynomial.notMem_support_iff.1 hm, mul_zero]
      exact isIntegral_zero
  have hRBound2 : (R : k) ≠ 0 := by exact_mod_cast hRBound.ne'
  let τ : Option (Fin Φ.n) → MvPolynomial (Fin (r + 1)) k := fun j => j.elim s fun i => C (R : k) * δ i s
  have hcodim : ∀ (L : Type) [Field L] [Algebra k L] (x' : Fin (r + 1) → L), SpecializesPolynomialRelations k x x' →
      (∀ j, aeval x' (τ j) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x')) + 2 ≤ Φ.n := by
    intro L _ _ x' hx' h0
    refine trdeg_add_two_le_of_derivatives_vanish hρ Φ hb hXiAux2 hh hs hMemRadical L x' hx' (h0 none) fun i => ?_
    have e := h0 (some i)
    simp only [τ, Option.elim_some, map_mul, aeval_C] at e
    exact (mul_eq_zero.1 e).resolve_left ((map_ne_zero (algebraMap k L)).2 hRBound2)
  have h₁ := codim_bound_aux k r ι ρ hρ ω K o ξ Φ homogeneous_eq_span_variable_pow b hb hXiAux2 (Option (Fin Φ.n)) τ hcodim
  have h₂ := hLocalAux2 k r ι ρ hρ ω K o ξ Φ {i : Fin Φ.n // Φ.D i f ≠ 0} (fun _ => f) Subtype.val fun β => β.2
  refine (h₁.add h₂).mono ({f, f⁻¹} ∪ (Finset.univ.image fun i => Φ.D i f) ∪ Finset.univ.image x) 0
    fun d => ⟨0, fun F _ _ _ z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hfA : f ∈ z.A := hz f (by simp)
  have hInvMem19 : f⁻¹ ∈ z.A := hz f⁻¹ (by simp)
  have hDA : ∀ i, Φ.D i f ∈ z.A := fun i => hz _ (by simp)
  have hxA : ∀ l, x l ∈ z.A := fun l => hz _ (by simp)
  have hfz : z.val f ≠ 0 := val_ne_zero_of_inv_mem z hfA hInvMem19 hs
  have hRA : ((R : ℕ) : K) ∈ z.A := natCast_mem z.A R
  have hτ : ∀ i, aeval x (τ (some i)) = (R : K) * Φ.D i f := by
    intro i
    simp only [τ, Option.elim_some, map_mul, aeval_C, map_natCast, hδ, f]
  have hg : ∀ i, z.val (aeval x (τ (some i))) = (R : F) * z.val (Φ.D i f) := by
    intro i
    rw [hτ, val_mul8 z hRA (hDA i), val_nat_cast3]
  have hinv : z.val f⁻¹ = (z.val f)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← val_mul8 z hfA hInvMem19, mul_inv_cancel₀ hs, val_one2])
  have hzDist : ∀ i, z.val (Φ.D i f / f) = z.val (Φ.D i f) / z.val f := by
    intro i
    rw [div_eq_mul_inv, val_mul8 z (hDA i) hInvMem19, hinv, div_eq_mul_inv]
  have key : ∀ w ∈ T, ∃ c : Option {i : Fin Φ.n // Φ.D i f ≠ 0},
      -Real.log (w (z.val f)) - Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        -Real.log (⨆ j, w (z.val (aeval x (τ j)))) +
          (Real.log (w (c.elim 1 fun β => z.val (Φ.D β.1 f / f))) -
            if ∃ _ : Unit, w (c.elim 1 fun _ => z.val f) ≠ 1 then
              Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w hw
    have hP : ∀ i, z.val (aeval x (τ (some i))) ≠ 0 → Φ.D i f ≠ 0 := by
      intro i hgi hD
      apply hgi
      rw [hg, hD, val_zero2, mul_zero]
    have hg1 : ∀ i, w (z.val (aeval x (τ (some i)))) ≤ 1 := by
      intro i
      rw [(aeval_mem_and_val_aeval9 z hk hxA _).2]
      refine finite_place_eval_le_one w _ _ _ (fun m => ?_) fun l => hT w hw l
      simp only [τ, Option.elim_some, coeff_C_mul]
      refine SimultaneousNonintegrality.finite_place_le_one_of_is_integral5 w ?_
      exact (hWeighted2 i m).map (z.φ.comp ((algebraMap k K).codRestrict z.A hk)).toIntAlgHom
    have hgd : ∀ i, w (z.val (aeval x (τ (some i)))) ≤ w (z.val (Φ.D i f)) := by
      intro i
      rw [hg, map_mul]
      have hw1 : w (R : F) ≤ 1 := SimultaneousNonintegrality.finite_place_le_one_of_is_integral5 w
        (by simpa using isIntegral_algebraMap (R := ℤ) (A := F) (x := (R : ℤ)))
      exact mul_le_of_le_one_left (apply_nonneg w _) hw1
    obtain ⟨c, hc⟩ := exists_finite_place_log_correction w (fun i => Φ.D i f ≠ 0) (z.val f) hfz
      (fun i => z.val (aeval x (τ (some i)))) (fun i => z.val (Φ.D i f)) hP hg1 hgd
      (Ideal.absNorm w.maximalIdeal.asIdeal) (Real.log_natCast_nonneg _)
    refine ⟨c, ?_⟩
    have e1 : (fun j => w (z.val (aeval x (τ j)))) =
        fun j : Option (Fin Φ.n) => w (j.elim (z.val f) fun i => z.val (aeval x (τ (some i)))) := by
      funext j
      cases j <;> rfl
    have e2 : (c.elim 1 fun β => z.val (Φ.D β.1 f / f)) = c.elim 1 fun β => z.val (Φ.D β.1 f) / z.val f := by
      cases c <;> simp [hzDist]
    rw [e1, e2]
    exact hc
  choose! c hc using key
  refine ⟨_, ⟨_, _, ⟨T, hT, rfl⟩, ⟨fun _ => none, fun w => if w ∈ T then c w else none, rfl⟩, le_rfl⟩, ?_⟩
  simp only [zero_mul, add_zero]
  rw [ht, place_log_jacobian_sum_eq_finset_sum _ _ (by simp) (by simp) T _ fun w hw => by simp [hw], ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun w hw => by simpa only [hw, if_true] using hc w hw

end ArithmeticResults.LogCotangent2
