/- Reading edition
Bounds a truncated count using a polynomial factor and the numerator support of its
cofactor, then combines evaluation and root height estimates with rational polynomial
covers.
-/

module
public import P.Consequences.P.PolynomialHeightAndGapEstimateInputs
public import P.Consequences.N.NumeratorPrimeSupportHeightBound

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain Real Module Polynomial StatementData ArithmeticCore.V.Vojta

variable {F : Type} [Field F] [NumberField F]

private lemma trunc_count_le_of_eval_factorization {f : ℚ[X]} {P q : F[X]} {x : F}
    (hf : aeval x f = P.eval x * q.eval x) (hP : P.eval x ≠ 0) (hq : q.eval x ≠ 0) :
    truncCount2 f x ≤ polynomialPrimeSum P x + logNumeratorSupport (q.eval x) := by
  classical
  let A : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hA (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ A v := log_natCast_nonneg _
  let s := valuationSupport x ∪ valuationSupport (P.eval x) ∪ valuationSupport (q.eval x)
  have hMemOfValXGtOne (v : HeightOneSpectrum (𝓞 F)) (h : 1 < v.valuation F x) : v ∈ s := by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h
    simp [s, (mem_valuationSupport_iff hx0).2 h.ne']
  have hMemOfValEvalLtOne (v : HeightOneSpectrum (𝓞 F)) (h : v.valuation F (P.eval x) < 1) : v ∈ s := by
    simp [s, (mem_valuationSupport_iff hP).2 h.ne]
  have hzero' (v : HeightOneSpectrum (𝓞 F)) (h : v.valuation F (q.eval x) < 1) : v ∈ s := by
    simp [s, (mem_valuationSupport_iff hq).2 h.ne]
  have hfin (Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : ∀ v, Q v → v ∈ s) :
      Function.HasFiniteSupport fun v => ∑ᶠ (_ : Q v), A v := by
    refine s.finite_toSet.subset fun v hValCondition => ?_
    by_contra h
    have : IsEmpty (Q v) := ⟨fun hv' => h (hQ v hv')⟩
    exact hValCondition (finsum_of_isEmpty _)
  have key (v : HeightOneSpectrum (𝓞 F))
      (h : 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1) :
      (1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1) ∨ v.valuation F (q.eval x) < 1 := by
    rw [hf, map_mul] at h
    by_contra hc
    push Not at hc
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := hc
    rcases h with h | h
    · exact absurd h (not_lt.2 h₁)
    · exact absurd h (not_lt.2 (one_le_mul h₂ h₃))
  have hT := hfin (fun v => 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1)
    fun v h => (key v h).elim (fun h' => h'.elim (hMemOfValXGtOne v) (hMemOfValEvalLtOne v)) (hzero' v)
  have hD := hfin (fun v => 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1)
    fun v h => h.elim (hMemOfValXGtOne v) (hMemOfValEvalLtOne v)
  have hFiniteSmallValEval := hfin (fun v => v.valuation F (q.eval x) < 1) hzero'
  have hFinsumValBound (v : HeightOneSpectrum (𝓞 F)) :
      ∑ᶠ (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1), A v ≤
        ∑ᶠ (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1), A v +
          ∑ᶠ (_ : v.valuation F (q.eval x) < 1), A v := by
    simp only [finsum_eq_if]
    split_ifs <;> first
      | linarith [hA v]
      | (rcases key v ‹_› with h | h <;> contradiction)
  rw [truncCount2, polynomialPrimeSum, logNumeratorSupport, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← finsum_add_distrib hD hFiniteSmallValEval]
  exact finsum_le_finsum hT (hD.add hFiniteSmallValEval) hFinsumValBound

private lemma cover_error_bounds_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    (G (G g) + 1) ^ 2 + G (G g) ≤ G' g ∧
      G (G g) * (2 * (G (G g) + 1) * G (G g) + 1) ≤ G' g := by
  have hh : G (G g) ≤ G^[2] g := le_rfl
  have h₀ := hG.1.add_le_iterate 2 g
  have h₁ : 1 ≤ G^[2] g := by omega
  have h₂ : 2 ≤ G^[2] g := by omega
  have h₃ : G (G g) + 1 ≤ G^[3] g := hG.1.val_add_le hh h₁
  have h₄ : (G (G g) + 1) ^ 2 ≤ G^[4] g := hG.1.twice_pow_le h₃ (hG.1.up h₂ (by norm_num))
  have h₅ : (G (G g) + 1) ^ 2 + G (G g) ≤ G^[5] g := hG.1.val_add_le h₄ (hG.1.up hh (by norm_num))
  have h₆ : 2 * (G (G g) + 1) ≤ G^[4] g := hG.1.val_prod_le_add (hG.1.up h₂ (by norm_num)) h₃
  have h₇ : 2 * (G (G g) + 1) * G (G g) ≤ G^[5] g := hG.1.val_prod_le_add h₆ (hG.1.up hh (by norm_num))
  have h₈ : 2 * (G (G g) + 1) * G (G g) + 1 ≤ G^[6] g :=
    hG.1.val_add_le h₇ (hG.1.up h₁ (by norm_num))
  have h₉ : G (G g) * (2 * (G (G g) + 1) * G (G g) + 1) ≤ G^[7] g :=
    hG.1.val_prod_le_add (hG.1.up hh (by norm_num)) h₈
  exact ⟨hG.le h₅ (by norm_num), hG.le h₉ (by norm_num)⟩

theorem derive_field_truncated_count_bound : PolynomialGapFromIntegerGap := by
  intro G G' hG hGrowthCondition hRoot hint hKappaBound F _ _ g₀ hF hFieldCondition g P hg hP hsep x hx
  have hGLeApply : g ≤ G g := (hG.1.lowerTail g).le
  have hApplyLeTwice : G g ≤ G (G g) := (hG.1.lowerTail (G g)).le
  have hinj : Function.Injective (Int.castRingHom F) := RingHom.injective_int _
  obtain ⟨f, hf, hFBound, q, hfq⟩ := hint g F P (hF.trans hg) hP hsep
  have hQNeZero : q ≠ 0 := by
    rintro rfl
    rw [mul_zero, Polynomial.map_eq_zero_iff hinj] at hfq
    exact hFBound.ne_zero (by rw [hfq, Polynomial.map_zero])
  have hDegreeMapEqSum : (f.map (Int.castRingHom ℚ)).natDegree = P.natDegree + q.natDegree := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _),
      ← natDegree_map_eq_of_injective hinj f, hfq, natDegree_mul hsep.ne_zero hQNeZero]
  have heval (y : F) : aeval y (f.map (Int.castRingHom ℚ)) = P.eval y * q.eval y := by
    rw [← eval_mul, ← hfq, eval_map, aeval_def, eval₂_map,
      RingHom.ext_int ((algebraMap ℚ F).comp (Int.castRingHom ℚ)) (Int.castRingHom F)]
  have hProductBound : PolynomialHeightBound (G g) (P * q) := by
    rw [← hfq]
    refine ⟨natDegree_map_le.trans hf.1, fun k => ?_⟩
    rw [coeff_map, eq_intCast, ht_intCast2]
    have h₁ : |((f.coeff k : ℤ) : ℝ)| ≤ G g := by exact_mod_cast hf.2 k
    have h₂ : (1 : ℝ) ≤ G g := by
      have := hG.1.add_two_le_growth g
      exact_mod_cast (by omega : 1 ≤ G g)
    exact (Real.log_le_self (by positivity)).trans (max_le h₁ h₂)
  have hq := hKappaBound (G g) F P q hsep.ne_zero (hP.mono hGLeApply) hProductBound
  have hx0 := ht_nonneg x
  have hε : 1 / ((G g : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := by
    gcongr
  have hε₀ : 0 ≤ 1 / ((g : ℝ) + 1) := by positivity
  have hEvalSumNonneg : 0 ≤ polynomialPrimeSum P x :=
    div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have hC₁ : ((G (G g) : ℝ) + 1) ^ 2 + G (G g) ≤ G' g := by
    exact_mod_cast (cover_error_bounds_le_lift hG g).1
  have hC₂ : (G (G g) : ℝ) * (2 * (G (G g) + 1) * G (G g) + 1) ≤ G' g := by
    exact_mod_cast (cover_error_bounds_le_lift hG g).2
  by_cases hqEvalNe3 : q.eval x = 0
  · have hxh := hRoot F F q (G (G g)) (G (G g)) x hQNeZero hq.1 hq.2 (by simpa using hqEvalNe3)
    have hdP : (P.natDegree : ℝ) ≤ G (G g) := by exact_mod_cast hP.1.trans (hGLeApply.trans hApplyLeTwice)
    calc ((P.natDegree : ℝ) - 1 - 1 / ((g : ℝ) + 1)) * ht x ≤ P.natDegree * ht x :=
          mul_le_mul_of_nonneg_right (by linarith) hx0
      _ ≤ G (G g) * (2 * (G (G g) + 1) * G (G g) + 1) := by
          refine mul_le_mul hdP (by exact_mod_cast hxh) hx0 (Nat.cast_nonneg _)
      _ ≤ polynomialPrimeSum P x + G' g := by linarith
  have h₁ := hFieldCondition (G g) f (hg.trans hGLeApply) hf hFBound x (by rw [heval]; exact mul_ne_zero hx hqEvalNe3)
  rw [hDegreeMapEqSum, Nat.cast_add] at h₁
  have h₂ := trunc_count_le_of_eval_factorization (heval x) hx hqEvalNe3
  have h₃ := log_numerator_support_le_height F (q.eval x) hqEvalNe3
  have h₄ := hGrowthCondition F q q.natDegree (G (G g)) x le_rfl hq.2
  have hDegreeQLeTwice : (q.natDegree : ℝ) ≤ G (G g) := by exact_mod_cast hq.1
  have h₅ : ((q.natDegree : ℝ) + 1) * ((G (G g) : ℝ) + 1) ≤ ((G (G g) : ℝ) + 1) ^ 2 := by
    rw [sq]
    gcongr
  have h₆ := mul_le_mul_of_nonneg_right hε hx0
  linarith

end ArithmeticResults.HomogeneousMap
