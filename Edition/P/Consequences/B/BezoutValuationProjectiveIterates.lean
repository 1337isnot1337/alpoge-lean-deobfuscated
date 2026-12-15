/- Reading edition
Evaluates dehomogenized iterate forms of a projective map at affine points and uses Bézout
identities with integral coefficients to decide which places support iterates, assembling
a preimage support bound.
-/

module

public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions
public import P.Consequences.P.ProjectiveIteratesAndCoprimeFibers
public import P.Consequences.I.IterateFormsEvaluationProof

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain StatementData ArithmeticCore.V.Vojta ProjectiveDynamics

variable {F : Type} [Field F]

private theorem valuation_eval_le_one [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {p : Polynomial F} (hp : ∀ k, v.valuation F (p.coeff k) ≤ 1) {x : F}
    (hx : v.valuation F x ≤ 1) :
    v.valuation F (p.eval x) ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  refine (v.valuation F).map_sum_le fun k _ => ?_
  rw [Valuation.map_mul, Valuation.map_pow]
  exact mul_le_one' (hp k) (pow_le_one' hx k)

private theorem eval_dehomogenize_diff_form {d : ℕ} (f : ProjectiveDynamics F d) (β a : F) (s : ℕ) :
    (dehomogenize4 (f.preimageForm β s)).eval a =
      (f.apply^[s] ![a, 1]) 0 - β * (f.apply^[s] ![a, 1]) 1 := by
  simp [iterate_forms_evaluation F d f s, eval_dehomogenize_one, preimageForm]

private theorem eval_dehomogenize_second_coord {d : ℕ} (f : ProjectiveDynamics F d) (a : F) (s : ℕ) :
    (dehomogenize4 (f.iterateForms s 1)).eval a = (f.apply^[s] ![a, 1]) 1 := by
  simp [iterate_forms_evaluation F d f s, eval_dehomogenize_one]

private theorem supported_of_factor_bezout {d : ℕ} (f : ProjectiveDynamics F d) (β : F) (i : ℕ)
    {P q a b : Polynomial F} (hq : dehomogenize4 (f.preimageForm β i) = P * q)
    (hab : a * dehomogenize4 (f.preimageForm β i) + b * dehomogenize4 (f.iterateForms i 1) = 1)
    [NumberField F] {v : HeightOneSpectrum (𝓞 F)} (ha : ∀ k, v.valuation F (a.coeff k) ≤ 1)
    (hb : ∀ k, v.valuation F (b.coeff k) ≤ 1) (hqv : ∀ k, v.valuation F (q.coeff k) ≤ 1)
    {x : F} (hx : v.valuation F x ≤ 1) (hPx : v.valuation F (P.eval x) < 1) :
    IsValuationCloseTo v β (f.apply^[i] ![x, 1]) := by
  have hTAux2 : v.valuation F ((dehomogenize4 (f.preimageForm β i)).eval x) < 1 := by
    rw [hq, Polynomial.eval_mul, Valuation.map_mul]
    exact (mul_le_of_le_one_right' (valuation_eval_le_one hqv hx)).trans_lt hPx
  have hMatVec : 1 ≤ v.valuation F ((dehomogenize4 (f.iterateForms i 1)).eval x) := by
    have h1 := congrArg (fun p => v.valuation F (p.eval x)) hab
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, map_one] at h1
    have h2 := Valuation.map_add (v.valuation F) (a.eval x * (dehomogenize4 (f.preimageForm β i)).eval x)
      (b.eval x * (dehomogenize4 (f.iterateForms i 1)).eval x)
    rw [h1, le_max_iff, Valuation.map_mul, Valuation.map_mul] at h2
    rcases h2 with h | h
    · exact absurd h
        (not_le.2 ((mul_le_of_le_one_left' (valuation_eval_le_one ha hx)).trans_lt hTAux2))
    · exact h.trans (mul_le_of_le_one_left' (valuation_eval_le_one hb hx))
  rw [IsValuationCloseTo, ← eval_dehomogenize_diff_form, ← eval_dehomogenize_second_coord]
  exact hTAux2.trans_le hMatVec

private theorem not_supported_of_bezout_unit {d : ℕ} (f : ProjectiveDynamics F d) (β : F) (s : ℕ)
    {P u w : Polynomial F} (huw : u * P + w * dehomogenize4 (f.preimageForm β s) = 1)
    [NumberField F] {v : HeightOneSpectrum (𝓞 F)} (hu : ∀ k, v.valuation F (u.coeff k) ≤ 1)
    (hw : ∀ k, v.valuation F (w.coeff k) ≤ 1)
    (hB : ∀ k, v.valuation F ((dehomogenize4 (f.iterateForms s 1)).coeff k) ≤ 1)
    {x : F} (hx : v.valuation F x ≤ 1) (hPx : v.valuation F (P.eval x) < 1) :
    ¬ IsValuationCloseTo v β (f.apply^[s] ![x, 1]) := by
  intro hm
  rw [IsValuationCloseTo, ← eval_dehomogenize_diff_form, ← eval_dehomogenize_second_coord] at hm
  have hT := hm.trans_le (valuation_eval_le_one hB hx)
  have key : v.valuation F (u.eval x * P.eval x +
      w.eval x * (dehomogenize4 (f.preimageForm β s)).eval x) < 1 :=
    (v.valuation F).map_add_lt
      (by
        rw [Valuation.map_mul]
        exact (mul_le_of_le_one_left' (valuation_eval_le_one hu hx)).trans_lt hPx)
      (by
        rw [Valuation.map_mul]
        exact (mul_le_of_le_one_left' (valuation_eval_le_one hw hx)).trans_lt hT)
  rw [← Polynomial.eval_mul, ← Polynomial.eval_mul, ← Polynomial.eval_add, huw,
    Polynomial.eval_one, map_one] at key
  exact lt_irrefl _ key

private theorem triple_iterate_product_le_eightfold_iterate {G : ℕ → ℕ} (hG : Good G) (g : ℕ) :
    2 * ((3 * g + 3) * (G (G (G g)) + 1)) * G (G (G g)) ≤ G^[8] g := by
  have h3 : G (G (G g)) ≤ G^[3] g := le_rfl
  have hc : ∀ j, 2 ≤ j → 3 ≤ G^[j] g := fun j hj =>
    le_trans (by norm_num) (hG.up (hG.thousand_le_iterate g) hj)
  have h4 : 3 * g ≤ G^[4] g := hG.val_prod_le_add (hc 3 (by norm_num)) (hG.le_growth_iterate 3 g)
  have h5 : 3 * g + 3 ≤ G^[5] g := hG.val_add_le h4 (hc 4 (by norm_num))
  have hFiveBound : G (G (G g)) + 1 ≤ G^[5] g :=
    hG.val_add_le (hG.up h3 (by norm_num)) (le_trans (by norm_num) (hc 4 (by norm_num)))
  have h7 : 2 * ((3 * g + 3) * (G (G (G g)) + 1)) ≤ G^[7] g :=
    hG.val_prod_le_add (le_trans (by norm_num) (hc 6 (by norm_num))) (hG.val_prod_le_add h5 hFiveBound)
  exact hG.val_prod_le_add h7 (hG.up h3 (by norm_num))

theorem projective_preimage_support_bound : NewFactorPrimeTransferReduction := by
  intro G G' hL hCountable hNe hLimitAux hDiv hBezoutAux hDecompose3 g F _ _ d f β i P hd hf hβ hi hP
  classical
  have hG := hL.1
  have hgGrowth : G g ≤ G (G g) := (hG.lowerTail _).le
  have hGGLe : G (G g) ≤ G (G (G g)) := (hG.lowerTail _).le
  have hT : ∀ s ≤ i, PolynomialHeightBound (G g) (dehomogenize4 (f.preimageForm β s)) ∧
      PolynomialHeightBound (G g) (dehomogenize4 (f.iterateForms s 1)) := fun s hs =>
    hLimitAux g F d f β s hf hβ (hs.trans hi)
  have hPb : PolynomialHeightBound (G (G g)) P :=
    hDiv (G g) F _ P (hNe F d f β i hd) (hT i le_rfl).1 hP.1 hP.2.2.1
  obtain ⟨q, hq⟩ := hP.2.2.1
  have hqb : PolynomialHeightBound (G (G (G g))) q :=
    hDecompose3 (G (G g)) F P q hP.1.ne_zero hPb (by rw [← hq]; exact (hT i le_rfl).1.mono hgGrowth)
  obtain ⟨a, b, ha, hb, hab⟩ := hBezoutAux (G g) F _ _ (hT i le_rfl).1 (hT i le_rfl).2
    (isCoprime_preimage_denominator f β i)
  choose u w hu hw huw using fun s : Fin i =>
    hBezoutAux (G (G g)) F P _ hPb ((hT s s.2.le).1.mono hgGrowth) (hP.2.2.2 s s.2)
  let L : Finset (Polynomial F) := {q, a, b} ∪ Finset.univ.image u ∪ Finset.univ.image w ∪
    Finset.univ.image fun s : Fin i => dehomogenize4 (f.iterateForms s 1)
  have hLUpper : ∀ p ∈ L, PolynomialHeightBound (G (G (G g))) p := by
    intro p hp
    simp only [L, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and] at hp
    rcases hp with (((rfl | rfl | rfl) | ⟨s, rfl⟩) | ⟨s, rfl⟩) | ⟨s, rfl⟩
    · exact hqb
    · exact ha.mono hGGLe
    · exact hb.mono hGGLe
    · exact hu s
    · exact hw s
    · exact (hT s s.2.le).2.mono (hgGrowth.trans hGGLe)
  have hCardLe3g : L.card ≤ 3 * g + 3 := by
    have himage {ι : Type} (e : Fin i → ι) [DecidableEq ι] :
        (Finset.univ.image e).card ≤ i :=
      Finset.card_image_le.trans (by simp)
    have h0 : ({q, a, b} : Finset (Polynomial F)).card ≤ 3 := Finset.card_le_three
    have h1 := himage u
    have h2 := himage w
    have h3 := himage fun s : Fin i => dehomogenize4 (f.iterateForms s 1)
    calc L.card ≤ ({q, a, b} : Finset (Polynomial F)).card + (Finset.univ.image u).card +
          (Finset.univ.image w).card +
          (Finset.univ.image fun s : Fin i => dehomogenize4 (f.iterateForms s 1)).card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
      _ ≤ 3 * g + 3 := by omega
  set M := G (G (G g)) with hM
  let Y : Finset F := L.biUnion fun p => (Finset.range (M + 1)).image p.coeff
  have hY : ∀ y ∈ Y, ht y ≤ (M : ℝ) := by
    intro y hy
    obtain ⟨p, hp, k, -, rfl⟩ : ∃ p ∈ L, ∃ k ∈ Finset.range (M + 1), p.coeff k = y := by
      simpa [Y] using hy
    exact (hLUpper p hp).2 k
  have hYCard : Y.card ≤ (3 * g + 3) * (M + 1) :=
    (Finset.card_biUnion_le_card_mul L _ (M + 1) fun p _ =>
      Finset.card_image_le.trans (Finset.card_range _).le).trans
      (Nat.mul_le_mul_right _ hCardLe3g)
  obtain ⟨S, hS, hSApply⟩ := hCountable F Y M hY
  refine ⟨hPb.mono (hL.le (i := 2) le_rfl (by norm_num)), S, ?_, ?_⟩
  · have hN : 2 * Y.card * M ≤ G' g := hL.le
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hYCard)).trans (triple_iterate_product_le_eightfold_iterate hG g))
      (by norm_num)
    exact hS.trans (by exact_mod_cast hN)
  intro v hWitness x hx hPx
  have hint : ∀ p ∈ L, ∀ k, v.valuation F (p.coeff k) ≤ 1 := by
    intro p hp k
    by_cases h0 : p.coeff k = 0
    · simp [h0]
    have hk : k ≤ M := (Polynomial.le_natDegree_of_ne_zero h0).trans (hLUpper p hp).1
    refine (hSApply v hWitness _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2
      ⟨k, Finset.mem_range.2 (by omega), rfl⟩⟩) h0).le
  refine ⟨supported_of_factor_bezout f β i hq hab (hint a (by simp [L])) (hint b (by simp [L]))
    (hint q (by simp [L])) hx hPx, fun s hs => ?_⟩
  refine not_supported_of_bezout_unit f β s (huw ⟨s, hs⟩) (hint _ ?_) (hint _ ?_) (hint _ ?_) hx hPx
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩)))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩))
  · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨s, hs⟩, Finset.mem_univ _, rfl⟩)

end ArithmeticResults.HomogeneousMap
