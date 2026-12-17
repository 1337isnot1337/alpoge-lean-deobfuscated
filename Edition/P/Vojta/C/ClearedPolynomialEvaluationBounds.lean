/- Reading edition
Bounds rational polynomial evaluations after clearing denominators using coefficient sums
and coordinate heights, then feeds those estimates into a Siegel vanishing step: a small
nonzero integer vector annihilates the derivation values. Warning: `hIndexJ` has no index
pair and carries two meanings here, `0 ≤ J` in one lemma and `G' g ≤ J` in the main proof.
The name `boundC2` also carries two meanings, an iterate bound and the quantity
`g + 1 + G g * g` itself.
-/

module
public import P.Vojta.P.PreliminaryHeightHypothesisStatements
public import P.Vojta.S.SmallAuxiliaryRelationsForDerivatives
public import P.Arithmetic.L.LocalPointEvaluationArithmetic
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Main9
open StatementData Module ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria ArithmeticCore.V.Main7.stages2
open ArithmeticCore.V.AbcCriteria.Main9 (generated_app power2)
open ArithmeticCore.V.AbcCriteria.Main9.sourceSiegel

private theorem bounded_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize2 g y x) (hg : g ≤ g') : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, bounded_mono hb hg, he⟩

private theorem ht_rat_nonneg (q : ℚ) : 0 ≤ ht q := by
  rw [rat_ht_eq_log_max_num_den2]; exact Real.log_natCast_nonneg _

private theorem admissible_mono {X : GaussianRayAgreement} {g g' e e' : ℕ} {J : ℝ} (h : X.Admissible4 g e J) (hg : g ≤ g')
    (he : e' ≤ e) : X.Admissible4 g' e' J := by
  unfold GaussianRayAgreement.Admissible4 GaussianRayAgreement.Size2 GaussianRayAgreement.CoordinateHeightBound GaussianRayAgreement.SmallHeight at h ⊢
  obtain ⟨hs, hT, hBounds, hgen⟩ := h
  have hIndexJ : (0 : ℝ) ≤ J := (Nat.cast_nonneg e).trans hBounds.1
  have hgLe : (g : ℝ) ≤ g' := by exact_mod_cast hg
  have heR : (e' : ℝ) ≤ e := by exact_mod_cast he
  refine ⟨⟨hs.indep, hs.base, hs.top, hs.card_le.trans hg, fun j => alg_of_size_mono2 (hs.size.1 j) hg,
    fun l => alg_of_size_mono2 (hs.size.2.1 l) hg, fun i => alg_of_size_mono2 (hs.size.2.2 i) hg⟩,
    ⟨fun l => (hT.1 l).trans (mul_le_mul_of_nonneg_right hgLe hIndexJ),
      fun i => (hT.2 i).trans (mul_le_mul_of_nonneg_right hgLe hIndexJ)⟩,
    ⟨heR.trans hBounds.1, fun k => (mul_le_mul_of_nonneg_right heR (ht_rat_nonneg _)).trans (hBounds.2 k)⟩,
    fun f hf => hgen f (alg_of_size_mono2 hf he)⟩

private theorem aeval_mem_and_val_aeval {K : Type} [Field K] (z : RationalPoint2 K ℚ) {N : ℕ} (u : Fin N → K)
    (hu : ∀ l, u l ∈ z.A) (P : MvPolynomial (Fin N) ℤ) :
    MvPolynomial.aeval u P ∈ z.A ∧
      z.val (MvPolynomial.aeval u P) = MvPolynomial.aeval (fun l => z.val (u l)) P := by
  induction P using MvPolynomial.induction_on
  next c =>
    simp only [eq_intCast, map_intCast]
    exact ⟨intCast_mem z.A c, ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.val_int_cast4 z c⟩
  next p q hp hq =>
    rw [map_add, map_add]
    exact ⟨z.A.add_mem hp.1 hq.1, by
      rw [ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.mem_and_val_add z hp.1 hq.1, hp.2, hq.2]⟩
  next p n hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨z.A.mul_mem hp.1 (hu n), by
      rw [ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.HeightBoundAssembly.mem_and_val_mul z hp.1 (hu n), hp.2]⟩

private theorem cleared_aeval_bound_of_height {N : ℕ} (P : MvPolynomial (Fin N) ℤ) (q : Fin N → ℚ) (d : ℕ) (B : ℝ)
    (hd : P.totalDegree ≤ d) (hq : ∀ n, ht (q n) ≤ B) :
    IsBoundedInteger ((∏ n, ((q n).den : ℚ) ^ d) * MvPolynomial.aeval q P)
      ((∑ α ∈ P.support, ((P.coeff α).natAbs : ℝ)) * Real.exp B ^ (N * d)) := by
  classical
  have hsum : MvPolynomial.aeval q P = ∑ α ∈ P.support, (P.coeff α : ℚ) * ∏ n, q n ^ α n := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp
  rw [hsum, Finset.mul_sum, Finset.sum_mul]
  refine IsBoundedInteger.sum2 P.support
    (fun α => (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n))
    (fun α => ((P.coeff α).natAbs : ℝ) * Real.exp B ^ (N * d)) fun α hα => ?_
  have hAlphaLe : ∀ n, α n ≤ d := fun n => (MvPolynomial.monomial_le_degreeOf n hα).trans
    ((MvPolynomial.degreeOf_le_totalDegree _ n).trans hd)
  have hsplit : (∏ n, ((q n).den : ℚ) ^ d) * ((P.coeff α : ℚ) * ∏ n, q n ^ α n) =
      (P.coeff α : ℚ) * ∏ n, (((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n) := by
    have h : ∀ n, ((q n).den : ℚ) ^ (d - α n) * (((q n).den : ℚ) * q n) ^ α n =
        ((q n).den : ℚ) ^ d * q n ^ α n := by
      intro n; rw [mul_pow, ← mul_assoc, pow_sub_mul_pow _ (hAlphaLe n)]
    simp_rw [h, Finset.prod_mul_distrib]
    ring
  have hExpProd : Real.exp B ^ (N * d) = ∏ n : Fin N, (Real.exp B ^ (d - α n) * Real.exp B ^ α n) := by
    rw [Finset.prod_congr rfl fun n _ => pow_sub_mul_pow _ (hAlphaLe n), Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm d N]
  rw [hsplit, hExpProd]
  refine IsBoundedInteger.mul ⟨P.coeff α, rfl, by rw [Nat.cast_natAbs, Int.cast_abs]⟩
    (IsBoundedInteger.abelianProd _ _ _ fun n _ => ?_)
  exact (((IsBoundedInteger.natCast _).mono ((den_le_exp_height _).trans (Real.exp_le_exp.2 (hq n)))).pow _).mul
    (((bounded_integer_den_mul _).mono (Real.exp_le_exp.2 (hq n))).pow _)

private theorem lift_growth_bounds {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G' g ∧
    g + 1 + G (g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g +
      g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g)) ≤ G' g ∧
    G (G g) ≤ G' g := by
  have h := hL.1
  have e1 : g + 1 ≤ G^[1] g := h.lowerTail g
  have hGIterOne : G g ≤ G^[1] g := le_rfl
  have g1 : g ≤ G^[1] g := h.le_growth_iterate 1 g
  have c1 : G (G g) ≤ G^[2] g := le_rfl
  have e2 : G g * g ≤ G^[2] g := h.val_prod_le_add hGIterOne g1
  have boundC2 : g + 1 + G g * g ≤ G^[3] g := h.val_add_le (h.up (j := 2) e1 (by norm_num)) e2
  have hIterFour : G g * (g + 1 + G g * g) ≤ G^[4] g := h.val_prod_le_add (h.up (j := 3) hGIterOne (by norm_num)) boundC2
  have hIterFive : G g * (g + 1 + G g * g) * G (G g) ≤ G^[5] g :=
    h.val_prod_le_add hIterFour (h.up (j := 4) c1 (by norm_num))
  have hTwoLeIterate : 2 ≤ G^[5] g := by have := h.add_le_iterate 5 g; omega
  have hIterSix : G g * (g + 1 + G g * g) * G (G g) + 2 ≤ G^[6] g := h.val_add_le hIterFive hTwoLeIterate
  have p2 : (g + 1) ^ g ≤ G^[2] g := h.twice_pow_le e1 g1
  have hIterSeven : (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[7] g :=
    h.val_prod_le_add hIterSix (h.up (j := 6) p2 (by norm_num))
  have hProductLeIterate : g * ((G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g) ≤ G^[8] g :=
    h.val_prod_le_add (h.up (j := 7) g1 (by norm_num)) hIterSeven
  have s2 : g + (g + 1) ≤ G^[2] g := h.val_add_le g1 e1
  have hIterEight : g + (g + 1) + (G g * (g + 1 + G g * g) * G (G g) + 2) * (g + 1) ^ g ≤ G^[8] g :=
    h.val_add_le (h.up (j := 7) s2 (by norm_num)) hIterSeven
  have hAddLe := h.val_add_le hIterEight hProductLeIterate
  have hStepBound := h.growth_le_step hAddLe
  have hSumBoundLe := h.val_add_le (h.up (j := 10) e1 (by norm_num)) hStepBound
  exact ⟨hL.le hIterSeven (by norm_num), hL.le hSumBoundLe (by norm_num), hL.le c1 (by norm_num)⟩

theorem evaluation_bound_of_degree_estimates : SiegelVanishingStep := by
  intro G G' hL values heights degree g
  classical
  obtain ⟨hkLeG, hbG, hGGLe⟩ := lift_growth_bounds hL g
  have hmono : Monotone G := hL.1.1
  set c1 : ℕ := G (G g) with hc1
  set boundC2 : ℕ := g + 1 + G g * g with hc3
  set baseSize : ℕ := G g * boundC2 * c1 with hMLe3
  set k : ℕ := (baseSize + 2) * (g + 1) ^ g with hk
  set bigG : ℕ := G (g + (g + 1) + k + g * k) with hCoeffBound2
  have hkPos : 0 < k := by positivity
  refine ⟨k, hkLeG, hkPos, fun X r v i J hJ hIndep hcomm => ?_⟩
  have hr : X.Size2 g ∧ X.CoordinateHeightBound g J ∧ X.SmallHeight (G' g) J ∧ ContainsAlgebraicElementsOfSize (G' g) X.y X.z := hJ
  have hSized : Sized2 g X.toDerivationFrame X.y X.c X.w := hr.1
  have hIndexJ : ((G' g : ℕ) : ℝ) ≤ J := hr.2.2.1.1
  have hJNonneg : 0 ≤ J := (Nat.cast_nonneg _).trans hIndexJ
  have hrLe : r ≤ g := by
    have h1 := (heights X g (Fin r) v hr.1 hIndep).1
    have h2 := hSized.card_le
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨N, u, hN, hu, hP⟩ := degree X r g v hr.1 hIndep
  have hLocalRealizable : X.Admissible4 (G g) (G (G g)) J := admissible_mono hJ (hL.1.lowerTail g).le hGGLe
  have hContainsAlg : ContainsAlgebraicElementsOfSize (G (G g)) X.y X.z := hLocalRealizable.2.2.2
  have huMemHt : ∀ l, u l ∈ X.z.A ∧ ht (X.z.val (u l)) ≤ (c1 : ℝ) * J := fun l =>
    ⟨hContainsAlg (u l) (alg_of_size_mono2 (hu l) (hL.1.lowerTail _).le),
      ((values X (G g) J).2 hLocalRealizable (u l) (hu l)).2.1⟩
  let x : (Fin r → Fin (g * k)) → (Fin (r + 1) → Fin k) → X.K := fun e b =>
    if h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, count2 p.2 j = e j then
      generated_app (v ∘ h.choose.2) (power2 (X.T ∘ i) b) else 0
  have hx : ∀ m < g * k, ∀ a : Fin m → Fin r, ∃ e, ∀ b,
      generated_app (v ∘ a) (power2 (X.T ∘ i) b) = x e b := by
    intro m hm a
    let e : Fin r → Fin (g * k) := fun j => ⟨count2 a j, (count_le_length2 a j).trans_lt hm⟩
    have h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, count2 p.2 j = e j :=
      ⟨⟨⟨m, hm⟩, a⟩, fun j => rfl⟩
    refine ⟨e, fun b => ?_⟩
    have hxe : x e b = generated_app (v ∘ h.choose.2) (power2 (X.T ∘ i) b) := by
      simp only [x, dite_eq_left h]
    rw [hxe, derivation_word_eq_of_counts_eq v hcomm a h.choose.2 fun j => (h.choose_spec j).symm]
  have hPx : ∀ e b, ∃ P : MvPolynomial (Fin N) ℤ, P.totalDegree ≤ boundC2 * k ∧
      ∑ α ∈ P.support, (P.coeff α).natAbs ≤ 2 ^ bigG ∧ MvPolynomial.aeval u P = x e b := by
    intro e b
    by_cases h : ∃ p : Σ m : Fin (g * k), (Fin m → Fin r), ∀ j, count2 p.2 j = e j
    · obtain ⟨P, hPNe, hPb, hPe⟩ := hP (r + 1) k h.choose.1 i h.choose.2 b
      have hm : (h.choose.1 : ℕ) < g * k := h.choose.1.2
      refine ⟨P, hPNe.trans ?_, hPb.2.trans (Nat.pow_le_pow_right two_pos (hmono ?_)), ?_⟩
      · calc (r + 1) * k + G g * (h.choose.1 : ℕ) ≤ (g + 1) * k + G g * (g * k) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_left _ hm.le)
          _ = boundC2 * k := by rw [hc3]; ring_nf
      · exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left (by omega) g) k) hm.le
      · rw [hPe]; simp only [x, dite_eq_left h]
    · exact ⟨0, by simp, by simp, by simp only [x, dite_eq_right h, map_zero]⟩
  choose P hPNe hPc hPe using hPx
  set Δ : ℚ := ∏ l, ((X.z.val (u l)).den : ℚ) ^ (boundC2 * k) with hΔ
  have hDeltaNe : Δ ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (Nat.cast_ne_zero.2 (Rat.den_nz _))
  have hvx : ∀ e b, X.z.val (x e b) = MvPolynomial.aeval (fun l => X.z.val (u l)) (P e b) :=
    fun e b => by rw [← hPe e b]; exact (aeval_mem_and_val_aeval X.z u (fun l => (huMemHt l).1) (P e b)).2
  set B : ℝ := bigG + baseSize * k * J with hB
  have hB0 : 0 ≤ B := by positivity
  have hentry : ∀ e b, IsBoundedInteger (Δ * X.z.val (x e b)) (Real.exp B) := by
    intro e b
    rw [hvx]
    refine (cleared_aeval_bound_of_height (P e b) _ (boundC2 * k) (c1 * J) (hPNe e b) fun l => (huMemHt l).2).mono ?_
    have hc : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ Real.exp bigG := by
      have h1 : (∑ α ∈ (P e b).support, (((P e b).coeff α).natAbs : ℝ)) ≤ (2 : ℝ) ^ bigG := by
        exact_mod_cast hPc e b
      refine h1.trans ?_
      calc (2 : ℝ) ^ bigG ≤ Real.exp 1 ^ bigG :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
        _ = Real.exp bigG := by rw [← Real.exp_nat_mul, mul_one]
    have he : Real.exp (c1 * J) ^ (N * (boundC2 * k)) ≤ Real.exp (baseSize * k * J) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have hNLe : (N : ℝ) ≤ G g := by exact_mod_cast hN
      have h0 : 0 ≤ (boundC2 : ℝ) * k * (c1 * J) := by positivity
      rw [hMLe3]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hNLe h0]
    calc _ ≤ Real.exp bigG * Real.exp (baseSize * k * J) :=
          mul_le_mul hc he (by positivity) (by positivity)
      _ = Real.exp B := by rw [← Real.exp_add]
  let M : Matrix (Fin r → Fin (g * k)) (Fin (r + 1) → Fin k) ℤ := fun e b => (hentry e b).choose
  have hEntryEq : ∀ e b, (M e b : ℚ) = Δ * X.z.val (x e b) := fun e b => (hentry e b).choose_spec.1
  have hMb : ∀ e b, |(M e b : ℝ)| ≤ Real.exp B := fun e b => (hentry e b).choose_spec.2
  have hCountLe : (baseSize + 2) * (g * k) ^ r ≤ k ^ (r + 1) := by
    have hg : g ^ r ≤ (g + 1) ^ g := (Nat.pow_le_pow_left (Nat.le_succ g) r).trans
      (Nat.pow_le_pow_right (Nat.succ_pos g) hrLe)
    calc (baseSize + 2) * (g * k) ^ r = (baseSize + 2) * g ^ r * k ^ r := by ring_nf
      _ ≤ (baseSize + 2) * (g + 1) ^ g * k ^ r := Nat.mul_le_mul_right _     (Nat.mul_le_mul_left _ hg)
      _ = k ^ (r + 1) := by rw [hk]; ring_nf
  have hCard : Fintype.card (Fin r → Fin (g * k)) = (g * k) ^ r := by simp
  have hCardKPow : Fintype.card (Fin (r + 1) → Fin k) = k ^ (r + 1) := by simp
  have hlt : (g * k) ^ r < k ^ (r + 1) := by
    have : 0 < k ^ (r + 1) := pow_pos hkPos _
    rcases Nat.eq_zero_or_pos ((g * k) ^ r) with h0 | h0
    · omega
    · nlinarith [Nat.zero_le (baseSize * (g * k) ^ r)]
  have hsize : (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B) ≤
      (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) := by
    have hCountLeReal : ((baseSize : ℝ) + 2) * (((g * k) ^ r : ℕ) : ℝ) ≤ ((k ^ (r + 1) : ℕ) : ℝ) := by
      exact_mod_cast hCountLe
    have hCardNonneg : (0 : ℝ) ≤ (((g * k) ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
    have hkOne : (1 : ℝ) ≤ k := by exact_mod_cast hkPos
    have hLogLe : Real.log ((k ^ (r + 1) : ℕ) : ℝ) ≤ (g + 1) * k := by
      rw [Nat.cast_pow, Real.log_pow]
      have h1 : Real.log k ≤ k := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2 : ((r + 1 : ℕ) : ℝ) ≤ g + 1 := by exact_mod_cast Nat.succ_le_succ hrLe
      have h3 : 0 ≤ Real.log k := Real.log_nonneg hkOne
      have h4 : (0 : ℝ) ≤ k := by positivity
      nlinarith [mul_le_mul h2 h1 h3 (by positivity)]
    have hSumLeJ : (g : ℝ) + 1 + bigG ≤ J := by
      have : ((g + 1 + bigG : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hbG
      push_cast at this
      linarith
    have hkJNonneg : 0 ≤ (k : ℝ) * J := by positivity
    have hBigGNonneg : (0 : ℝ) ≤ bigG := Nat.cast_nonneg _
    have hSumLe : ((g : ℝ) + 1) * k + bigG ≤ k * J := by
      nlinarith [mul_le_mul_of_nonneg_left hSumLeJ (by positivity : (0 : ℝ) ≤ k),
        mul_le_mul_of_nonneg_right hkOne hBigGNonneg]
    have hL' : Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B ≤ ((baseSize : ℝ) + 1) * (k * J) := by
      rw [hB]; nlinarith
    calc (((g * k) ^ r : ℕ) : ℝ) * (Real.log ((k ^ (r + 1) : ℕ) : ℝ) + B)
        ≤ (((g * k) ^ r : ℕ) : ℝ) * (((baseSize : ℝ) + 1) * (k * J)) := mul_le_mul_of_nonneg_left hL' hCardNonneg
      _ = ((baseSize : ℝ) + 1) * (((g * k) ^ r : ℕ) : ℝ) * (k * J) := by ring_nf
      _ ≤ (((k ^ (r + 1) : ℕ) : ℝ) - ((g * k) ^ r : ℕ)) * (k * J) :=
          mul_le_mul_of_nonneg_right (by linarith) hkJNonneg
  obtain ⟨t, htNe, hMulVecZero, hTBound⟩ := exists_small_integer_kernel_vector M B (k * J) hB0 hMb
    (by rw [hCard, hCardKPow]; exact hlt) (by rw [hCard, hCardKPow]; exact hsize)
  refine ⟨fun b => (t b : ℚ), fun h => htNe (funext fun b => by have := congrFun h b; simpa using this), ?_, ?_⟩
  · intro w b
    cases w with
    | none => simpa [placeNorm, bound] using hTBound b
    | some q =>
      have : Fact (q : ℕ).Prime := ⟨q.2⟩
      have := padicNorm.of_int (p := q) (t b)
      simp only [placeNorm, bound, Option.elim]
      exact_mod_cast this
  · intro m hm a
    obtain ⟨e, he⟩ := hx m hm a
    have h := congrFun hMulVecZero e
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h
    have h' : Δ * ∑ b, (t b : ℚ) * X.z.val (x e b) = 0 := by
      rw [Finset.mul_sum]
      have h0 : ∑ b, ((M e b * t b : ℤ) : ℚ) = 0 := by exact_mod_cast h
      rw [← h0]
      refine Finset.sum_congr rfl fun b _ => ?_
      push_cast
      rw [hEntryEq]
      ring_nf
    rw [show (∑ b, (t b : ℚ) * X.z.val (generated_app (v ∘ a) (power2 (X.T ∘ i) b))) =
        ∑ b, (t b : ℚ) * X.z.val (x e b) from Finset.sum_congr rfl fun b _ => by rw [he b]]
    exact (mul_eq_zero.1 h').resolve_left hDeltaNe

end ArithmeticCore.V.Main7.Main9
