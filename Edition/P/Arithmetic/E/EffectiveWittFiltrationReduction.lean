/- Reading edition
Combines expansion and reduction hypotheses with Witt coordinate weight estimates and
growth inequalities to establish the lifted filtration reduction bound.
-/

module
public import P.Arithmetic.W.WittEvaluationAndDescentOperators

public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Vojta

private theorem bounded_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem AlgebraicPresentation.sized_mono2 {ι : Type} [Fintype ι] [DecidableEq ι] {𝒟 : AlgebraicPresentation ι}
    {g g' : ℕ} (h : 𝒟.Bounds19 g) (hg : g ≤ g') : 𝒟.Bounds19 g' where
  card_le := h.card_le.trans hg
  bounded l := ⟨(h.bounded l).1.trans hg, fun k => bounded_mono ((h.bounded l).2 k) hg⟩
  pos := h.pos
  normalization2 := bounded_mono h.normalization2 hg
  normalizedBound := h.normalizedBound
  normalizedSpec := h.normalizedSpec

private theorem linear_bound_le_growth2 {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : 11 * x + 2 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  rcases x with _ | x
  · norm_num
  · have h3 : 11 * (x + 1) + 2 ≤ (x + 1 + 2) ^ 3 := by
      ring_nf
      nlinarith [Nat.zero_le (x ^ 3), Nat.zero_le (x ^ 2)]
    exact h3.trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem le_growth24 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  calc b ≤ b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem iterate_growth_mono7 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  refine monotone_nat_of_le_succ (f := fun n => G^[n] b) (fun n => ?_) h
  rw [Function.iterate_succ_apply']
  exact le_growth24 hG _

private theorem nine_mul_growth_add_two_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : 9 * G g + 2 ≤ G' g :=
  calc 9 * G g + 2 ≤ 11 * G g + 2 := by omega
    _ ≤ G^[2] g := linear_bound_le_growth2 hL.1          _
    _ ≤ G^[99] g := iterate_growth_mono7 hL.1         (by norm_num) g
    _ ≤ G' g := hL.2 g

private theorem growth_mul_succ_sum_le_lift_add {G G' : ℕ → ℕ} (hL : Lift G G') (g a : ℕ) :
    G ((g + 1) * (a + 1)) + (G ((g + 1) * (a + 1)) + (9 * G g + 2)) ≤ G' (g + a) := by
  have hg : G g ≤ G ((g + 1) * (a + 1)) := hL.1.1 (by nlinarith)
  have h1 : (g + 1) * (a + 1) ≤ G (g + a) :=
    calc (g + 1) * (a + 1) ≤ (g + a + 2) ^ 2 := by nlinarith
      _ ≤ (g + a + 2) ^ (g + a + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G (g + a) := hL.1.2 _
  calc _ ≤ 11 * G ((g + 1) * (a + 1)) + 2 := by omega
    _ ≤ G (G ((g + 1) * (a + 1))) := linear_bound_le_growth2     hL.1 _
    _ ≤ G^[3] (g + a) := hL.1.1 (hL.1.1 h1)
    _ ≤ G^[99] (g + a) := iterate_growth_mono7 hL.1           (by norm_num) _
    _ ≤ G' (g + a) := hL.2 _

private theorem weight_at_most_mono15 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {κ : Type}
    {dep : κ → ℕ} {ω : κ → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : weightAtMost p dep K ω γ ≤ weightAtMost p dep K ω γ' :=
  fun _ hQ => (mem_weightAtMost_iff (p := p)).2 fun a ha => ((mem_weightAtMost_iff (p := p)).1 hQ a ha).trans h

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type}

private theorem frobenius_coeff_pow (hC : wittEvalProperties) (f : MvPolynomial ι ℤ) (n : ℕ) :
    wittEvalZeroPow p K (f ^ n) = wittEvalZeroPow p K f ^ n := by
  rw [(hC p K ι (f ^ n)).2.1, (hC p K ι f).2.1, map_pow, map_pow]

private theorem ev_witt_eval_zero_pow (hC : wittEvalProperties) (x : CoordinateFamily p ι K) (f : MvPolynomial ι ℤ) :
    ev K _ x (wittEvalZeroPow p K f) = (aeval x f).coeff 0 ^ p := by
  rw [wittEvalZeroPow, map_pow, (hC p K ι f).2.2 K x 0 two_pos]

private theorem frobenius_var_mem_weight_one (hC : wittEvalProperties) (u : ι) :
    wittEvalZeroPow p K (X u) ∈ weightAtMost p (fun _ : ι => 2) K 1 1 := by
  have h0 := ((hC p K ι (X u)).1 1 1 1 (totalDegree_X u).le zero_le_one fun _ => le_rfl).1
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simpa [wittEvalZeroPow, hp] using pow_mem_weight_le h0 p

theorem filtration_reduction_of_lift : DescentOfOperatorAndNullstellensatz := by
  intro hC hRS G G' hL hNLe2 hN ι _ _ 𝒟 g hg
  obtain ⟨hS, hrel, hJac, -⟩ := hNLe2 ι 𝒟 g hg
  refine ⟨9 * G g + 2, nine_mul_growth_add_two_le_lift hL g, fun a => ?_⟩
  obtain ⟨e, he, hNF⟩ := hN ι 𝒟 ((g + 1) * (a + 1)) (AlgebraicPresentation.sized_mono2 hg (by nlinarith))
  refine ⟨e, G ((g + 1) * (a + 1)) + (9 * G g + 2),
    (Nat.add_le_add_right he _).trans (growth_mul_succ_sum_le_lift_add hL g a),
    fun p _ K _ _ _ hp u τ t₀ γ P R x₀ hτ hPWeight hP hR hV hx₀ hNonzero => ?_⟩
  have hRelationAux3 : ∀ x : CoordinateFamily p ι K, isNondegenerateWittPoint (Set.range 𝒟.rel) 𝒟.E x →
      isNondegenerateWittPoint (Set.range 𝒟.rel) 𝒟.derivativeProduct x := by
    rintro x ⟨hx, hxE⟩
    obtain ⟨q, hq⟩ := hg.normalizedBound
    refine ⟨hx, fun h0 => hxE ?_⟩
    rw [hq, map_mul, WittVector.mul_coeff_zero, h0, zero_mul]
  have hx₁ := hRelationAux3 x₀ hx₀
  have hInputNeZero : (wittEvalPoly p K 𝒟.derivativeProduct).coeff 0 ≠ 0 := fun h => hx₁.2 (by
    rw [← (hC p K ι 𝒟.derivativeProduct).2.2 K x₀ 0 two_pos, h, map_zero])
  obtain ⟨𝒯, hT⟩ := hRS ι _ 𝒟.rel 𝒟.derivativeProduct (G g) hS (fun l => (hrel l).1) hJac.1 p K hp hInputNeZero
  have haAux : ((a * g : ℕ) : ℝ) ≤ G ((g + 1) * (a + 1)) := by
    exact_mod_cast (by nlinarith : a * g ≤ (g + 1) * (a + 1)).trans (le_growth24 hL.1 _)
  have hdeg : ∀ Q ∈ weightAtMost p (fun _ : ι => 2) K 1 g,
      𝒯 (Q ^ a) ∈ weightAtMost p _ K 1 ((G ((g + 1) * (a + 1)) + (9 * G g + 2) : ℕ) : ℝ) := by
    intro Q hQ
    refine weight_at_most_mono15 p K ?_
      (hT.degree 1 1 _ zero_le_one (fun _ => by simp) _ (pow_mem_weight_le hQ a))
    push_cast at haAux ⊢
    linarith
  have hu := frobenius_var_mem_weight_one p K hC u
  have hA : P ^ a - wittEvalZeroPow p K (X u) ^ a * R ^ a ∈
      weightAtMost p (fun _ : ι => 2) K 1 ((g + 1) * (a + 1) : ℕ) := by
    refine Submodule.sub_mem _ (weight_at_most_mono15 p K ?_ (pow_mem_weight_le hP a))
      (weight_at_most_mono15 p K ?_ (mul_mem_weightAtMost (pow_mem_weight_le hu a) (pow_mem_weight_le hR a)))
    · push_cast
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    · push_cast
      nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  have hVanish2 := hT.null _ _ (hNF p K _ hA fun x hx => by
    rw [map_sub, map_mul, map_pow, map_pow, map_pow, ev_witt_eval_zero_pow p K hC, aeval_X, hV x hx, mul_pow,
      sub_self])
  have key : 𝒯 (wittEvalZeroPow p K 𝒟.E ^ e * (P ^ a - wittEvalZeroPow p K (X u) ^ a * R ^ a)) =
      wittEvalZeroPow p K 𝒟.E ^ e * (𝒯 (P ^ a) - wittEvalZeroPow p K (X u) ^ a * 𝒯 (R ^ a)) := by
    rw [← frobenius_coeff_pow p K hC 𝒟.E e, hT.mapMulLeft, map_sub, ← frobenius_coeff_pow p K hC (X u) a, hT.mapMulLeft]
  refine ⟨𝒯 (P ^ a), 𝒯 (R ^ a), hT.degree τ t₀ _ ((hτ u).1.trans (hτ u).2) hτ _ (pow_mem_weight_le hPWeight a),
    hdeg P hP, hdeg R hR, key ▸ hVanish2, ?_⟩
  rw [hT.value x₀ hx₁, map_pow]
  exact mul_ne_zero (pow_ne_zero _ hx₁.2) (pow_ne_zero _ hNonzero)

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
