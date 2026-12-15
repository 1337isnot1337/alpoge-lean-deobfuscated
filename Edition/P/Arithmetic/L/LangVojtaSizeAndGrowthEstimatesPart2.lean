/- Reading edition
Establishes monotonicity of size and rank bounds, controls ratios with a common
denominator, and bounds intermediate growth expressions under a lift.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFramework
public import P.Vojta.P.PolynomialNormAndCoefficientBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.LangVojtaReduction
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.PolynomialBoundProperties

theorem exceptional_mono {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F}
    (ht : Exceptional2 e t) : Exceptional2 e' t := by
  obtain ⟨H, h0, hb, hz⟩ := ht
  exact ⟨H, h0, polynomial_bound_mono h hb, hz⟩

theorem quot_of_size_mono {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : QuotOfSize2 g w x) : QuotOfSize2 g' w x := by
  obtain ⟨a, b, ha, hb, hNe, heq⟩ := hx
  exact ⟨a, b, polynomial_bound_mono h ha, polynomial_bound_mono h hb, hNe, heq⟩

theorem pair_bounded_mono {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : PairBounded2 g P T) : PairBounded2 g' P T :=
  ⟨hP.1.trans h, hP.2.1, fun b => exceptional_mono h (hP.2.2.1 b),
    fun j => polynomial_bound_mono h (hP.2.2.2 j)⟩

theorem forms_bounded_mono {g g' : ℕ} (h : g ≤ g') {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {m k N : ℕ} {f : Fin N → P.K} (hf : FormsBounded2 g P T m k f) : FormsBounded2 g' P T m k f :=
  ⟨pair_bounded_mono h hf.1, hf.2.1.trans h, fun i => quot_of_size_mono h (hf.2.2 i)⟩

theorem has_bounded_gaussian_witness_mono {g g' : ℕ} (h : g ≤ g') {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    (hf : HasBoundedGaussianWitness g P m k f) : HasBoundedGaussianWitness g' P m k f := by
  obtain ⟨t, ht, u, hu, hfr⟩ := hf
  exact ⟨t, ht.trans h, u, fun l => quot_of_size_mono h (hu l), hfr⟩

theorem quot_of_size_div_of_common_denominator {g : ℕ} {τ K : Type} [Field K] {w : τ → K} {J : K} (hIndexJ : J ≠ 0) {m N : ℕ}
    {f : Fin N → K} (hf : ∀ i, QuotOfSize2 g w (f i / J ^ m)) (i j : Fin N) :
    QuotOfSize2 (2 * g) w (f i / f j) := by
  by_cases h0 : f j = 0
  · refine ⟨0, 1, bounded_zero _, ?_, by simp, by simp [h0]⟩
    have h1 : (1 : ℤ).natAbs ≤ 2 ^ (2 * g) := by simpa using Nat.one_le_two_pow
    simpa using bounded_c_of_nat_abs_le (σ := τ) h1
  obtain ⟨a, b, ha, hb, hEvalANe, hab⟩ := hf i
  obtain ⟨a', b', ha', hb', hEvalBNe, hab'⟩ := hf j
  have hJPowNe : J ^ m ≠ 0 := pow_ne_zero _ hIndexJ
  have hEvalAPrimeNe : aeval w a' ≠ 0 := by rw [← hab']; exact mul_ne_zero hEvalBNe (div_ne_zero h0 hJPowNe)
  refine ⟨a * b', b * a', ?_, ?_, by simp [hEvalANe, hEvalAPrimeNe], ?_⟩
  · rw [two_mul]; exact bounded_mul44 ha hb'
  · rw [two_mul]; exact bounded_mul44 hb ha'
  simp only [map_mul, ← hab, ← hab']
  field_simp

theorem four_mul_sq_add_four_le_growth {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : 4 * x ^ 2 + 4 ≤ G x := by
  have h1 : x < (x + 2) ^ x := Nat.lt_pow_self (by omega)
  have h2 : (x + 2) ^ (x + 2) = (x + 2) ^ x * (x + 2) ^ 2 := pow_add _ _ _
  have h3 : 4 * x ^ 2 + 4 ≤ (x + 2) ^ (x + 2) := by rw [h2]; nlinarith
  exact h3.trans (hG.2 x)

theorem three_mul_le_growth {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : 3 * x ≤ G x := by
  have := four_mul_sq_add_four_le_growth hG x
  nlinarith

theorem lift_growth_bounds4 {G G' : ℕ → ℕ} (hL : Lift G G') {g d m g' : ℕ} (hm : m ≤ g)
    (hg' : g' + 1 = 2 * G (2 * g)) :
    G (2 * g) ≤ G' g ∧ G g' ≤ G' g ∧ G (2 * g) ≤ G' (g + d) ∧ G (g' + d) ≤ G' (g + d) ∧
      2 * G (2 * g) * m ≤ G' g ∧ 2 * G (2 * g) * (1 + G (g' + d)) ≤ G' (g + d) := by
  have hG := hL.1
  have mono := hG.1
  have hGProp := three_mul_le_growth hG
  have up : ∀ k j b, G^[k] b ≤ G^[k + j] b := fun k j b => by
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      rw [← add_assoc, Function.iterate_succ_apply']
      exact ih.trans ((hGProp _).trans' (by omega))
  have lift : ∀ k ≤ 99, ∀ b, G^[k] b ≤ G' b := fun k hk b =>
    ((up k (99 - k) b).trans_eq (by rw [Nat.add_sub_cancel' hk])).trans (hL.2 b)
  set c := g + d
  set A := G (2 * g)
  have hA2 : 2 * g ≤ A := (hGProp _).trans' (by omega)
  have hgA : 2 * g ≤ G g := (hGProp g).trans' (by omega)
  have hTwoCLe : 2 * c ≤ G c := (hGProp c).trans' (by omega)
  have hALeGGg : A ≤ G (G g) := mono hgA
  have hALeGGc : A ≤ G (G c) := mono (by omega)
  have hgPrimeLe : g' ≤ 2 * A := by omega
  have e1 : A ≤ G' g := hALeGGg.trans (lift 2 (by norm_num) g)
  have e2 : G g' ≤ G' g := by
    have : g' ≤ G (G (G g)) := by have := hGProp A; have := mono hALeGGg; omega
    exact (mono this).trans (lift 4 (by norm_num) g)
  have hALeGc : A ≤ G' c := hALeGGc.trans (lift 2 (by norm_num) c)
  have hcLeGGc : c ≤ G (G c) := by have := hGProp (G c); omega
  have hB : g' + d ≤ G (G (G c)) := by have := hGProp (G (G c)); omega
  have hGShiftLe : G (g' + d) ≤ G' c := (mono hB).trans (lift 4 (by norm_num) c)
  have hProdLe : 2 * A * m ≤ G' g := by
    have hmLeA : m ≤ A := by omega
    have h1 : 2 * A * m ≤ G A := by have := four_mul_sq_add_four_le_growth hG A; nlinarith
    have h2 : G A ≤ G (G (G g)) := mono hALeGGg
    exact h1.trans (h2.trans (lift 3 (by norm_num) g))
  have hMainLe : 2 * A * (1 + G (g' + d)) ≤ G' c := by
    set x := G (G (G (G c)))
    have hGLeX : G (g' + d) ≤ x := mono hB
    have hAx : A ≤ x := by have := hGProp (G (G (G c))); have := hGProp (G (G c)); omega
    have h1 : 2 * A * (1 + G (g' + d)) ≤ G x := by have := four_mul_sq_add_four_le_growth hG x; nlinarith
    exact h1.trans (lift 5 (by norm_num) c)
  exact ⟨e1, e2, hALeGc, hGShiftLe, hProdLe, hMainLe⟩

end ArithmeticCore.EffectiveHeights.LangVojtaReduction
