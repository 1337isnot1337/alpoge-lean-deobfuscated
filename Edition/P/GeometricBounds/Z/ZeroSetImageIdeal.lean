/- Reading edition
Proves closure properties of holomorphic and regular functions, defines the ideal of
polynomials representable by given functions, and finds a combination nonvanishing on a
finite set to prove a zero-set image step.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

namespace ArithmeticCore.MilnorWood2.Core

section
variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma holomorphic_add {U : BranchedDomain X n} {f g : X → ℂ} (hf : U.IsRegularAlong f) (hg : U.IsRegularAlong g) :
    U.IsRegularAlong fun z => f z + g z :=
  fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

private lemma is_holomorphic_at_identity_mul {U : BranchedDomain X n} {f g : X → ℂ} (hf : U.IsRegularAlong f) (hg : U.IsRegularAlong g) :
    U.IsRegularAlong fun z => f z * g z :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

private lemma holomorphic_zero (U : BranchedDomain X n) : U.IsRegularAlong fun _ => (0 : ℂ) :=
  fun _ _ _ => differentiableOn_const 0

private def representableIdeal (U : BranchedDomain X n) {r : ℕ} (g : Fin r → X → ℂ)
    (hP : ∀ c : MvPolynomial (Fin n) ℂ, U.IsRegularAlong fun z => MvPolynomial.eval (U.p z) c) :
    Ideal (MvPolynomial (Fin n) ℂ) where
  carrier := {Q | ∃ a : Fin r → X → ℂ, (∀ i, U.IsRegularAlong (a i)) ∧
    ∀ z ∈ U.Ω, MvPolynomial.eval (U.p z) Q = ∑ i, a i z * g i z}
  add_mem' := by
    rintro Q₁ Q₂ ⟨a, ha, hQa⟩ ⟨b, hb, hQb⟩
    refine ⟨fun i z => a i z + b i z, fun i => holomorphic_add (ha i) (hb i), fun z hz => ?_⟩
    simp only [map_add, hQa z hz, hQb z hz, add_mul, Finset.sum_add_distrib]
  zero_mem' := ⟨fun _ _ => 0, fun _ => holomorphic_zero U, fun z _ => by simp⟩
  smul_mem' := by
    rintro c Q ⟨a, ha, hQa⟩
    refine ⟨fun i z => MvPolynomial.eval (U.p z) c * a i z, fun i => is_holomorphic_at_identity_mul (hP c) (ha i), fun z hz => ?_⟩
    simp only [smul_eq_mul, map_mul, hQa z hz, Finset.mul_sum, mul_assoc]

private lemma constant_function_mem (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) (c : ℂ) :
    U.IsRegularFunction fun _ => c :=
  (hM n X U hU).2.2.1 _ _ ((hM n X U hU).1 (MvPolynomial.C c)) fun x _ => by simp

private lemma regular_add (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {f g : X → ℂ}
    (hf : U.IsRegularFunction f) (hg : U.IsRegularFunction g) : U.IsRegularFunction fun z => f z + g z :=
  ((hM n X U hU).2.1 f g hf hg).1

private lemma regular_mul2 (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {f g : X → ℂ}
    (hf : U.IsRegularFunction f) (hg : U.IsRegularFunction g) : U.IsRegularFunction fun z => f z * g z :=
  ((hM n X U hU).2.1 f g hf hg).2

private lemma regular_pow (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {f : X → ℂ}
    (hf : U.IsRegularFunction f) (k : ℕ) : U.IsRegularFunction fun z => f z ^ k := by
  induction k with
  | zero => simpa using constant_function_mem hM hU 1
  | succ k ih => simpa only [pow_succ] using regular_mul2 hM hU ih hf

private lemma regular_poly_eval (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {s : X → ℂ}
    (hs : U.IsRegularFunction s) (R : Polynomial (MvPolynomial (Fin n) ℂ)) :
    U.IsRegularFunction fun z => R.eval₂ (MvPolynomial.eval (U.p z)) (s z) := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval₂_add] using regular_add hM hU hp hq
  | monomial k a =>
    simpa only [Polynomial.eval₂_monomial] using
      regular_mul2 hM hU ((hM n X U hU).1 a) (regular_pow hM hU hs k)

private lemma regular_sum (hM : RegularFunctionFacts) {U : BranchedDomain X n} (hU : U.IsFiniteCover) {r : ℕ}
    (f : Fin r → X → ℂ) (hf : ∀ i, U.IsRegularFunction (f i)) : U.IsRegularFunction fun z => ∑ i, f i z := by
  have h := Finset.sum_induction (fun i => f i) U.IsRegularFunction (fun a b ha hb => regular_add hM hU ha hb)
    ((hM n X U hU).2.2.1 _ _ (constant_function_mem hM hU 0) fun x _ => rfl) (s := Finset.univ) fun i _ => hf i
  exact (hM n X U hU).2.2.1 _ _ h fun x _ => by simp

end

private lemma exists_combination_nonzero_on_finite {X : Type} {r : ℕ} (g : Fin r → X → ℂ) (F : Set X) (hF : F.Finite)
    (h : ∀ x ∈ F, ∃ i, g i x ≠ 0) : ∃ c : Fin r → ℂ, ∀ x ∈ F, ∑ i, c i * g i x ≠ 0 := by
  let q : X → Polynomial ℂ := fun x => ∑ i : Fin r, Polynomial.C (g i x) * Polynomial.X ^ (i : ℕ)
  have hq : ∀ x ∈ F, q x ≠ 0 := by
    intro x hx h0
    obtain ⟨i, hi⟩ := h x hx
    have := congrArg (fun p => Polynomial.coeff p i) h0
    simp [q, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj] at this
    exact hi this
  obtain ⟨t, ht⟩ := (hF.biUnion fun x hx => Polynomial.finite_setOfPred_isRoot (hq x hx)).exists_notMem
  refine ⟨fun i => t ^ (i : ℕ), fun x hx h0 => ht (Set.mem_biUnion hx ?_)⟩
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← h0]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem zero_set_image_step : ZeroSetImageStep := by
  intro hL n r X _ U g hU hg
  have hM : RegularFunctionFacts := hL.hData27
  have hP : ∀ c : MvPolynomial (Fin n) ℂ, U.IsRegularAlong fun z => MvPolynomial.eval (U.p z) c :=
    fun c => ((hM n X U hU).1 c).1
  refine ⟨representableIdeal U g hP, ?_, fun Q hQ => hQ⟩
  ext ξ
  constructor
  · rintro ⟨z, ⟨hz, hzSpec⟩, rfl⟩
    refine ⟨hU.2.1 z hz, ?_⟩
    rintro Q ⟨a, -, hQa⟩
    rw [hQa z hz]
    simp [hzSpec]
  · rintro ⟨hΔ, hI⟩
    by_contra hNonzero
    have hCover : ∀ x ∈ U.stableLead ξ, ∃ i, g i x ≠ 0 := by
      intro x hx
      by_contra h
      push Not at h
      exact hNonzero ⟨x, ⟨hx.1, h⟩, hx.2⟩
    obtain ⟨c, hc⟩ := exists_combination_nonzero_on_finite g (U.stableLead ξ) (hU.2.2.2 ξ) hCover
    set h : X → ℂ := fun x => ∑ i, c i * g i x with h_def
    have hh : U.IsRegularFunction h :=
      regular_sum hM hU _ fun i => regular_mul2 hM hU (constant_function_mem hM hU (c i)) (hg i)
    obtain ⟨a, P, hPa⟩ := (hM n X U hU).2.2.2.1 h hh
    set s : X → ℂ := fun z => MvPolynomial.eval (U.p z) U.Δ ^ a * h z with hSDef2
    have hs : U.IsRegularFunction s := regular_mul2 hM hU (regular_pow hM hU ((hM n X U hU).1 U.Δ) a) hh
    set D : X → ℂ := fun z => P.divX.eval₂ (MvPolynomial.eval (U.p z)) (s z) with hSplitEq3
    have hD : U.IsRegularFunction D := regular_poly_eval hM hU hs P.divX
    have hmem : P.coeff 0 ∈ representableIdeal U g hP := by
      refine ⟨fun i z => -(c i * (MvPolynomial.eval (U.p z) U.Δ ^ a * D z)), fun i => ?_, fun z hz => ?_⟩
      · have := regular_mul2 hM hU (constant_function_mem hM hU (-c i))
          (regular_mul2 hM hU (regular_pow hM hU ((hM n X U hU).1 U.Δ) a) hD)
        exact fun O σ hσ => (this.1 O σ hσ).congr fun ξ _ => by simp
      · have hEvalZero : P.eval₂ (MvPolynomial.eval (U.p z)) (s z) = 0 := by
          rw [hPa (U.p z) (hU.2.1 z hz), finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 (U.p z))]
          exact Finset.prod_eq_zero (i := z) ((Set.Finite.mem_toFinset _).2 ⟨hz, rfl⟩) (by simp [s])
        have hsplit := congrArg (fun R => R.eval₂ (MvPolynomial.eval (U.p z)) (s z)) (Polynomial.X_mul_divX_add P)
        simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C] at hsplit
        rw [hEvalZero] at hsplit
        have hcoeff : MvPolynomial.eval (U.p z) (P.coeff 0) = -(s z * D z) := by
          rw [hSplitEq3]; linear_combination hsplit
        rw [hcoeff, hSDef2, h_def]
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    refine absurd (hI _ hmem) ?_
    rw [← Polynomial.eval₂_at_zero, hPa ξ hΔ, finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 ξ)]
    refine Finset.prod_ne_zero_iff.2 fun x hx => ?_
    rw [Set.Finite.mem_toFinset] at hx
    simpa [hΔ] using hc x hx

end ArithmeticCore.MilnorWood2.Core
