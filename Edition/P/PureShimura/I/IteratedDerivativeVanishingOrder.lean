/- Reading edition
Characterizes vanishing to order k at a point through iterated partial derivatives,
relates them to a twisted derivative operator, and uses graded pieces to find homogeneous
polynomial multiples of integral elements.
-/

import Mathlib
import P.PureShimura.D.DerivationAlgebraIntegralityStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Auxiliary56
open MvPolynomial

section LocalTheory2
variable {σ : Type} [DecidableEq σ]

def translatePoly2 (a : σ → ℂ) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun i => X i + C (a i)

theorem translate_neg_translate2 (a : σ → ℂ) (p : MvPolynomial σ ℂ) : translatePoly2 (-a) (translatePoly2 a p) = p := by
  have h : (translatePoly2 (-a)).comp (translatePoly2 a) = AlgHom.id ℂ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, translatePoly2, aeval_X, map_add, aeval_C, algebraMap_eq, Pi.neg_apply,
      map_neg, AlgHom.id_apply]
    ring
  exact AlgHom.congr_fun h p

theorem translate_mem_span_pow2 (a b : σ → ℂ) (m : ℕ) (p : MvPolynomial σ ℂ)
    (hp : p ∈ Ideal.span (Set.range fun i => X i - C (a i)) ^ m) :
    translatePoly2 b p ∈ Ideal.span (Set.range fun i => X i + C (b i) - C (a i)) ^ m := by
  have h1 := Ideal.mem_map_of_mem (translatePoly2 b) hp
  rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at h1
  convert h1 using 4
  funext i
  simp [translatePoly2]

theorem ker_eval_eq_span (a : σ → ℂ) :
    RingHom.ker (eval a : MvPolynomial σ ℂ →+* ℂ) = Ideal.span (Set.range fun i => X i - C (a i)) := by
  apply le_antisymm
  · intro p hp
    have key : ∀ p : MvPolynomial σ ℂ, p - C (eval a p) ∈ Ideal.span (Set.range fun i => X i - C (a i)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq =>
        have : p + q - C (eval a (p + q)) = (p - C (eval a p)) + (q - C (eval a q)) := by
          rw [map_add, map_add]; ring
        rw [this]
        exact add_mem hp hq
      | mul_X p i hp =>
        have : p * X i - C (eval a (p * X i)) = (p - C (eval a p)) * X i + C (eval a p) * (X i - C (a i)) := by
          rw [map_mul, eval_X, map_mul]; ring
        rw [this]
        exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    have h0 : eval a p = 0 := hp
    simpa [h0] using key p
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]

def iterPderiv (l : List σ) (P : MvPolynomial σ ℂ) : MvPolynomial σ ℂ := l.foldr (fun i Q => pderiv i Q) P

theorem iterPderiv_cons (i : σ) (l : List σ) (P : MvPolynomial σ ℂ) :
    iterPderiv (i :: l) P = pderiv i (iterPderiv l P) := rfl

theorem iterPderiv_coeff_eq (Q : MvPolynomial σ ℂ) : ∀ (l : List σ) (ν : σ →₀ ℕ), ∃ n : ℕ, n ≠ 0 ∧
    (iterPderiv l Q).coeff ν = n * Q.coeff (ν + Multiset.toFinsupp (l : Multiset σ)) := by
  intro l
  induction l with
  | nil => intro ν; exact ⟨1, one_ne_zero, by simp [iterPderiv]⟩
  | cons i l ih =>
    intro ν
    obtain ⟨n, hn, h⟩ := ih (ν + Finsupp.single i 1)
    refine ⟨n * (ν i + 1), by positivity, ?_⟩
    rw [iterPderiv_cons, coeff_pderiv, h]
    have e : ν + Finsupp.single i 1 + Multiset.toFinsupp (l : Multiset σ) =
        ν + Multiset.toFinsupp ((i :: l : List σ) : Multiset σ) := by
      rw [← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, add_assoc]
    rw [e]
    push_cast
    ring

theorem iterPderiv_translate_comm (a : σ → ℂ) (P : MvPolynomial σ ℂ) (l : List σ) :
    iterPderiv l (translatePoly2 a P) = translatePoly2 a (iterPderiv l P) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [iterPderiv_cons, iterPderiv_cons, ih]
    generalize iterPderiv l P = Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [translatePoly2]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      have e1 : ∀ p' : MvPolynomial σ ℂ, translatePoly2 a (p' * X j) = translatePoly2 a p' * (X j + C (a j)) := by
        intro p'; simp [translatePoly2]
      rw [e1, pderiv_mul, hp, pderiv_mul]
      by_cases hij : j = i
      · subst hij
        simp only [pderiv_X_self, pderiv_C, add_zero, mul_one, map_add, e1]
      · simp only [pderiv_X_of_ne hij, pderiv_C, add_zero, mul_zero, map_add, e1, map_zero]

theorem eval_zero_translate (a : σ → ℂ) (Q : MvPolynomial σ ℂ) : eval 0 (translatePoly2 a Q) = eval a Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [translatePoly2]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, map_mul]
    simp [translatePoly2]

theorem mem_ker_pow_of_iterPderiv_vanish (P : MvPolynomial σ ℂ) (a : σ → ℂ) (k : ℕ)
    (h : ∀ l : List σ, l.length < k → eval a (iterPderiv l P) = 0) : P ∈ RingHom.ker (eval a) ^ k := by
  have hQ : translatePoly2 a P ∈ idealOfVars σ ℂ ^ k := by
    rw [mem_pow_idealOfVars_iff']
    intro μ hμ
    let l : List σ := (Finsupp.toMultiset μ).toList
    have hl : Multiset.toFinsupp (l : Multiset σ) = μ := by simp [l]
    have hlen : l.length = μ.degree := by
      simp only [l, Multiset.length_toList, Finsupp.card_toMultiset]
      rw [Finsupp.degree_apply]; rfl
    obtain ⟨n, hn, hc⟩ := iterPderiv_coeff_eq (translatePoly2 a P) l 0
    rw [zero_add, hl] at hc
    have h0 : (iterPderiv l (translatePoly2 a P)).coeff 0 = 0 := by
      rw [← constantCoeff_eq, ← eval_zero, iterPderiv_translate_comm, eval_zero_translate]
      exact h l (by omega)
    rw [hc] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hn)
  have e0 : (Set.range fun i => (X i - C ((0 : σ → ℂ) i) : MvPolynomial σ ℂ)) = Set.range X := by simp
  have h4 := translate_mem_span_pow2 (0 : σ → ℂ) (-a) k _ (by rw [e0]; exact hQ)
  rw [translate_neg_translate2] at h4
  have e1 : (Set.range fun i => (X i + C ((-a) i) - C ((0 : σ → ℂ) i) : MvPolynomial σ ℂ)) =
      Set.range fun i => X i - C (a i) := by
    congr 1
    funext i
    simp [sub_eq_add_neg]
  rw [e1] at h4
  rw [ker_eval_eq_span]
  exact h4

end LocalTheory2

section AuxiliaryResults2
variable {σ : Type} [DecidableEq σ]

def twistedIterDeriv (𝔇 : MvPolynomial σ ℂ) : List σ → MvPolynomial σ ℂ → MvPolynomial σ ℂ
  | [], P => P
  | i :: l, P => 𝔇 * pderiv i (twistedIterDeriv 𝔇 l P) - (l.length : MvPolynomial σ ℂ) * pderiv i 𝔇 * twistedIterDeriv 𝔇 l P

def derivIdeal2 (P : MvPolynomial σ ℂ) (n : ℕ) : Ideal (MvPolynomial σ ℂ) :=
  Ideal.span {Q | ∃ l : List σ, l.length < n ∧ Q = iterPderiv l P}

theorem derivIdeal_mono2 (P : MvPolynomial σ ℂ) (n : ℕ) : derivIdeal2 P n ≤ derivIdeal2 P (n + 1) :=
  Ideal.span_mono fun _ ⟨l, hl, hQ⟩ => ⟨l, by omega, hQ⟩

theorem iterPderiv_mem_derivIdeal (P : MvPolynomial σ ℂ) (l : List σ) : iterPderiv l P ∈ derivIdeal2 P (l.length + 1) :=
  Ideal.subset_span ⟨l, by omega, rfl⟩

theorem pderiv_mem_derivIdeal_succ (P : MvPolynomial σ ℂ) (n : ℕ) (i : σ) :
    ∀ Q ∈ derivIdeal2 P n, pderiv i Q ∈ derivIdeal2 P (n + 1) := by
  intro Q hQ
  induction hQ using Submodule.span_induction with
  | mem Q hQ =>
    obtain ⟨l, hl, rfl⟩ := hQ
    exact Ideal.subset_span ⟨i :: l, by simp; omega, rfl⟩
  | zero => simp
  | add Q Q' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c Q hQ h =>
    rw [smul_eq_mul, pderiv_mul]
    exact add_mem (Ideal.mul_mem_left _ _ (derivIdeal_mono2 P n hQ)) (Ideal.mul_mem_left _ _ h)

theorem twisted_sub_pow_mul_mem (𝔇 P : MvPolynomial σ ℂ) : ∀ l : List σ,
    twistedIterDeriv 𝔇 l P - 𝔇 ^ l.length * iterPderiv l P ∈ derivIdeal2 P l.length := by
  intro l
  induction l with
  | nil => simp [twistedIterDeriv, iterPderiv]
  | cons i l ih =>
    obtain ⟨n, hn⟩ : ∃ n, n = l.length := ⟨_, rfl⟩
    rw [← hn] at ih
    obtain ⟨E, hE⟩ : ∃ E, E = twistedIterDeriv 𝔇 l P - 𝔇 ^ n * iterPderiv l P := ⟨_, rfl⟩
    rw [← hE] at ih
    have key : twistedIterDeriv 𝔇 (i :: l) P - 𝔇 ^ (i :: l).length * iterPderiv (i :: l) P =
        𝔇 * pderiv i E + ((n : MvPolynomial σ ℂ) * 𝔇 ^ (n - 1) * pderiv i 𝔇 * 𝔇) * iterPderiv l P
          - (n : MvPolynomial σ ℂ) * pderiv i 𝔇 * twistedIterDeriv 𝔇 l P := by
      rw [hE]
      simp only [twistedIterDeriv, List.length_cons, iterPderiv_cons, ← hn, map_sub, pderiv_mul, pderiv_pow]
      ring
    rw [key, List.length_cons, ← hn]
    have hEMem : E ∈ derivIdeal2 P (n + 1) := derivIdeal_mono2 P n ih
    have hdl : iterPderiv l P ∈ derivIdeal2 P (n + 1) := hn ▸ iterPderiv_mem_derivIdeal P l
    have hDerivMem : twistedIterDeriv 𝔇 l P ∈ derivIdeal2 P (n + 1) := by
      have : twistedIterDeriv 𝔇 l P = E + 𝔇 ^ n * iterPderiv l P := by rw [hE]; ring
      rw [this]
      exact add_mem hEMem (Ideal.mul_mem_left _ _ hdl)
    exact sub_mem (add_mem (Ideal.mul_mem_left _ _ (pderiv_mem_derivIdeal_succ P n i E ih))
      (Ideal.mul_mem_left _ _ hdl)) (Ideal.mul_mem_left _ _ hDerivMem)

theorem iterPderiv_vanish_of_twisted (𝔇 P : MvPolynomial σ ℂ) (a : σ → ℂ) (hD : eval a 𝔇 ≠ 0) (k : ℕ)
    (h : ∀ l : List σ, l.length < k → eval a (twistedIterDeriv 𝔇 l P) = 0) :
    ∀ l : List σ, l.length < k → eval a (iterPderiv l P) = 0 := by
  suffices H : ∀ n, ∀ l : List σ, l.length = n → n < k → eval a (iterPderiv l P) = 0 from
    fun l hl => H _ l rfl hl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hk
    have hIdealLe : derivIdeal2 P n ≤ RingHom.ker (eval a) := by
      rw [derivIdeal2, Ideal.span_le]
      rintro Q ⟨l', hl', rfl⟩
      exact ih _ hl' l' rfl (by omega)
    have h0 := twisted_sub_pow_mul_mem 𝔇 P l
    rw [hl] at h0
    have h1 : eval a (twistedIterDeriv 𝔇 l P - 𝔇 ^ n * iterPderiv l P) = 0 := hIdealLe h0
    rw [map_sub, map_mul, map_pow, h l (by omega), zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hD)

theorem derivation_aeval_eq5 {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (𝔇 : MvPolynomial σ ℂ)
    (δ : Derivation ℂ R R) (i : σ) (h1 : δ (x i) = aeval x 𝔇) (h2 : ∀ l ≠ i, δ (x l) = 0)
    (Q : MvPolynomial σ ℂ) : δ (aeval x Q) = aeval x (𝔇 * pderiv i Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p j hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, pderiv_mul]
    by_cases hij : j = i
    · subst hij
      rw [h1, pderiv_X_self]
      simp only [map_mul, map_add, smul_eq_mul, aeval_X, map_one]
      ring
    · rw [h2 j hij, pderiv_X_of_ne hij]
      simp only [map_mul, map_add, smul_eq_mul, aeval_X, map_zero, mul_zero, add_zero]
      ring

theorem iterOp_aeval_eq_twisted {R : Type} [CommRing R] [Algebra ℂ R] (x : σ → R) (δ : σ → Derivation ℂ R R)
    (𝔇 : MvPolynomial σ ℂ) (hDerivSpec6 : ∀ i, δ i (x i) = aeval x 𝔇 ∧ ∀ l ≠ i, δ i (x l) = 0)
    (P : MvPolynomial σ ℂ) : ∀ l : List σ, iteratedDerivation3 x δ 𝔇 l (aeval x P) = aeval x (twistedIterDeriv 𝔇 l P) := by
  intro l
  induction l with
  | nil => rfl
  | cons i l ih =>
    have e : iteratedDerivation3 x δ 𝔇 (i :: l) (aeval x P) = δ i (iteratedDerivation3 x δ 𝔇 l (aeval x P)) -
        ((l.length : R) * aeval x (pderiv i 𝔇)) * iteratedDerivation3 x δ 𝔇 l (aeval x P) := rfl
    rw [e, ih, derivation_aeval_eq5 x 𝔇 (δ i) i (hDerivSpec6 i).1 (hDerivSpec6 i).2]
    simp only [twistedIterDeriv, map_sub, map_mul, map_natCast]

end AuxiliaryResults2

section PolynomialLifts2
variable {σ R : Type} [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R) (x : σ → R)

theorem pow_mem_graded5 (hV1 : 1 ∈ V 0) (hmul : ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k))
    {k : ℕ} {F : R} (hF : F ∈ V k) : ∀ n, F ^ n ∈ V (k * n) := by
  intro n
  induction n with
  | zero => simpa using hV1
  | succ n ih => rw [pow_succ, mul_add, mul_one]; exact hmul _ _ _ ih _ hF

theorem prod_pow_mem_graded2 (hV1 : 1 ∈ V 0) (hmul : ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k))
    (hx : ∀ i, x i ∈ V 1) (μ : σ → ℕ) (s : Finset σ) : ∏ i ∈ s, x i ^ μ i ∈ V (∑ i ∈ s, μ i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using hV1
  · intro j s hj ih
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have := pow_mem_graded5 V hV1 hmul (hx j) (μ j)
    rw [one_mul] at this
    exact hmul _ _ _ this _ ih

theorem aeval_homogeneous_mem2 (hV1 : 1 ∈ V 0) (hmul : ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k))
    (hx : ∀ i, x i ∈ V 1) {P : MvPolynomial σ ℂ} {D : ℕ} (hP : P.IsHomogeneous D) : aeval x P ∈ V D := by
  classical
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  have hDegEq : μ.degree = D := by
    by_contra h
    exact (mem_support_iff.1 hμ) (hP.coeff_eq_zero h)
  rw [← hDegEq, Finsupp.degree_apply]
  exact prod_pow_mem_graded2 V x hV1 hmul hx μ μ.support

theorem algHom_aeval_eq_eval3 (ev : R →ₐ[ℂ] ℂ) (Q : MvPolynomial σ ℂ) : ev (aeval x Q) = eval (fun i => ev (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp, aeval_X, eval_X]

theorem sum_range_shift_ite {M : Type} [AddCommMonoid M] (f : ℕ → M) (c : ℕ) : ∀ B, c ≤ B →
    ∑ D ∈ Finset.range B, (if c ≤ D then f (D - c) else 0) = ∑ D ∈ Finset.range (B - c), f D := by
  intro B
  induction B with
  | zero => intro h; simp [Nat.le_zero.1 h]
  | succ B ih =>
    intro h
    rcases Nat.lt_or_ge B c with hB | hB
    · have hc : c = B + 1 := by omega
      subst hc
      simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty]
      exact Finset.sum_eq_zero fun D hD => by
        simp only [Finset.mem_range] at hD
        simp [show ¬ (B + 1 ≤ D) by omega]
    · rw [Finset.sum_range_succ, ih hB, if_pos hB, show B + 1 - c = (B - c) + 1 by omega, Finset.sum_range_succ]

theorem sum_homogeneousComponent_eq (p : MvPolynomial σ ℂ) (L : ℕ) (h : p.totalDegree < L) :
    ∑ D ∈ Finset.range L, homogeneousComponent D p = p := by
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show p.totalDegree + 1 ≤ L by omega))
    (fun D _ hD => homogeneousComponent_eq_zero D p (by simp only [Finset.mem_range] at hD; omega))]
  exact sum_homogeneousComponent _

theorem exists_homogeneous_multiple [Fintype σ] [IsDomain R] (hxi : Function.Injective (aeval x : MvPolynomial σ ℂ →ₐ[ℂ] R))
    (hV1 : 1 ∈ V 0) (hx : ∀ i, x i ∈ V 1) (hmul : ∀ j k, ∀ a ∈ V j, ∀ b ∈ V k, a * b ∈ V (j + k))
    (hind : ∀ (s : Finset ℕ) (v : ℕ → R), (∀ k, v k ∈ V k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0)
    (ν k : ℕ) (F : R) (hF : F ∈ V k) (hF0 : F ≠ 0)
    (hint : ∃ p : Polynomial (MvPolynomial σ ℂ), p.Monic ∧ p.eval₂ (aeval x).toRingHom F = 0)
    (hLinDependent : ∀ f : Fin (ν + 1) → R, ∃ P : Fin (ν + 1) → MvPolynomial σ ℂ, P ≠ 0 ∧ ∑ i, aeval x (P i) * f i = 0) :
    ∃ n, n ≤ ν ∧ ∃ N : MvPolynomial σ ℂ, N ≠ 0 ∧ N.IsHomogeneous (k * n) ∧ ∃ s : R, aeval x N = F * s := by
  classical
  letI : Algebra (MvPolynomial σ ℂ) R := (aeval x).toRingHom.toAlgebra
  have halg : ∀ q, algebraMap (MvPolynomial σ ℂ) R q = aeval x q := fun q => rfl
  have hint' : IsIntegral (MvPolynomial σ ℂ) F := hint
  have : Module.IsTorsionFree (MvPolynomial σ ℂ) R := Module.isTorsionFree_iff_algebraMap_injective.2 hxi
  obtain ⟨μ, hMuDef⟩ : ∃ μ, μ = minpoly (MvPolynomial σ ℂ) F := ⟨_, rfl⟩
  have hMonic : μ.Monic := hMuDef ▸ minpoly.monic hint'
  have hAevalZero : Polynomial.aeval F μ = 0 := hMuDef ▸ minpoly.aeval _ _
  obtain ⟨n, hn⟩ : ∃ n, n = μ.natDegree := ⟨_, rfl⟩
  obtain ⟨P, hP0, hPSum⟩ := hLinDependent (fun i => F ^ (i : ℕ))
  let g : Polynomial (MvPolynomial σ ℂ) := ∑ i : Fin (ν + 1), Polynomial.monomial (i : ℕ) (P i)
  have hCoeffEq : ∀ i : Fin (ν + 1), g.coeff i = P i := by
    intro i
    simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext h)
    · simp
  have hg0 : g ≠ 0 := by
    intro h0
    apply hP0
    funext i
    rw [← hCoeffEq i, h0, Polynomial.coeff_zero]
    rfl
  have hNatDeg2 : g.natDegree ≤ ν := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 i.2)
  have hGAeval : Polynomial.aeval F g = 0 := by
    simp only [g, map_sum, Polynomial.aeval_monomial, halg]
    exact hPSum
  have hdvd : μ ∣ g := hMuDef ▸ minpoly.isIntegrallyClosed_dvd hint' hGAeval
  have hNLeNu : n ≤ ν := hn ▸ (Polynomial.natDegree_le_of_dvd hdvd hg0).trans hNatDeg2
  let a : ℕ → MvPolynomial σ ℂ := fun j => μ.coeff j
  let b : ℕ → MvPolynomial σ ℂ := fun j => homogeneousComponent (k * (n - j)) (a j)
  let μ' : Polynomial (MvPolynomial σ ℂ) := ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (b j)
  have hMuCoeff : ∀ j, μ'.coeff j = if j ≤ n then b j else 0 := by
    intro j
    simp only [μ', Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    simp [Nat.lt_succ_iff]
  obtain ⟨degSum, hDegSum⟩ : ∃ degSum, degSum = ∑ j ∈ Finset.range (n + 1), (a j).totalDegree := ⟨_, rfl⟩
  have hDegLe : ∀ j ∈ Finset.range (n + 1), (a j).totalDegree ≤ degSum := fun j hj =>
    hDegSum ▸ Finset.single_le_sum (f := fun j => (a j).totalDegree) (fun _ _ => Nat.zero_le _) hj
  obtain ⟨B, hB⟩ : ∃ B, B = degSum + k * n + 1 := ⟨_, rfl⟩
  let w : ℕ → R := fun D => ∑ j ∈ Finset.range (n + 1),
    (if k * j ≤ D then aeval x (homogeneousComponent (D - k * j) (a j)) * F ^ j else 0)
  have hw : ∀ D, w D ∈ V D := by
    intro D
    refine Submodule.sum_mem _ fun j _ => ?_
    split_ifs with h
    · have h1 := aeval_homogeneous_mem2 V x hV1 hmul hx (homogeneousComponent_isHomogeneous (D - k * j) (a j))
      have h2 := hmul _ _ _ h1 _ (pow_mem_graded5 V hV1 hmul hF j)
      rwa [Nat.sub_add_cancel h] at h2
    · exact Submodule.zero_mem _
  have hsum : ∑ D ∈ Finset.range B, w D = Polynomial.aeval F μ := by
    simp only [w]
    rw [Finset.sum_comm]
    rw [Polynomial.aeval_eq_sum_range, ← hn]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hkj : k * j ≤ B := by
      have := Finset.mem_range.1 hj
      have : k * j ≤ k * n := Nat.mul_le_mul_left _ (by omega)
      rw [hB]; omega
    rw [sum_range_shift_ite (fun D => aeval x (homogeneousComponent D (a j)) * F ^ j) (k * j) B hkj]
    have hMulLe : k * j ≤ k * n := Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    rw [← Finset.sum_mul, ← map_sum, sum_homogeneousComponent_eq (a j) _ (by have := hDegLe j hj; omega),
      Algebra.smul_def, halg]
  have hWeightZero2 : w (k * n) = 0 :=
    hind (Finset.range B) w hw (hsum.trans hAevalZero) (k * n) (Finset.mem_range.2 (by rw [hB]; omega))
  have hAevalMuAlt : Polynomial.aeval F μ' = 0 := by
    rw [← hWeightZero2]
    simp only [μ', w, map_sum, Polynomial.aeval_monomial, halg]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [if_pos (Nat.mul_le_mul_left _ hj'), ← Nat.mul_sub]
  have hLeadOne : b n = 1 := by
    simp only [b, a, Nat.sub_self, mul_zero, homogeneousComponent_zero]
    rw [hn, ← Polynomial.leadingCoeff, hMonic.leadingCoeff]
    simp
  have hMuDegLe : μ'.natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  have hMuMonic : μ'.Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hMuDegLe (by rw [hMuCoeff, if_pos le_rfl, hLeadOne])
  have hMuDeg : μ'.natDegree = n := by
    apply le_antisymm hMuDegLe
    apply Polynomial.le_natDegree_of_ne_zero
    rw [hMuCoeff, if_pos le_rfl, hLeadOne]
    exact one_ne_zero
  have hc0 : μ'.coeff 0 = b 0 := by rw [hMuCoeff, if_pos (Nat.zero_le _)]
  refine ⟨n, hNLeNu, b 0, ?_, ?_, -(Polynomial.aeval F μ'.divX), ?_⟩
  · intro h0
    obtain ⟨q, hq⟩ : Polynomial.X ∣ μ' := Polynomial.X_dvd_iff.2 (by rw [hc0]; exact h0)
    have hQMonic : q.Monic := Polynomial.Monic.of_mul_monic_left Polynomial.monic_X (hq ▸ hMuMonic)
    have hQAeval : Polynomial.aeval F q = 0 := by
      have h1 := hAevalMuAlt
      rw [hq, map_mul, Polynomial.aeval_X] at h1
      exact (mul_eq_zero.1 h1).resolve_left hF0
    have hMinLe := hMuDef ▸ minpoly.min (MvPolynomial σ ℂ) F hQMonic hQAeval
    have hNatDegSucc : μ'.natDegree = q.natDegree + 1 := by rw [hq, Polynomial.natDegree_X_mul hQMonic.ne_zero]
    have := Polynomial.natDegree_le_natDegree hMinLe
    omega
  · show (homogeneousComponent (k * (n - 0)) (a 0)).IsHomogeneous (k * n)
    rw [Nat.sub_zero]
    exact homogeneousComponent_isHomogeneous _ _
  · have h := congrArg (Polynomial.aeval F) (Polynomial.X_mul_divX_add μ')
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, hAevalMuAlt, hc0, halg] at h
    rw [mul_neg, eq_neg_iff_add_eq_zero, add_comm]
    exact h

end PolynomialLifts2

section LocalEstimates5

theorem vanishing_order_bound_holds : homogeneousVanishingImplication := by
  intro hConst exists_psi e
  obtain ⟨c₀, hK⟩ := hConst e
  refine ⟨0, ?_⟩
  intro R _ _ V x δ 𝔇 d hRStep A ev O T ν k F hF hJt hLinDependent hk hF0 hT
  classical
  obtain ⟨hai, -, hDom, hInd⟩ := hK R V x δ 𝔇 d hRStep
  have hdom : IsDomain R := hRStep.dom.1
  obtain ⟨hV1, hx, hmul⟩ := hRStep.inducedMap
  have hint : ∃ p : Polynomial (MvPolynomial (Fin (e + 1)) ℂ), p.Monic ∧ p.eval₂ (aeval x).toRingHom F = 0 := by
    obtain ⟨p, hPMonic, hp⟩ : (matrix_point_norm_two_sided x ⊤).IsIntegralElem F := hRStep.dom.2 F
    refine ⟨p.map (MvPolynomial.map (⊤ : Subring ℂ).subtype), hPMonic.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hp using 2
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [matrix_point_norm_two_sided]
    · intro i
      simp [matrix_point_norm_two_sided]
  have hxi : Function.Injective (aeval x : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] R) := hai
  obtain ⟨n, hNLeNu, N, hNBound, hNHomog, s, hSSpec⟩ := exists_homogeneous_multiple V x hxi hV1 hx hmul hRStep.ind ν k F hF hF0 hint
    (fun f => hLinDependent f (fun _ => Set.mem_univ _))
  have hNMem : aeval x N ∈ V (k * n) := aeval_homogeneous_mem2 V x hV1 hmul hx hNHomog
  have hDMem : aeval x 𝔇 ∈ V (d + 1) := aeval_homogeneous_mem2 V x hV1 hmul hx hRStep.hInvol.1
  have hNKer : ∀ b ∈ T, ∀ t : ℂ, t ≠ 0 → N ∈ RingHom.ker (eval fun i => ev b t (x i)) ^ k := by
    intro b hb t ht
    have hD : eval (fun i => ev b t (x i)) 𝔇 ≠ 0 := by
      rw [← algHom_aeval_eq_eval3 x (ev b t), hJt.hom b t (d + 1) _ hDMem]
      exact mul_ne_zero (pow_ne_zero _ ht) (hT b hb).1
    apply mem_ker_pow_of_iterPderiv_vanish
    apply iterPderiv_vanish_of_twisted 𝔇 N _ hD k
    intro l hl
    rw [← algHom_aeval_eq_eval3 x (ev b t), ← iterOp_aeval_eq_twisted x δ 𝔇 (fun i => (hRStep.shiftDerivation i).2) N l,
      hJt.hom b t _ _ (hDom (k * n) l _ hNMem)]
    have hO : aeval x N ∈ O b ((k - l.length - 1 + 1) + l.length) := by
      rw [show k - l.length - 1 + 1 + l.length = k by omega, hSSpec]
      exact Ideal.mul_mem_right _ _ (hT b hb).2
    have h1 := (hInd A ev O hJt b (k * n) (k - l.length - 1 + 1) (aeval x N) hNMem).1 l hO
    rw [((hJt.ord b).2 _ _ h1).2, mul_zero]
  obtain ⟨r, hr⟩ : ∃ r, r = (e + 1) * n := ⟨_, rfl⟩
  let evalPoint : A × ℕ → Fin (e + 1) → ℂ := fun q i => ev q.1 ((q.2 : ℂ) + 1) (x i)
  let S : Finset (Fin (e + 1) → ℂ) := (T ×ˢ Finset.range (r + 1)).image evalPoint
  have hNDeg : N.totalDegree = k * n := hNHomog.totalDegree hNBound
  obtain ⟨Ψ, hPsiDeg, hPsiVanish, hPsiNe⟩ := exists_psi (Fin (e + 1)) S N k r hNBound
    (by
      intro a ha
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨hQFstMem, -⟩ := Finset.mem_product.1 hq
      exact hNKer q.1 hQFstMem _ (Nat.cast_add_one_ne_zero q.2))
    (by rw [Fintype.card_fin, hNDeg, hr]; nlinarith)
  have hcomp : ∀ b ∈ T, ∀ j, ev b 1 (aeval x (homogeneousComponent j Ψ)) = 0 := by
    intro b hb
    let g : Polynomial ℂ := ∑ j ∈ Finset.range (r + 1),
      Polynomial.C (ev b 1 (aeval x (homogeneousComponent j Ψ))) * Polynomial.X ^ j
    have hg : g = 0 := by
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero g
        (f := fun t : Fin (r + 1) => ((t : ℕ) : ℂ) + 1)
      · intro t t' h
        simp only [add_left_inj, Nat.cast_inj] at h
        exact Fin.ext h
      · intro t
        simp only [g, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have h1 : ∀ j, ev b 1 (aeval x (homogeneousComponent j Ψ)) * (((t : ℕ) : ℂ) + 1) ^ j =
            ev b (((t : ℕ) : ℂ) + 1) (aeval x (homogeneousComponent j Ψ)) := by
          intro j
          rw [hJt.hom b (((t : ℕ) : ℂ) + 1) j _ (aeval_homogeneous_mem2 V x hV1 hmul hx (homogeneousComponent_isHomogeneous j Ψ)),
            mul_comm]
        simp only [h1]
        rw [← map_sum, ← map_sum, sum_homogeneousComponent_eq Ψ (r + 1) (by omega), algHom_aeval_eq_eval3 x]
        exact hPsiNe _ (Finset.mem_image.2 ⟨(b, t), Finset.mem_product.2 ⟨hb, Finset.mem_range.2 t.2⟩, rfl⟩)
      · rw [Fintype.card_fin]
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)) (Nat.lt_succ_self r)
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    intro j
    by_cases hj : j ≤ r
    · have := congrArg (fun p => Polynomial.coeff p j) hg
      simp only [g, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
      simpa [Finset.sum_ite_eq, Nat.lt_succ_iff.2 hj] using this
    · rw [homogeneousComponent_eq_zero j Ψ (by omega), map_zero, map_zero]
  obtain ⟨j, hj⟩ : ∃ j, homogeneousComponent j Ψ ≠ 0 := by
    by_contra h
    push Not at h
    apply hPsiDeg
    rw [← sum_homogeneousComponent Ψ]
    exact Finset.sum_eq_zero fun j _ => h j
  have hJLeR : j ≤ r := by
    by_contra h
    exact hj (homogeneousComponent_eq_zero j Ψ (by omega))
  refine ⟨j, ?_, homogeneousComponent j Ψ, hj, homogeneousComponent_isHomogeneous j Ψ, fun b hb => hcomp b hb j⟩
  rw [hr] at hJLeR
  exact hJLeR.trans (Nat.mul_le_mul_left _ hNLeNu)

end LocalEstimates5

end PureShimura2.Auxiliary56
