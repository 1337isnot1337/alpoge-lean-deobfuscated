/- Reading edition
Proves a linear projection whose kernel meets the cone only at zero is finite on the
quotient, via homogeneous components and finiteness of bounded exponent sets.
-/

module
public import P.AbelianHeights.G.GenericFiniteProjectionIndependence

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private theorem homogeneous_component_mul_homogeneous4 {σ : Type*} (g t : MvPolynomial σ ℂ)
    {a : ℕ} (ht : t.IsHomogeneous a) (n : ℕ) :
    homogeneousComponent n (g * t) =
      if a ≤ n then homogeneousComponent (n - a) g * t else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent g]
  rw [Finset.sum_mul, map_sum]
  have hmem : ∀ j, homogeneousComponent n (homogeneousComponent j g * t) =
      if n = j + a then homogeneousComponent j g * t else 0 := fun j =>
    homogeneousComponent_of_mem
      ((mem_homogeneousSubmodule _ _).2 ((homogeneousComponent_isHomogeneous j g).mul ht))
  rw [Finset.sum_congr rfl fun j _ => hmem j]
  by_cases h : a ≤ n
  · rw [ite_eq_left h, Finset.sum_eq_single (n - a)]
    · rw [ite_eq_left (by omega)]
    · intro j _ hj
      rw [ite_eq_right (by omega)]
    · intro hn
      rw [ite_eq_left (by omega), homogeneousComponent_eq_zero, zero_mul]
      simp only [Finset.mem_range, not_lt] at hn
      omega
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

private theorem cone_projection_algebra_compat {ι : Type} {d : ℕ} {P : Ideal (MvPolynomial ι ℂ)}
    {A : Type*} [CommRing A] [Algebra (MvPolynomial (Fin d) ℂ) A]
    (π : MvPolynomial ι ℂ →+* A) (hπ : ∀ f ∈ P, π f = 0) {L : Fin d → MvPolynomial ι ℂ}
    (hφ : ∀ t, algebraMap (MvPolynomial (Fin d) ℂ) A t = π (aeval (R := ℂ) L t))
    (hL : ∀ j, (L j).IsHomogeneous 1) {N : ι → ℕ}
    (hN : ∀ i, X i ^ N i ∈ Ideal.span
      ((fun f => homogeneousComponent f.totalDegree f) '' (P : Set (MvPolynomial ι ℂ)) ∪
        Set.range L))
    (Q : Submodule (MvPolynomial (Fin d) ℂ) A)
    (hQ : ∀ e : ι →₀ ℕ, (∀ i, e i < N i) → π (monomial e 1) ∈ Q)
    (f : MvPolynomial ι ℂ) : π f ∈ Q := by
  classical
  have hSmul : ∀ t g, t • π g = π (aeval (R := ℂ) L t * g) := by
    intro t g
    rw [Algebra.smul_def, hφ, map_mul]
  have hC : ∀ (c : ℂ) g, π g ∈ Q → π (C c * g) ∈ Q := by
    intro c g h
    have := Q.smul_mem (C c) h
    rwa [hSmul, aeval_C, MvPolynomial.algebraMap_eq] at this
  have hRightMulMem : ∀ j g, π g ∈ Q → π (g * L j) ∈ Q := by
    intro j g h
    have := Q.smul_mem (X j) h
    rwa [hSmul, aeval_X, mul_comm] at this
  suffices key : ∀ n, ∀ g : MvPolynomial ι ℂ, g.totalDegree ≤ n → π g ∈ Q from
    key _ f le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hLowDeg : ∀ g : MvPolynomial ι ℂ, g.totalDegree < n → π g ∈ Q :=
    fun g hg => ih _ hg g le_rfl
  intro g hg
  rw [g.as_sum, map_sum]
  refine Q.sum_mem fun s hs => ?_
  have hDegLe : s.degree ≤ n := (le_totalDegree hs).trans hg
  rw [show monomial s (g.coeff s) = C (g.coeff s) * monomial s 1 by rw [C_mul_monomial, mul_one]]
  apply hC
  by_cases hAllLt : ∀ i, s i < N i
  · exact hQ s hAllLt
  simp only [not_forall, not_lt] at hAllLt
  obtain ⟨i, hi⟩ := hAllLt
  set m := s - Finsupp.single i (N i)
  have hms : m + Finsupp.single i (N i) = s :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hi)
  have hDegAdd : m.degree + N i = s.degree := by
    rw [← hms, map_add, Finsupp.degree_single]
  have hHomog : (X i ^ N i : MvPolynomial ι ℂ).IsHomogeneous (N i) := by
    rw [X_pow_eq_monomial]
    exact isHomogeneous_monomial _ (Finsupp.degree_single _ _)
  have hsplit : monomial s (1 : ℂ) = monomial m 1 * homogeneousComponent (N i) (X i ^ N i) := by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2 hHomog), ite_eq_left rfl,
      X_pow_eq_monomial, monomial_mul_monomial, one_mul, hms]
  obtain ⟨r, c, u, hcu⟩ := Submodule.mem_span_set'.1 (hN i)
  rw [hsplit, ← hcu, map_sum, Finset.mul_sum, map_sum]
  refine Q.sum_mem fun k _ => ?_
  have hHomogeneous14 : (monomial m (1 : ℂ)).IsHomogeneous m.degree := isHomogeneous_monomial _ rfl
  rcases (u k).2 with ⟨f, hf, hfu⟩ | ⟨j, hjEq5⟩
  ·
    set a := f.totalDegree
    rw [smul_eq_mul, ← hfu, homogeneous_component_mul_homogeneous4 _ _
      (homogeneousComponent_isHomogeneous a f)]
    split_ifs with ha
    swap
    · rw [mul_zero, map_zero]
      exact Q.zero_mem
    set w := monomial m (1 : ℂ) * homogeneousComponent (N i - a) (c k)
    have hw : w.IsHomogeneous (m.degree + (N i - a)) :=
      hHomogeneous14.mul (homogeneousComponent_isHomogeneous _ _)
    have htop : homogeneousComponent a f =
        f - ∑ j ∈ Finset.range a, homogeneousComponent j f := by
      have hsum := sum_homogeneousComponent f
      rw [Finset.sum_range_succ] at hsum
      linear_combination hsum
    rw [← mul_assoc, htop, mul_sub, map_sub, Finset.mul_sum, map_sum]
    have hPiZero : π (w * f) = 0 :=
      hπ _ (P.mul_mem_left _ hf)
    rw [hPiZero, zero_sub]
    refine Q.neg_mem (Q.sum_mem fun j hj => hLowDeg _ ?_)
    have hj' := Finset.mem_range.1 hj
    exact lt_of_le_of_lt (hw.mul (homogeneousComponent_isHomogeneous j f)).totalDegree_le
      (by omega)
  ·
    rw [smul_eq_mul, ← hjEq5, homogeneous_component_mul_homogeneous4 _ _ (hL j)]
    split_ifs with h1
    swap
    · rw [mul_zero, map_zero]
      exact Q.zero_mem
    rw [← mul_assoc]
    refine hRightMulMem j _ (hLowDeg _ ?_)
    exact lt_of_le_of_lt
      (hHomogeneous14.mul (homogeneousComponent_isHomogeneous (N i - 1) (c k))).totalDegree_le
      (by omega)

private theorem bounded_exponents_finite {ι : Type} [Fintype ι] (N : ι → ℕ) :
    {e : ι →₀ ℕ | ∀ i, e i < N i}.Finite := by
  classical
  refine (Set.finite_range
    (fun g : ∀ i, Fin (N i) => Finsupp.equivFunOnFinite.symm (fun i => (g i : ℕ)))).subset ?_
  intro e he
  exact ⟨fun i => ⟨e i, he i⟩, by ext i; simp⟩

theorem linear_projection_finite_of_cone : IntegralityFromConeAvoidance := by
  intro ι _ P d a hcone i
  classical
  set L := linearProjectionCoordinates a with hLDef
  have hL : ∀ j, (L j).IsHomogeneous 1 := by
    intro j
    refine IsHomogeneous.sum _ _ _ fun k _ => ?_
    simpa using (isHomogeneous_C (σ := ι) (a j k)).mul (isHomogeneous_X ℂ k)
  have hPowSpan : ∀ i, ∃ N, X i ^ N ∈ Ideal.span
      ((fun f => homogeneousComponent f.totalDegree f) '' (P : Set (MvPolynomial ι ℂ)) ∪
        Set.range L) := by
    intro i
    have hX : X i ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span
        ((fun f => homogeneousComponent f.totalDegree f) '' (P : Set (MvPolynomial ι ℂ)) ∪
          Set.range L))) := by
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [mem_zeroLocus_iff] at hx
      have hx0 : x = 0 := by
        refine hcone x ?_ ?_
        · intro f hf
          have := hx _ (Ideal.subset_span (Or.inl ⟨f, hf, rfl⟩))
          simpa [coe_aeval_eq_eval] using this
        · intro j
          have := hx _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
          simpa [coe_aeval_eq_eval, hLDef, linearProjectionCoordinates] using this
      subst hx0
      simp
    rw [vanishingIdeal_zeroLocus_eq_radical] at hX
    exact hX
  choose N hN using hPowSpan
  let alg : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp (aeval L).toRingHom).toAlgebra
  let _ : Module (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := alg.toModule
  set Q : Submodule (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := Submodule.span _
    ((fun e => Ideal.Quotient.mk P (monomial e (1 : ℂ))) '' {e : ι →₀ ℕ | ∀ i, e i < N i})
  have hQuotMem : ∀ f, Ideal.Quotient.mk P f ∈ Q :=
    cone_projection_algebra_compat (Ideal.Quotient.mk P)
      (fun f hf => Ideal.Quotient.eq_zero_iff_mem.2 hf) (fun _ => rfl) hL hN Q
      (fun e he => Submodule.subset_span ⟨e, he, rfl⟩)
  have : Module.Finite (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := by
    rw [Module.finite_def, Submodule.fg_def]
    refine ⟨(fun e => Ideal.Quotient.mk P (monomial e (1 : ℂ))) '' {e : ι →₀ ℕ | ∀ i, e i < N i},
      (bounded_exponents_finite N).image _, ?_⟩
    rw [eq_top_iff]
    rintro y -
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact hQuotMem f
  obtain ⟨E, hHomogeneous14, hE⟩ := IsIntegral.of_finite (MvPolynomial (Fin d) ℂ)
    (Ideal.Quotient.mk P (X i))
  refine ⟨E, hHomogeneous14, fun x hx => ?_⟩
  rw [mem_zeroLocus_iff] at hx
  let ψ : MvPolynomial ι ℂ ⧸ P →+* ℂ := Ideal.Quotient.lift P (eval x)
    (fun p hp => by simpa [coe_aeval_eq_eval] using hx p hp)
  have hcomp : ψ.comp (algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)) =
      eval (fun j => eval x (L j)) := by
    apply ringHom_ext
    · intro c
      change eval x (aeval (R := ℂ) L (C c : MvPolynomial (Fin d) ℂ)) = _
      simp
    · intro j
      change eval x (aeval (R := ℂ) L (X j : MvPolynomial (Fin d) ℂ)) = _
      simp
  have := congrArg ψ hE
  rw [Polynomial.hom_eval₂, map_zero, hcomp] at this
  have hxi : ψ (Ideal.Quotient.mk P (X i)) = x i := by
    change eval x (X i : MvPolynomial ι ℂ) = x i
    simp
  rw [hxi] at this
  rw [nestedEval, Polynomial.eval_map]
  exact this

end ArithmeticCore.AbelianHeights2
