/- Reading edition
Shows the masked chart pushforward of a smooth ternary form stays irreducible over the
algebraic closure, using a ring isomorphism for the chart and the fact that nonsingular
plane curves are irreducible.
-/

import P.ExplicitBounds.P.PlaneCurveChartDefinitions

noncomputable section
namespace ArithBounds.EffectiveMordell2.PlaneCurveChart
open ArithmeticCore

section IrreducibleCriteria
open MvPolynomial

variable {k : Type*} [Field k] {n : ℕ}

private def killFirstVars (k : Type*) [Field k] (n j : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] MvPolynomial (Fin n) k :=
  aeval fun i => if (i : ℕ) < j then 0 else X i

private theorem kill_first_vars_succ_comp (j : ℕ) :
    (killFirstVars k n (j + 1)).comp (killFirstVars k n j) = killFirstVars k n (j + 1) := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases h : (i : ℕ) < j
  · simp [killFirstVars, h, lt_asymm h]
  · simp [killFirstVars, h]

private theorem ker_kill_first_vars_lt_succ (j : ℕ) (hj : j < n) :
    RingHom.ker (killFirstVars k n j) < RingHom.ker (killFirstVars k n (j + 1)) := by
  refine lt_of_le_of_ne (fun p hp => ?_) (fun h => ?_)
  · rw [RingHom.mem_ker] at hp ⊢
    rw [← kill_first_vars_succ_comp, AlgHom.comp_apply, hp, map_zero]
  · have h1 : (X ⟨j, hj⟩ : MvPolynomial (Fin n) k) ∈ RingHom.ker (killFirstVars k n (j + 1)) := by
      simp [RingHom.mem_ker, killFirstVars]
    rw [← h, RingHom.mem_ker] at h1
    simp [killFirstVars] at h1

private theorem three_le_height_of_ker_le (hn : 3 ≤ n) (m : Ideal (MvPolynomial (Fin n) k)) [m.IsPrime]
    (hm : RingHom.ker (killFirstVars k n 3) ≤ m) : 3 ≤ m.height := by
  have : ∀ j, (RingHom.ker (killFirstVars k n j)).IsPrime := fun j => RingHom.ker_isPrime _
  have hHeightSucc := Order.add_one_le_of_lt
    (Ideal.height_strict_mono_of_isPrime (ker_kill_first_vars_lt_succ (k := k) (n := n) 0 (by omega)))
  have h12 := Order.add_one_le_of_lt
    (Ideal.height_strict_mono_of_isPrime (ker_kill_first_vars_lt_succ (k := k) (n := n) 1 (by omega)))
  have h23 := Order.add_one_le_of_lt
    (Ideal.height_strict_mono_of_isPrime (ker_kill_first_vars_lt_succ (k := k) (n := n) 2 (by omega)))
  calc (3 : ℕ∞) = 0 + 1 + 1 + 1 := by norm_num
    _ ≤ (RingHom.ker (killFirstVars k        n 0)).height + 1 + 1 + 1 := by gcongr; exact zero_le
    _ ≤ (RingHom.ker (killFirstVars k        n 1)).height + 1 + 1 := by gcongr
    _ ≤ (RingHom.ker (killFirstVars k        n 2)).height + 1 := by gcongr
    _ ≤ (RingHom.ker (killFirstVars k        n 3)).height := h23
    _ ≤ m.height := Ideal.height_mono hm

private theorem exists_common_nonzero_zero (L : Type*) [Field L] [Algebra k L] [IsAlgClosed L]
    (hn : 3 ≤ n)
    (A B : MvPolynomial (Fin n) k) (hA : aeval (0 : Fin n → L) A = 0)
    (hB : aeval (0 : Fin n → L) B = 0) :
    ∃ x : Fin n → L, x ≠ 0 ∧ aeval x A = 0 ∧ aeval x B = 0 := by
  by_contra! h
  let I : Ideal (MvPolynomial (Fin n) k) := Ideal.span {A, B}
  let m : Ideal (MvPolynomial (Fin n) k) := RingHom.ker (aeval (R := k) (0 : Fin n → L))
  have hmp : m.IsPrime := RingHom.ker_isPrime _
  have hIm : I ≤ m := by
    rw [Ideal.span_le]
    rintro p (rfl | rfl)
    · exact hA
    · exact hB
  have hRadical : I.radical = m := by
    apply le_antisymm
    · exact (Ideal.radical_mono hIm).trans hmp.radical.le
    · rw [← vanishingIdeal_zeroLocus_eq_radical (K := L)]
      intro p hp
      rw [mem_vanishingIdeal_iff]
      intro x hx
      rw [mem_zeroLocus_iff] at hx
      have hxA := hx A (Ideal.subset_span (by simp))
      have hxB := hx B (Ideal.subset_span (by simp))
      by_cases hx0 : x = 0
      · subst hx0
        exact hp
      · exact absurd hxB (h x hx0 hxA)
  have hMinimal : m ∈ I.minimalPrimes := by
    rw [← Ideal.radical_minimalPrimes, hRadical, Ideal.minimalPrimes_eq_subsingleton_self]
    exact Set.mem_singleton _
  have hle := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes I m hMinimal
  have hcard : Cardinal.mk ({A, B} : Set (MvPolynomial (Fin n) k)) ≤ 2 :=
    Cardinal.mk_insert_le.trans (by rw [Cardinal.mk_singleton]; norm_num)
  have hSpanRank : Cardinal.toENat (Submodule.spanRank I) ≤ 2 := by
    have := Cardinal.toENat.monotone'
      ((Submodule.spanRank_span_le_card (R := MvPolynomial (Fin n) k) _).trans hcard)
    simpa using this
  have h3 : 3 ≤ m.height := three_le_height_of_ker_le hn m fun p hp => by
    rw [RingHom.mem_ker] at hp ⊢
    have hcomp : (aeval (R := k) (0 : Fin n → L)).comp (killFirstVars k n 3) = aeval 0 := by
      apply MvPolynomial.algHom_ext
      intro i
      by_cases hi : (i : ℕ) < 3 <;> simp [killFirstVars, hi]
    rw [← hcomp, AlgHom.comp_apply, hp, map_zero]
  have := h3.trans (hle.trans hSpanRank)
  norm_num at this

private theorem top_component_mul (a b : MvPolynomial (Fin n) k) :
    homogeneousComponent (a.totalDegree + b.totalDegree) (a * b) =
      homogeneousComponent a.totalDegree a * homogeneousComponent b.totalDegree b := by
  have hHomComp : ∀ i j, homogeneousComponent (a.totalDegree + b.totalDegree)
      (homogeneousComponent i a * homogeneousComponent j b) =
        if a.totalDegree + b.totalDegree = i + j then
          homogeneousComponent i a * homogeneousComponent j b else 0 := fun i j =>
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      ((homogeneousComponent_isHomogeneous i a).mul (homogeneousComponent_isHomogeneous j b)))
  rw [show a * b = ∑ i ∈ Finset.range (a.totalDegree + 1), ∑ j ∈ Finset.range (b.totalDegree + 1),
      homogeneousComponent i a * homogeneousComponent j b by
    rw [← Finset.sum_mul_sum, sum_homogeneousComponent, sum_homogeneousComponent]]
  simp_rw [map_sum, hHomComp]
  rw [Finset.sum_eq_single a.totalDegree]
  · rw [Finset.sum_eq_single b.totalDegree]
    · simp
    · intro j hj hNonzero
      rw [Finset.mem_range] at hj
      exact ite_eq_right_iff.mpr fun _ => by omega
    · intro hj
      simp at hj
  · intro i hi hNonzero
    rw [Finset.mem_range] at hi
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    exact ite_eq_right_iff.mpr fun _ => by omega
  · intro hi
    simp at hi

private theorem totalDegree_pos_of_not_unit {p : MvPolynomial (Fin n) k} (hp : p ≠ 0)
    (hu : ¬IsUnit p) :
    0 < p.totalDegree := by
  by_contra h0
  have hDegZero : p.totalDegree = 0 := by omega
  obtain ⟨c, hc⟩ : ∃ c, p = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp hDegZero⟩
  refine hu (isUnit_iff_eq_C_of_isReduced.mpr ⟨c, isUnit_iff_ne_zero.mpr fun hc0 => hp ?_, hc⟩)
  rw [hc, hc0, map_zero]

private theorem aeval_zero_homogeneousComponent_pos (L : Type*) [Field L] [Algebra k L]
    (p : MvPolynomial (Fin n) k)
    {d : ℕ} (hd : 0 < d) : aeval (0 : Fin n → L) (homogeneousComponent d p) = 0 := by
  rw [MvPolynomial.aeval_zero, constantCoeff_eq, coeff_homogeneousComponent]
  simp [hd.ne]

private theorem irreducible_of_nonsingular {K : Type*} [Field K] [IsAlgClosed K] {N : ℕ}
    {G : MvPolynomial (Fin 3) K} (hG : G.IsHomogeneous N)
    (hSmooth11 : ∀ P : Fin 3 → K, P ≠ 0 → ∃ i, eval P (pderiv i G) ≠ 0) : Irreducible G := by
  have hP : (Pi.single 0 1 : Fin 3 → K) ≠ 0 := fun h => by simpa using congrFun h 0
  have hnc : ∀ r : K, G ≠ C r := by
    rintro r rfl
    obtain ⟨i, hi⟩ := hSmooth11 _ hP
    simp at hi
  have hGNeZero : G ≠ 0 := by simpa using hnc 0
  have hGDegree : G.totalDegree = N := hG.totalDegree hGNeZero
  have hGNotUnit : ¬IsUnit G := fun hu => by
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp hu
    exact hnc r hr
  refine irreducible_iff.mpr ⟨hGNotUnit, fun a b hab => ?_⟩
  by_contra! hNonzero
  obtain ⟨ha, hb⟩ := hNonzero
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hGNeZero (by simpa using hab)
  have hBNeZero : b ≠ 0 := by
    rintro rfl
    exact hGNeZero (by simpa using hab)
  have hAB : G = homogeneousComponent a.totalDegree a * homogeneousComponent b.totalDegree b := by
    have h1 := top_component_mul a b
    rw [← totalDegree_mul_of_isDomain ha0 hBNeZero, ← hab, hGDegree,
      homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hG), ite_eq_left rfl] at h1
    exact h1
  obtain ⟨x, hx0, hxA, hxB⟩ := exists_common_nonzero_zero K le_rfl _ _
    (aeval_zero_homogeneousComponent_pos K a (totalDegree_pos_of_not_unit ha0 ha))
    (aeval_zero_homogeneousComponent_pos K b (totalDegree_pos_of_not_unit hBNeZero hb))
  obtain ⟨i, hi⟩ := hSmooth11 x hx0
  apply hi
  rw [hAB, Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul]
  rw [show eval x (homogeneousComponent a.totalDegree a) = 0 from hxA,
    show eval x (homogeneousComponent b.totalDegree b) = 0 from hxB]
  ring

end IrreducibleCriteria

open D Polynomial

variable {F : Type} [Field F]

private theorem map_shear_hom {L : Type} [Field L] (φ : F →+* L) (u v : F)
    (G : MvPolynomial (Fin 3) F) :
    (shearHom u v G).map (MvPolynomial.map φ) = shearHom (φ u) (φ v) (MvPolynomial.map φ G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [shearHom]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, MvPolynomial.map_X]
    rw [hp]
    congr 1
    fin_cases i <;> simp [shearHom]

private def chartInverse {K : Type} [Field K] (u v : K) : (BinaryPolynomial K)[X] →+* MvPolynomial (Fin 3) K :=
  Polynomial.eval₂RingHom (MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0 - MvPolynomial.C u * MvPolynomial.X 1,
      MvPolynomial.X 2 - MvPolynomial.C v * MvPolynomial.X 1]) (MvPolynomial.X 1)

private def chartEquiv {K : Type} [Field K] (u v : K) : MvPolynomial (Fin 3) K ≃+* (BinaryPolynomial K)[X] :=
  RingEquiv.ofRingHom (shearHom u v).toRingHom (chartInverse u v)
    (by
      refine Polynomial.ringHom_ext' (MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)) ?_
      · simp [chartInverse, shearHom]
      · fin_cases i <;> simp [chartInverse, shearHom]
      · simp [chartInverse, shearHom])
    (by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp [chartInverse, shearHom]
      · fin_cases i <;> simp [chartInverse, shearHom])

theorem masked_pushforward_abs_irreducible {N : ℕ} {G : MvPolynomial (Fin 3) F} (hS : ProjectiveSmoothnessCondition N G) {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) :
        Irreducible (lift (AlgebraicClosure F) (normalizedShear G u v)) := by
  have hc' : algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G) ≠ 0 :=
    (_root_.map_ne_zero _).mpr hc
  have hLiftEq : lift (AlgebraicClosure F) (normalizedShear G u v) =
      Polynomial.C (MvPolynomial.C (algebraMap F (AlgebraicClosure F)
          (MvPolynomial.eval ![u, 1, v] G))⁻¹) *
        chartEquiv (algebraMap F (AlgebraicClosure F) u) (algebraMap F (AlgebraicClosure F) v)
          (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G) := by
    simp [lift, normalizedShear, chartEquiv, map_shear_hom]
  have hu : IsUnit (Polynomial.C (MvPolynomial.C
      (algebraMap F (AlgebraicClosure F) (MvPolynomial.eval ![u, 1, v] G))⁻¹) :
          (BinaryPolynomial (AlgebraicClosure F))[X]) :=
    ((isUnit_iff_ne_zero.mpr (inv_ne_zero hc')).map MvPolynomial.C).map Polynomial.C
  rw [hLiftEq, irreducible_isUnit_mul hu, MulEquiv.irreducible_iff]
  exact irreducible_of_nonsingular (hS.1.map _) hS.2

end ArithBounds.EffectiveMordell2.PlaneCurveChart
