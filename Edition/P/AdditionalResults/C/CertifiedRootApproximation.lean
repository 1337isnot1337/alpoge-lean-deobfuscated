/- Reading edition
Defines certification that a complex number approximates some conjugate of an algebraic
number via a small polynomial value, proving soundness, eventual validity near embeddings,
and semidecidability.
-/

import P.AdditionalResults.C.ComputableComplexNumbers
import P.AdditionalResults.D.DecidableGaloisConjugacyOfLists
import P.AdditionalResults.C.ComputableSelectionAndRingCoding

namespace Computable2

open Complex Computable2.tailComplementSum Computable2.ComputableAlg Polynomial Filter Topology

def isRootApprox (u : AlgNumbers) (ρ : ℂ) (n : ℕ) : Prop :=
  ∃ f : List ℤ, (∃ a ∈ f, a ≠ 0) ∧
    (∀ y : AlgNumbers, ev (f.map fun a : ℤ => (a : AlgNumbers)) y = 0 → ∃ g : RingAut AlgNumbers, g u = y) ∧
    ‖∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * ρ ^ i‖ < ‖((2 : ℂ)⁻¹ ^ n) ^ f.length‖

theorem aeval_listPoly_eq_sum (f : List ℤ) (ρ : ℂ) :
    aeval ρ (ComputableAlg.polyOfList f) = ∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * ρ ^ i := by
  simp [ComputableAlg.polyOfList, aeval_monomial]

theorem ringHom_aeval_comm4 (e : AlgNumbers →+* ℂ) (g : ℤ[X]) (z : AlgNumbers) : e (aeval z g) = aeval (e z) g := by
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ)]

theorem exists_preimage_root (e : AlgNumbers →+* ℂ) {g : ℤ[X]} (h0 : g ≠ 0) {w : ℂ} (h : aeval w g = 0) :
    ∃ z : AlgNumbers, aeval z g = 0 ∧ e z = w := by
  have h1 : g.map (algebraMap ℤ AlgNumbers) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ AlgNumbers).injective_int).2 h0
  obtain ⟨z, hz⟩ := (IsAlgClosed.splits (g.map (algebraMap ℤ AlgNumbers))).mem_range_of_isRoot h1
    (i := e) (x := w) (by
      rw [IsRoot, Polynomial.map_map, RingHom.ext_int (e.comp _) (algebraMap ℤ ℂ), eval_map,
        ← aeval_def, h])
  exact ⟨z, e.injective (by rw [ringHom_aeval_comm4, hz, h, map_zero]), hz⟩

theorem nonempty_complex_embedding3 : Nonempty (AlgNumbers →+* ℂ) :=
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  ⟨(IsAlgClosed.lift : AlgNumbers →ₐ[ℚ] ℂ).toRingHom⟩

theorem embeddings_differ_by_aut (e e' : AlgNumbers →+* ℂ) : ∃ σ : RingAut AlgNumbers, ∀ z, e' z = e (σ z) := by
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  let _ : Algebra AlgNumbers ℂ := e.toAlgebra
  have : IsScalarTower ℚ AlgNumbers ℂ := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let φ : AlgNumbers →ₐ[ℚ] ℂ := e'.toRatAlgHom
  exact ⟨(φ.restrictNormal' AlgNumbers).toRingEquiv, fun z => (φ.restrictNormal_commutes AlgNumbers z).symm⟩

theorem isRootApprox.sound {u : AlgNumbers} {ρ : ℂ} {n : ℕ} (h : isRootApprox u ρ n) :
    ∃ e : AlgNumbers →+* ℂ, ‖e u - ρ‖ < 1 / 2 ^ n := by
  obtain ⟨f, h0, h1, h2⟩ := h
  obtain ⟨e⟩ := nonempty_complex_embedding3
  by_contra hc
  push Not at hc
  have hGNeZero7 := polyOfList_ne_zero_iff.2 h0
  have g1 : (ComputableAlg.polyOfList f).map (algebraMap ℤ ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int).2 hGNeZero7
  rw [← aeval_listPoly_eq_sum, ← eval_map_algebraMap, (IsAlgClosed.splits _).eval_eq_prod_roots, norm_mul,
    leadingCoeff_map_of_injective (algebraMap ℤ ℂ).injective_int] at h2
  have a1 : (1 : ℝ) ≤ ‖algebraMap ℤ ℂ (ComputableAlg.polyOfList f).leadingCoeff‖ := by
    rw [eq_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.2 hGNeZero7)
  have a2 : ∀ s : Multiset ℂ, (∀ w ∈ s, 1 / 2 ^ n ≤ ‖ρ - w‖) →
      (1 / 2 ^ n : ℝ) ^ s.card ≤ ‖(s.map (ρ - ·)).prod‖ := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons w s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
      exact mul_le_mul (hs w (by simp)) (ih fun x hx => hs x (by simp [hx])) (by positivity)
        (norm_nonneg _)
  have a3 := a2 ((ComputableAlg.polyOfList f).map (algebraMap ℤ ℂ)).roots fun w hw => by
    have := (mem_roots g1).1 hw
    rw [IsRoot, eval_map_algebraMap] at this
    obtain ⟨y, hyEquiv, y2⟩ := exists_preimage_root e hGNeZero7 this
    obtain ⟨σ, hσ⟩ := h1 y ((aeval_polyOfList_eq_ev f y).symm.trans hyEquiv)
    have := hc (e.comp (σ : AlgNumbers →+* AlgNumbers))
    rw [norm_sub_rev, ← y2, ← hσ]
    exact this
  have hNormSub4 : ((ComputableAlg.polyOfList f).map (algebraMap ℤ ℂ)).roots.card ≤ f.length :=
    (card_roots' _).trans (natDegree_map_le.trans ((list_poly_natDegree_le f).trans (by omega)))
  have hPowLe66 : (1 / 2 ^ n : ℝ) ^ f.length ≤ (1 / 2 ^ n : ℝ) ^ _ :=
    pow_le_pow_of_le_one (by positivity)
      ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) hNormSub4
  have hNormPow : ‖((2 : ℂ)⁻¹ ^ n) ^ f.length‖ = (1 / 2 ^ n : ℝ) ^ f.length := by simp
  rw [hNormPow] at h2
  nlinarith [norm_nonneg (Multiset.map (ρ - ·) ((ComputableAlg.polyOfList f).map (algebraMap ℤ ℂ)).roots).prod]

theorem isRootApprox.controlled_approx_of_same_point (e : AlgNumbers →+* ℂ) (u : AlgNumbers) (n : ℕ) : ∀ᶠ ρ in 𝓝 (e u), isRootApprox u ρ n := by
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  have hu : IsAlgebraic ℚ u := (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic u
  obtain ⟨g, hGNeZero7, hg⟩ : ∃ g : ℤ[X], g ≠ 0 ∧ ∀ y : AlgNumbers, aeval y g = 0 ↔ aeval y (minpoly ℚ u) = 0 := by
    refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) (minpoly ℚ u),
      fun h => minpoly.ne_zero hu.isIntegral (IsFractionRing.integerNormalization_eq_zero_iff.1 h),
      fun y => ?_⟩
    obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (minpoly ℚ u)
    rw [← aeval_map_algebraMap ℚ, h]
    have := nonZeroDivisors.ne_zero hb
    simp [this]
  obtain ⟨f, rfl⟩ : ∃ f, ComputableAlg.polyOfList f = g := by
    refine ⟨(List.range (g.natDegree + 1)).map g.coeff, ?_⟩
    ext i
    rw [coeff_polyOfList]
    by_cases hi : i < g.natDegree + 1
    · simp [hi]
    · rw [List.getD_eq_default _ _ (by simpa using hi), coeff_eq_zero_of_natDegree_lt (by omega)]
  have hc : Continuous fun ρ : ℂ =>
      ‖∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * ρ ^ i‖ := by fun_prop
  have h0 : ‖∑ i ∈ Finset.range f.length, ((f.getD i 0 : ℤ) : ℂ) * e u ^ i‖ <
      ‖((2 : ℂ)⁻¹ ^ n) ^ f.length‖ := by
    rw [← aeval_listPoly_eq_sum, ← ringHom_aeval_comm4, (hg u).2 (minpoly.aeval ℚ u), map_zero, norm_zero]
    simp
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h0] with ρ hρ
  refine ⟨f, polyOfList_ne_zero_iff.1 hGNeZero7, fun y hy => ?_, hρ⟩
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hu ((hg y).1 ((aeval_polyOfList_eq_ev f y).trans hy))
  exact ⟨σ.toRingEquiv, hσ⟩

theorem computable_inv_two_pow {A : Type} [Primcodable A] {n : A → ℕ} (hn : Computable n) :
    KernelTestBounds fun a => (2 : ℂ)⁻¹ ^ n a :=
  KernelTestBounds.pow (f := fun _ => (2 : ℂ)⁻¹)
    (((KernelTestBounds.exists_aux_bound_of_ack_estimates (Computable.const 2)).inv2 fun _ => by norm_num).congr6 fun _ => by simp) hn

theorem isRootApprox.withTensor [Primcodable AlgNumbers] [ComputableArith] {A : Type} [Primcodable A] {u : A → AlgNumbers} {ρ : A → ℂ}
    {n : A → ℕ} (hu : Computable u) (hρ : KernelTestBounds ρ) (hn : Computable n) :
    REPred fun a => isRootApprox (u a) (ρ a) (n a) := by
  obtain ⟨R, r1, r2⟩ := exists_computable_roots
  have h1 : ComputablePred fun x : A × List ℤ => (∃ a ∈ x.2, a ≠ 0) ∧
      ∀ y ∈ R (x.2.map fun a : ℤ => (a : AlgNumbers)), ∃ g : RingAut AlgNumbers, [u x.1].map g = [y] :=
    pred_and (pred_exists_mem_list (r := fun _ (a : ℤ) => a ≠ 0) (pred_eq (by fun_prop) (by fun_prop)).not (by fun_prop))
      (pred_forall_mem_list (r := fun (x : A × List ℤ) y => ∃ g : RingAut AlgNumbers, [u x.1].map g = [y])
        (GaloisConjugacy.computable_list_conjugacy listConjugacy_decidable (by fun_prop) (by fun_prop)) (by fun_prop))
  have h2 : KernelTestBounds fun x : A × List ℤ =>
      ∑ i ∈ Finset.range x.2.length, ((x.2.getD i 0 : ℤ) : ℂ) * ρ x.1 ^ i :=
    KernelTestBounds.sum_range2 (s := fun y : (A × List ℤ) × ℕ => ((y.1.2.getD y.2 0 : ℤ) : ℂ) * ρ y.1.1 ^ y.2)
      ((KernelTestBounds.int (by fun_prop)).mul ((hρ.comp (by fun_prop)).pow Computable.snd)) (by fun_prop)
  have h3 : KernelTestBounds fun x : A × List ℤ => ((2 : ℂ)⁻¹ ^ n x.1) ^ x.2.length :=
    (computable_inv_two_pow (by fun_prop)).pow (by fun_prop)
  refine (ComputableAlg.re_pred_exists (ComputableAlg.rePred_and h1.to_re (h2.rePred_norm_lt h3))).of_eq fun a => exists_congr fun f => ?_
  rw [and_assoc]
  refine and_congr_right fun ⟨c, hc, c0⟩ => and_congr_left' (forall_congr' fun y => ?_)
  rw [r2 _ ⟨c, List.mem_map.2 ⟨c, hc, rfl⟩, by simpa using c0⟩]
  simp

theorem exists_small_of_integer_combos {k : ℕ} {T : Type} (L : List T) (v : T → Fin k → ℂ) {ε : ℝ}
    (h : ∀ l : Fin k → Fin (L.length + 1), ∃ t ∈ L, ‖∑ j, (l j : ℂ) * v t j‖ < ε / 2) :
    ∃ t ∈ L, ∀ j, ‖v t j‖ < ε := by
  classical
  by_contra hc
  push Not at hc
  let B : T → Finset (Fin k → Fin (L.length + 1)) := fun t =>
    Finset.univ.filter fun l => ‖∑ j, (l j : ℂ) * v t j‖ < ε / 2
  have h1 : ∀ t ∈ L.toFinset, (B t).card * (L.length + 1) ≤
      Fintype.card (Fin k → Fin (L.length + 1)) := by
    intro t ht
    obtain ⟨j, hj⟩ := hc t (List.mem_toFinset.1 ht)
    have : Function.Injective fun x : B t × Fin (L.length + 1) => Function.update x.1.1 j x.2 := by
      rintro ⟨⟨l, hl⟩, m⟩ ⟨⟨l', hl'⟩, m'⟩ hh
      have e1 : m = m' := by simpa using congrFun hh j
      have e2 : ∀ i, i ≠ j → l i = l' i := fun i hi => by simpa [hi] using congrFun hh i
      have hljEq : l j = l' j := by
        by_contra hljEq
        have a1 := (Finset.mem_filter.1 hl).2
        have a2 := (Finset.mem_filter.1 hl').2
        have a3 : ∑ i, (l i : ℂ) * v t i - ∑ i, (l' i : ℂ) * v t i =
            (((l j : ℕ) : ℤ) - ((l' j : ℕ) : ℤ) : ℤ) * v t j := by
          rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j
            (fun i _ hi => by rw [e2 i hi, sub_self]) (by simp)]
          push_cast; ring
        have hNormSub4 := norm_sub_le (∑ i, (l i : ℂ) * v t i) (∑ i, (l' i : ℂ) * v t i)
        rw [a3, norm_mul, Complex.norm_intCast] at hNormSub4
        have hPowLe66 : (1 : ℝ) ≤ |((((l j : ℕ) : ℤ) - ((l' j : ℕ) : ℤ) : ℤ) : ℝ)| := by
          have : ((l j : ℕ) : ℤ) - ((l' j : ℕ) : ℤ) ≠ 0 := fun h0 => hljEq (Fin.ext (by omega))
          exact_mod_cast Int.one_le_abs this
        nlinarith [norm_nonneg (v t j)]
      have : l = l' := funext fun i => by
        by_cases hi : i = j
        · rw [hi, hljEq]
        · exact e2 i hi
      subst this e1
      rfl
    simpa using Fintype.card_le_of_injective _ this
  have h2 : (Finset.univ : Finset (Fin k → Fin (L.length + 1))) ⊆ L.toFinset.biUnion B :=
    fun l _ => by
      obtain ⟨t, ht, h3⟩ := h l
      exact Finset.mem_biUnion.2 ⟨t, List.mem_toFinset.2 ht, by simpa [B] using h3⟩
  have h3 := (Finset.card_le_card h2).trans Finset.card_biUnion_le
  have h4 := Finset.sum_le_card_nsmul _ _ _ h1
  rw [← Finset.sum_mul, smul_eq_mul] at h4
  rw [Finset.card_univ] at h3
  have h5 := List.toFinset_card_le L
  have hCardPos : 0 < Fintype.card (Fin k → Fin (L.length + 1)) := Fintype.card_pos
  nlinarith

end Computable2
