/- Reading edition
Combines denominator clearing, projection, and prime ideal estimates to bound rational
images, minimal primes, common multiples, coordinate restrictions, and transcendental
adjunctions.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.B.BoundedPolynomialMonotonicity
import P.AdditionalResults.P.PolynomialProjectionAndKernelDescent
set_option autoImplicit false
open MvPolynomial IntermediateField BoundContext ArithmeticBackground BoundConditions
open Fintype (card)
open scoped Classical
noncomputable section

namespace ImportedFramework.K.KernelConditions
variable {K σ κ : Type} [Field K] [Algebra Qbar K] {g : ℕ}
theorem exists_clear_denominators10 (p q : κ → MvPolynomial σ Qbar) (P : MvPolynomial κ Qbar) : ∃ D Q : MvPolynomial σ Qbar, ∀ (L : Type) [Field L] [Algebra Qbar L]
    (z : σ → L) (w : κ → L), (∀ l, aeval z (q l) ≠ 0 ∧ aeval z (q l) * w l = aeval z (p l)) → aeval z D ≠ 0 ∧ aeval z D * aeval w P = aeval z Q := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨1, MvPolynomial.C c, fun L _ _ z w _ => by simp⟩
  | add P P' a b =>
    obtain ⟨⟨D, Q, a⟩, D', Q', b⟩ := And.intro a b
    refine ⟨D * D', D' * Q + D * Q', fun L _ _ z w h => ?_⟩
    simp only [map_mul, map_add]
    exact ⟨mul_ne_zero (a L z w h).1 (b L z w h).1, by rw [← (a L z w h).2, ← (b L z w h).2]; ring⟩
  | mul_X P l a =>
    obtain ⟨D, Q, a⟩ := a
    refine ⟨D * q l, Q * p l, fun L _ _ z w h => ?_⟩
    simp only [map_mul, aeval_X]
    exact ⟨mul_ne_zero (a L z w h).1 (h l).1, by rw [← (a L z w h).2, ← (h l).2]; ring⟩
variable [Fintype σ]
theorem eq_zero_of_zsmul_eq_zero (right_base_of_compatible_forms : polynomialClosureProperties) (c : card σ + 2 ≤ g) {P Q : MvPolynomial σ Qbar} (p : productCoeff g P) (q : productCoeff g Q) :
    productCoeff (U 1 g) (P + Q) ∧ productCoeff (U 1 g) (P * Q) := by
  have := (right_base_of_compatible_forms Qbar σ (Fin 2) g (by rwa [Fintype.card_fin])).2.1 ![P, Q] (Fin.forall_fin_two.2 ⟨p, q⟩)
  rw [Fin.sum_univ_two, Fin.prod_univ_two] at this
  exact this
theorem kernel_consequences_of_maximal_defect (cmp : HolomorphicCoordinateHeightComparison) (c : card σ ≤ g) (hPrimeRealized : ∀ p : Ideal (MvPolynomial σ Qbar), p.IsPrime → ∃ z : σ → K, defectIdeal Qbar z = p)
    {S : Set (σ → K)} (d : sectionDefect g S) {z : σ → K} (m : z ∈ S) (h : ∀ z' ∈ S, defectIdeal Qbar z' ≤ defectIdeal Qbar z → defectIdeal Qbar z ≤ defectIdeal Qbar z') :
    KernelConsequences (U 20 g) (defectIdeal Qbar z) := by
  obtain ⟨p, a, b, l, e⟩ := cmp K σ Empty g (by simpa using c) S z d m
  obtain ⟨z', rfl⟩ := hPrimeRealized p a
  rw [← le_antisymm l (h z' (e z' (FrameworkConditions.self z')) l)]
  exact b
theorem all (right_base_of_compatible_forms : polynomialClosureProperties) (c : card σ ≤ g) (N : Submonoid (MvPolynomial σ Qbar)) : ∃ P ∈ N, productCoeff (U 2 g) P ∧ ∀ Q ∈ N, Q ≠ 0 → productCoeff g Q → Q ∣ P := by
  obtain ⟨F, a, b, d, e⟩ := exists_finset_prod_mem_submonoid_and_dvd_prod (g := g) (right_base_of_compatible_forms Qbar σ Empty g (by simpa using c)).2.2.2.1
    (fun i l => boundedPoly_C (Nat.zero_lt_of_lt l) (Int.cast_natCast (R := Qbar) i ▸ boundedNum_int (q := i) l)) N
  exact ⟨_, d, ((right_base_of_compatible_forms Qbar σ F (U 1 g) (by rw [Fintype.card_coe]; omega)).2.1 Subtype.val fun l =>
    productCoeff.mono (b l.1 l.2) (le_U 1 g)).2.mono (uniform_comp_le (b := 1) le_rfl), e⟩
variable [Fintype κ]
theorem proj (hEquivExt3 : equivalenceExtension) [i : IsAlgClosed K] (c : card κ + card σ ≤ g) (R : (κ → K) → (σ → K) → Prop)
    (h : ∀ w z w' z', Condition g (Sum.elim w z) (Sum.elim w' z') → R w z → R w' z') : sectionDefect (U 9 g) {w | ∃ z, R w z} :=
  fun w w' s ⟨z, r⟩ => ((hEquivExt3 K κ σ g c i).1 K w w' z s).imp fun z' e => h w z w' z' e r
theorem commutant_bound_of_pow_sub (cmp : HolomorphicCoordinateHeightComparison) (hEquivExt3 : equivalenceExtension) (hundred_le_lam : boundedCommonFieldExtension) (right_base_of_compatible_forms : polynomialClosureProperties) (c : card σ + card κ ≤ g) (a : σ → K) (b : κ → K) (h : BoundedDefectTuple g a)
    (q : ∀ l, boundedRationalExpr g a (b l)) : BoundedDefectTuple (U 35 g) b := by
  obtain ⟨L, _, _, _, _, _, -, hPrimeRealized⟩ := hundred_le_lam Qbar K
  choose p q p1 quotOfSize_one n e using q
  let j := IsScalarTower.toAlgHom Qbar K L
  have ev : ∀ {τ : Type} (z : τ → K) (P : MvPolynomial τ Qbar), aeval (j ∘ z) P = j (aeval z P) := fun z P => (comp_aeval_apply z j P).symm
  have hDefectIdealComp : ∀ {τ : Type} (z : τ → K), defectIdeal Qbar (j ∘ z) = defectIdeal Qbar z := fun z => Ideal.ext fun P =>
    show aeval (j ∘ z) P = 0 ↔ aeval z P = 0 by rw [ev, map_eq_zero]
  have g1 : g + 65536 ≤ U 1 g := add_le_U_succ 0 g
  have hUThreeBound := le_U 3 g
  have sectionDefect_of_kernelConsequences := proj (K := L) (κ := κ) (σ := σ) (g := U 3 g) hEquivExt3 (by omega) (fun w z => defectIdeal Qbar a ≤ defectIdeal Qbar z ∧
      ∀ l, aeval z (q l) ≠ 0 ∧ aeval z (q l) * w l = aeval z (p l)) fun w z w' z' s r => by
    have t : ∀ P : MvPolynomial σ Qbar, productCoeff g P → productCoeff (U 1 g) (rename Sum.inr P : MvPolynomial (κ ⊕ σ) Qbar) := fun P u =>
      (u.mono (le_U 1 g)).reindex2 (by omega) Sum.inr_injective
    have u : ∀ P : MvPolynomial σ Qbar, productCoeff g P → (aeval z P = 0 ↔ aeval z' P = 0) := fun P v => by
      simpa only [aeval_rename, Sum.elim_comp_inr] using s _ ((t P v).mono (uniform_mono (by omega) le_rfl))
    refine ⟨h.2.le fun P m v => (u P v).1 (r.1 m), fun l => ⟨mt (u _ (quotOfSize_one l)).2 (r.2 l).1, ?_⟩⟩
    have cc : card (κ ⊕ σ) + 2 ≤ U 1 g := by rw [Fintype.card_sum]; omega
    have := s _ ((eq_zero_of_zsmul_eq_zero right_base_of_compatible_forms (cc.trans (le_U 1 _)) (eq_zero_of_zsmul_eq_zero right_base_of_compatible_forms cc (t _ (quotOfSize_one l)) (poly_bound_X (by omega) (.inl l))).2
      (eq_zero_of_zsmul_eq_zero right_base_of_compatible_forms cc (boundedPoly_C (by omega) (boundedNum_int (q := -1) (by omega))) (t _ (p1 l))).2).1.mono (uniform_comp_le (b := 2) (uniform_comp_le (b := 1) le_rfl)))
    simp only [map_add, map_mul, aeval_rename, Sum.elim_comp_inr, aeval_X, Sum.elim_inl, Int.cast_neg, Int.cast_one, map_neg, map_one,
      neg_one_mul, add_neg_eq_zero] at this
    exact this.1 (r.2 l).2
  have hR : ∀ l, aeval (j ∘ a) (q l) ≠ 0 ∧ aeval (j ∘ a) (q l) * (j ∘ b) l = aeval (j ∘ a) (p l) := fun l => by
    rw [ev, ev]
    exact ⟨(map_ne_zero j).2 (n l), (map_mul j _ _).symm.trans (congrArg j (e l))⟩
  refine ⟨(le_add_self.trans c).trans (le_U _ _), ?_⟩
  rw [← hDefectIdealComp b]
  refine (kernel_consequences_of_maximal_defect cmp (((le_add_self.trans c).trans hUThreeBound).trans (le_U 9 _)) (hPrimeRealized κ).1 sectionDefect_of_kernelConsequences (z := j ∘ b) ⟨j ∘ a, (hDefectIdealComp a).ge, hR⟩
    fun w r _ P m => ?_).mono (uniform_comp_le (b := 12) (uniform_comp_le (b := 3) le_rfl))
  obtain ⟨z, r1, r2⟩ := r
  obtain ⟨D, Q, y⟩ := exists_clear_denominators10 p q P
  have m' : aeval b P = 0 := (hDefectIdealComp b).le m
  have v : Q ∈ defectIdeal Qbar a := (y K a b fun l => ⟨n l, e l⟩).2.symm.trans (by rw [m', mul_zero])
  exact (mul_eq_zero.1 ((y L z w r2).2.trans (r1 v))).resolve_left (y L z w r2).1
theorem degreeGenerated_comp (hFiberBounds3 : fiberIdealAndSubspaceBounds) (hEquivExt3 : equivalenceExtension) (hundred_le_lam : boundedCommonFieldExtension) (right_base_of_compatible_forms : polynomialClosureProperties) (c : card σ + card κ ≤ g) (a : σ → K) (f : κ → σ) (h : degreeGenerated g (defectIdeal Qbar a)) :
    degreeGenerated (U 20 g) (defectIdeal Qbar (a ∘ f)) := by
  obtain ⟨L, _, _, cl, _, _, un, -⟩ := hundred_le_lam Qbar K
  obtain ⟨e, he⟩ := exists_linear_equations_for_vanishing (K := L) (T := {P ∈ defectIdeal Qbar a | P.totalDegree ≤ g}) fun _ u => u.2
  have h' : defectIdeal Qbar a = Ideal.span {P ∈ defectIdeal Qbar a | P.totalDegree ≤ g} := h
  rw [← h'] at he
  have cs : card σ ≤ g := le_self_add.trans c
  obtain ⟨N, n, b⟩ : ∃ N, card (σ → Fin (g + 1)) ≤ N ∧ N * N + N + ((g + 1) * (g + 1) + (g + 1)) ≤ U 1 g := by
    have a0 : ∀ j, SupplementaryConsequences.Le j (SupplementaryConsequences.T 0 (U 0 g)) g := fun _ => SupplementaryConsequences.Le.pairSub ((le_U 0 g).trans (SupplementaryConsequences.self_le_T 0 _))
    have a1 : SupplementaryConsequences.Le 1 (SupplementaryConsequences.T 0 (U 0 g)) (g + 1) := (a0 0).add (SupplementaryConsequences.Le.of_nat2 (by omega))
    have a3 : SupplementaryConsequences.Le 3 (SupplementaryConsequences.T 0 (U 0 g)) ((g + 1) ^ g) := a1.pow (a0 1)
    exact ⟨(g + 1) ^ g, by rw [Fintype.card_fun, Fintype.card_fin]; exact Nat.pow_le_pow_right g.succ_pos cs,
      le_uniform_of_tower_le 0 6 (((a3.mul a3).add (a3.mono (by omega))).add (((a1.mul a1).add (a1.mono (by omega))).mono (by omega)))⟩
  have nn := Nat.mul_le_mul n n
  have sq : card σ * g + 1 ≤ (g + 1) * (g + 1) := by nlinarith [Nat.mul_le_mul_right g cs]
  have g2 : U 1 g ≤ U 2 g := uniform_mono (by omega) le_rfl
  have hUNineBound := le_U 9 (U 2 g)
  have cc : card (((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) + card (σ → Fin (g + 1)) + 2 ≤ U 1 g := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]; omega
  have sectionDefect_of_kernelConsequences := proj (K := L) (κ := (σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) (σ := σ) (g := U 2 g) hEquivExt3 (by rw [Fintype.card_sum] at cc; omega)
    (fun v z => (∀ i, ∑ m, v (.inl (i, m)) * ∏ s, z s ^ (m s : ℕ) = 0) ∧ ∀ l, v (.inr l) = z (f l)) fun v z v' z' s r => by
    refine ⟨fun i => ?_, fun l => (aeval_X_sub_X_eq_zero_iff (k := Qbar) (Sum.elim v' z') (.inl (.inr l)) (.inr (f l))).1 ((s _ ((eq_zero_of_zsmul_eq_zero right_base_of_compatible_forms (g := U 1 g) (by omega) (poly_bound_X (by omega) _)
      (productCoeff_monomial (by omega) (boundedNum_int (q := -1) (by omega)) (by rw [Finsupp.degree_single]; omega))).1.mono (uniform_comp_le (b := 1) le_rfl))).1
        ((aeval_X_sub_X_eq_zero_iff (k := Qbar) (Sum.elim v z) (.inl (.inr l)) (.inr (f l))).2 (r.2 l)))⟩
    have t : ∀ m : σ → Fin (g + 1), productCoeff (U 1 g) (X (.inl (.inl (i, m))) * ∏ s, X (.inr s) ^ (m s : ℕ) :
        MvPolynomial (((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) Qbar) := fun m => by
      obtain ⟨u, y, d⟩ := term (k := Qbar) (Sum.inl (Sum.inl (i, m)) : ((σ → Fin (g + 1)) × (σ → Fin (g + 1)) ⊕ κ) ⊕ σ) Sum.inr m
      rw [y]
      exact productCoeff_monomial (by omega) (boundedNum_one (by omega)) (by omega)
    have := s _ (((right_base_of_compatible_forms Qbar _ (σ → Fin (g + 1)) (U 1 g) (le_self_add.trans cc)).2.1 _ t).1.mono (uniform_comp_le (b := 1) le_rfl))
    simp only [map_sum, map_mul, map_prod, map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr] at this
    exact this.1 (r.1 i)
  have w := (((hFiberBounds3 L κ ((σ → Fin (g + 1)) × (σ → Fin (g + 1))) (U 9 (U 2 g)) (by rw [Fintype.card_prod]; omega) cl).1 _
    (fun im => algebraMap Qbar L (e im.1 im.2)) un sectionDefect_of_kernelConsequences).2 _ (Set.mem_insert _ _)).1
  have : (defectIdeal Qbar a).IsPrime := RingHom.ker_isPrime _
  obtain ⟨T, t1, t2⟩ := dropUnit (defectIdeal Qbar a) f (by exact fun x => exists_congr fun z => and_congr_left' (he z)) w fun _ u => u.2
  exact (degreeGenerated.of_dist_le2 ((Ideal.ext fun P => show aeval (a ∘ f) P = 0 ↔ aeval a (rename f P) = 0 by rw [aeval_rename]).trans t1) t2).mono
    (uniform_comp_le (b := 11) (uniform_comp_le (b := 2) le_rfl))
end KernelConditions
open KernelConditions
theorem tuple_and_ideal_closure_bounds2 (cmp : HolomorphicCoordinateHeightComparison) (hFiberBounds3 : fiberIdealAndSubspaceBounds) (hEquivExt3 : equivalenceExtension) (hundred_le_lam : boundedCommonFieldExtension) (right_base_of_compatible_forms : polynomialClosureProperties) : tupleAndIdealClosureBounds := fun K σ κ _ _ _ _ g c => by
  have cs : card σ ≤ g := le_self_add.trans c
  refine ⟨commutant_bound_of_pow_sub cmp hEquivExt3 hundred_le_lam right_base_of_compatible_forms c, fun I h p m => ?_, fun p hp => ⟨?_, ?_⟩, degreeGenerated_comp hFiberBounds3 hEquivExt3 hundred_le_lam right_base_of_compatible_forms c, fun a t h u =>
    ⟨by rw [Fintype.card_option]; omega, KernelConsequences.of_dist_le2 (s := rename some '' {P ∈ defectIdeal Qbar a | productCoeff g P})
      ((opt u).trans ((congrArg (Ideal.map (rename some)) h.2).trans (Ideal.map_span _ _)))
      (Set.forall_mem_image.2 fun P v => (v.2.mono g.le_succ).reindex2 g.succ_pos (Option.some_injective σ))⟩⟩
  · obtain ⟨L, _, _, _, _, _, -, hPrimeRealized⟩ := hundred_le_lam Qbar K
    obtain ⟨z, rfl⟩ := (hPrimeRealized σ).1 p m.1.1
    exact (kernel_consequences_of_maximal_defect cmp cs (hPrimeRealized σ).1 h.sectionDefect_of_kernelConsequences m.1.2 fun z' u l => m.2 ⟨RingHom.ker_isPrime _, u⟩ l).mono (uniform_mono (by omega) le_rfl)
  · obtain ⟨P, a, b, d⟩ := all right_base_of_compatible_forms cs p.primeCompl
    exact ⟨P, a, b, fun Q n => d Q n fun e => n (e ▸ p.zero_mem)⟩
  · obtain ⟨P, a, b, d⟩ := all right_base_of_compatible_forms cs
      { carrier := {P | P ∉ p ∧ ∃ e, P.IsHomogeneous e}
        mul_mem' := fun ⟨a, _, b⟩ ⟨c, _, d⟩ => ⟨hp.mul_notMem a c, _, b.mul d⟩
        one_mem' := ⟨(Ideal.ne_top_iff_one p).1 hp.ne_top, 0, isHomogeneous_one _ _⟩ }
    exact ⟨P, a.1, b, a.2, fun Q n u v => d Q ⟨n, v⟩ (fun e => n (e ▸ p.zero_mem)) u⟩
end ImportedFramework.K
