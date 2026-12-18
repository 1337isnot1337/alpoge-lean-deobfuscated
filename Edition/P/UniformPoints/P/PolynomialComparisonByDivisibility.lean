/- Reading edition
Proves transitivity of polynomial comparison with additive costs and derives comparison
from divisibility by a factor of a nonzero polynomial.
-/

import P.UniformPoints.G.GaussValuationsAndChartPlaces
import P.UniformPoints.P.PlacesResiduesAndInterpolation

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.FunctionFieldPlaces
open MvPolynomial ArithmeticBackground
open Filter hiding map
section
variable {k K ι τ τ' τ'' : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] {y : ι → K}
theorem comparison_trans_add {g g' : ℕ} {F : MvPolynomial τ K} {G : MvPolynomial τ' K} {H : MvPolynomial τ'' K} (h : UniformPoints2.Le k y g F G) (h' : UniformPoints2.Le k y g' G H) : UniformPoints2.Le k y (g + g') F H := by
  obtain ⟨φ, hPhiNe, h⟩ := h
  obtain ⟨ψ, hPsiNe, h'⟩ := h'
  refine ⟨ψ * φ, mul_ne_zero hPsiNe hPhiNe, fun O o => ?_⟩
  rw [map_mul, mul_assoc, add_comm g, pow_add, ← mul_assoc (hNormSmul O H)]
  exact (mul_le_mul_right (h O o) _).trans ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_left (h' O o) _))
theorem comparison_of_dvd (gauss_norm_mul : UniformPoints2.gaussLemmaStatement) {F G : MvPolynomial τ K} (h : F ∣ G) (hGNe11 : G ≠ 0) (g : ℕ) : UniformPoints2.Le k y g F G := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨a, ha⟩ := support_nonempty.2 (right_ne_zero_of_mul hGNe11)
  refine ⟨R.coeff a, mem_support_iff.1 ha, fun O _ => ?_⟩
  rw [gauss_norm_mul, mul_comm]
  exact (mul_le_mul_right (Finset.le_sup (f := fun α => O.valuation (R.coeff α)) ha) _).trans (le_mul_of_one_le_right' (one_le_pow_of_one_le' (le_max_left _ _) g))
end

theorem assemble_polynomial_comparison (genus_estimates_of_divisor_lower_bound : PartialHomomorphisms.GenusDivisorEstimates2) (sym : UniformPoints2.fiberFactorization) (mul_prod_mem_pow : UniformPoints2.CofiniteScaledPrimitiveBound) (norm_descent_input : UniformPoints2.normCoeffsAndDegree) (height_consequence_of_gauss_norm : UniformPoints2.extendedDegreeCalculus) (gauss_norm_mul : UniformPoints2.gaussLemmaStatement) : UniformPoints2.sharedChannelComparison := by
  classical
  rintro k K _ _ _ _ fg ι _ _ ac ne τ y hy ν _ μ W δ x x' hX ⟨E, _, _, _, α, v, v', hVSpec, hv', hw⟩
  have mul_prod_mem_pow := mul_prod_mem_pow k K fg ι ac ne τ y hy
  have d0 (F : MvPolynomial τ K) (n : ℕ) (h : ScaledPrimitiveForm k y n F) : F ≠ 0 := (norm_descent_input k K fg ι ac ne τ y hy F).2.2 ⟨n, h⟩
  obtain ⟨d1, d2⟩ := height_consequence_of_gauss_norm k K fg ι ac ne τ y hy
  obtain ⟨r1, r2, -⟩ := genus_estimates_of_divisor_lower_bound k E
  obtain ⟨κ, a, inj, sp, li⟩ := exists_linearIndependent' k μ
  have : Finite κ := .of_injective a inj
  have := Fintype.ofFinite κ
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun k).1 (sp.ge (Submodule.subset_span ⟨j, rfl⟩))
  clear sp
  generalize μ ∘ a = β at li hc
  let F : (κ → k) → MvPolynomial τ K := fun t => ∑ l, t l • β l
  let p : (ν → k) → κ → k := fun t l => ∑ j, c j l * t j
  let α' : κ → E := fun l => ∑ j, c j l • α j
  have hFEval (t) : F (p t) = ∑ j, t j • μ j := by
    simp only [F, p, ← hc, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  let goodPlace (w : IndexSet k E) (T : κ → k) : Prop := hCompatLeft w α' T ∧ ScaledPrimitiveForm k y δ (F T)
  have hTagged (w) (t) (h : hCompatLeft w α t) : goodPlace w (p t) := ⟨fun l => by
    convert IndexSet.OrderGE.sum2 (s := Finset.univ) fun j _ => (h j).smul (c j l) using 1
    simp only [α', p, mul_sub, Finset.sum_sub_distrib, Algebra.smul_def, map_sum, map_mul], hFEval t ▸ hX t (hw w t h)⟩
  have hFiniteBad : {w | ¬ ∃ T, goodPlace w T}.Finite := (finite_places_without_tuple_residue α).subset fun w h ⟨t, ht⟩ => h ⟨_, hTagged w t ht⟩
  have hFNe (t) (h : t ≠ 0) : F t ≠ 0 := fun e => h (funext (Fintype.linearIndependent_iff.1 li t e))
  have hTNe {w T} (h : goodPlace w T) : T ≠ 0 := fun e => d0 _ _ h.2 (by simp [F, e])
  have Fs (c : k) (t) : F (c • t) = C (algebraMap k K c) * F t := by
    refine Eq.trans ?_ (Algebra.smul_def c (F t))
    simp only [F, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]
  have key {w T t} (h : goodPlace w T) (h' : t ≠ 0 ∧ ∃ e : E, hCompatLeft w (e • α') t) : ScaledPrimitiveForm k y δ (F t) ∧ F T ∣ F t ∧ F t ∣ F T := by
    obtain ⟨t0, e, he⟩ := h'
    obtain ⟨c, c0, rfl⟩ := residue_smul_proportional h.1 he (hTNe h) t0
    refine ⟨?_, Fs c T ▸ dvd_mul_left _ _, Dvd.intro_left _ ((Fs c⁻¹ _).symm.trans (by rw [inv_smul_smul₀ c0]))⟩
    have := (d2 _ _ δ (d1 _ ((map_ne_zero (algebraMap k K)).2 c0))).1 _ h.2
    rwa [zero_add, ← Fs] at this
  have dp {I : Type} (s : Finset I) (G : I → MvPolynomial τ K) (h : ∀ i ∈ s, ScaledPrimitiveForm k y δ (G i)) : ScaledPrimitiveForm k y (s.card * δ) (∏ i ∈ s, G i) := by
    induction s using Finset.cons_induction with
    | empty => simpa using d1 1 one_ne_zero
    | cons i s n ih =>
      rw [Finset.prod_cons, Finset.card_cons, add_mul, one_mul, add_comm]
      exact (d2 _ _ _ (h i (Finset.mem_cons_self _ _))).1 _ (ih fun j m => h j (Finset.mem_cons_of_mem m))
  have hPowDegree {G : MvPolynomial τ K} (h : ScaledPrimitiveForm k y δ G) (n : ℕ) : ScaledPrimitiveForm k y (n * δ) (G ^ n) := by simpa using dp (Finset.range n) (fun _ => G) fun _ _ => h
  have α0 : α' ≠ 0 := fun e => hTNe (hTagged v x hVSpec) (funext fun l => residue_unique ((hTagged v x hVSpec).1 l) (by simp [e]))
  generalize PartialHomomorphisms.genus2 k E = g at r1 r2
  have hExtend {P S} (hP : goodPlace P S) {Z : Finset (IndexSet k E)} (ne : Z.Nonempty) (n : P ∉ Z) {T : IndexSet k E → κ → k} (hT : ∀ w ∈ Z, goodPlace w (T w)) :
      UniformPoints2.Le k y 0 (∏ w ∈ Z, F (T w)) (F S ^ (g + Z.card)) := by
    obtain ⟨χ, c1, c2, hChiSpec, hChiBound⟩ := ratIndicator (fun D D' => (r1 D).2.2 D') P Z ne n
    obtain ⟨R, hR⟩ := sym k E χ c1 κ α' α0
    choose u t e1 e2 hTSpec18 using hR
    have hNormEq (c : k) : scalar_substitution (algebraMap k K c) (aeval (fun o : Option κ => o.elim (X none) fun l => rename some (β l)) R) = ∏ i, F (t c i) := by
      refine (aeval_substitution_commutes β c R).trans ((congrArg (aeval β) (e1 c)).trans ?_)
      simp only [F, map_prod, map_sum, map_mul, aeval_C, aeval_X, Algebra.smul_def]
    have hProdNe (c) : ∏ i, F (t c i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hFNe _ (hTSpec18 c i).1
    obtain ⟨m, B, hScaledLe, hTagCapacity, hCardLe⟩ := mul_prod_mem_pow _ fun c => hNormEq c ▸ hProdNe c
    simp only [hNormEq] at hTagCapacity hCardLe
    have fb (c) (i) : (u c i).OrderGE (χ - algebraMap k E c) 1 := (e2 c).le ⟨i, rfl⟩
    have hEventuallyTag : ∀ᶠ c in cofinite, ∀ i, ∃ T, goodPlace (u c i) T := by
      refine (hFiniteBad.biUnion (t := fun w => {c | w.OrderGE (χ - algebraMap k E c) 1}) fun w _ => Set.Subsingleton.finite fun c h c' h' => residue_unique h h').subset fun c h => ?_
      obtain ⟨i, hi⟩ := not_forall.1 h
      exact Set.mem_biUnion hi (fb c i)
    obtain ⟨c, hTagged2, hCond⟩ := (hCardLe.and hEventuallyTag).exists
    have hFirst := ((d2 _ _ _ hTagged2).2 _ _ (dp Finset.univ _ fun i _ => (hCond i).elim fun _ h => (key h (hTSpec18 c i)).1) (comparison_of_dvd gauss_norm_mul dvd_rfl (hProdNe c) 0)).1
    have hTaggedZero (i) := key (hChiSpec _ (fb 0 i) ▸ hP : goodPlace (u 0 i) S) (hTSpec18 0 i)
    have hFinal := ((d2 _ _ _ (dp Finset.univ _ fun i _ => (hTaggedZero i).1)).2 _ _ hScaledLe (hTagCapacity 0)).2
    rw [Nat.sub_eq_zero_of_le hFirst] at hFinal
    choose j hj using fun w : Z => (e2 1).ge (hChiBound w w.2)
    have hJInjective : Function.Injective j := fun w w' e => Subtype.ext ((hj w).symm.trans ((congrArg _ e).trans (hj w')))
    have v1 : ∏ w ∈ Z, F (T w) ∣ ∏ i, F (t 1 i) := by
      rw [← Finset.prod_coe_sort]
      refine (Finset.prod_dvd_prod_of_dvd _ (fun w => F (t 1 (j w))) fun w _ => (key ((hj w).symm ▸ hT w w.2 : goodPlace (u 1 (j w)) (T w)) (hTSpec18 1 _)).2.1).trans ?_
      rw [← Finset.prod_image (f := fun i => F (t 1 i)) hJInjective.injOn]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    have v0 : ∏ i, F (t 0 i) ∣ F S ^ (g + Z.card) := (Finset.prod_dvd_prod_of_dvd _ (fun _ => F S) fun i _ => (hTaggedZero i).2.2).trans (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact pow_dvd_pow _ c2)
    exact comparison_trans_add (g := 0) (g' := 0) (comparison_trans_add (g := 0) (g' := 0) (comparison_trans_add (g := 0) (g' := 0) (comparison_of_dvd gauss_norm_mul v1 (hProdNe 1) 0) (hTagCapacity 1)) hFinal) (comparison_of_dvd gauss_norm_mul v0 (pow_ne_zero _ (d0 _ _ hP.2)) 0)
  refine ⟨0 + g * δ + (0 + g * δ), fun J => ?_⟩
  rcases J.eq_zero_or_pos with rfl | hJ8
  · exact comparison_of_dvd gauss_norm_mul (by simp) (by simp) _
  have := (r2 v).elim fun ζ h => infinite_places_of_pole h.1.1
  obtain ⟨Z, hZSubset, rfl⟩ := ((hFiniteBad.insert v).insert v').infinite_compl.exists_subset_card_eq J
  have hZSpec (w) (h : w ∈ Z) : w ≠ v' ∧ w ≠ v ∧ ∃ T, goodPlace w T := by simpa only [Set.mem_compl_iff, Set.mem_insert_iff, not_or, Set.mem_setOf_eq, not_not] using hZSubset h
  choose! T hT using fun w h => (hZSpec w h).2.2
  have ne := Finset.card_pos.1 hJ8
  have s : (g + Z.card) * δ - Z.card * δ = g * δ := by rw [add_mul, Nat.add_sub_cancel]
  have g1 := hTagged v x hVSpec
  have g2 := hTagged v' x' hv'
  have l {P S} (h : goodPlace P S) : UniformPoints2.Le k y 0 (F S ^ Z.card) (F S ^ (g + Z.card)) := comparison_of_dvd gauss_norm_mul (pow_dvd_pow _ (Nat.le_add_left _ _)) (pow_ne_zero _ (d0 _ _ h.2)) 0
  rw [← hFEval, ← hFEval]
  exact comparison_trans_add (comparison_trans_add (l g2) (s ▸ ((d2 _ _ _ (dp Z _ fun w h => (hT w h).2)).2 _ _ (hPowDegree g2.2 _) (hExtend g2 ne (fun h => (hZSpec _ h).1 rfl) hT)).2))
    (comparison_trans_add (hExtend g1 ne (fun h => (hZSpec _ h).2.1 rfl) hT) (s ▸ ((d2 _ _ _ (hPowDegree g1.2 _)).2 _ _ (hPowDegree g1.2 _) (l g1)).2))

end UniformPoints2.FunctionFieldPlaces
