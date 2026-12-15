/- Reading edition
Proves that the generic locus of a presented prime variety is dense in its zero locus,
using minimal polynomials of linear forms, resultants, root bounds, and approximating
sequences.
-/

module

public import P.AbelianHeights.P.PresentationConnectivityStatements

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial Filter Topology

variable {ι : Type} {d : ℕ}

private lemma eval_aeval_coord (𝒢 : PrimitiveElementPresentation ι d) (x : ι → ℂ) (R : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.coordProjection2 x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp, PrimitiveElementPresentation.coordProjection2]

private lemma eval_eval2_coords (𝒢 : PrimitiveElementPresentation ι d) (x : ι → ℂ) (q : MvPolynomial ι ℂ)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (E.eval₂ (aeval 𝒢.coord).toRingHom q) = nestedEval E (𝒢.coordProjection2 x) (eval x q) := by
  rw [nestedEval, Polynomial.eval_map, Polynomial.hom_eval₂,
    show (eval x).comp (aeval 𝒢.coord).toRingHom = eval (𝒢.coordProjection2 x) from
      RingHom.ext fun R => eval_aeval_coord 𝒢 x R]

private lemma eval_eq_zero_of_mem_zeroLocus {P : Ideal (MvPolynomial ι ℂ)} {x : ι → ℂ}
    (hx : x ∈ zeroLocus ℂ P) {p : MvPolynomial ι ℂ} (hp : p ∈ P) : eval x p = 0 := by
  simpa [MvPolynomial.coe_aeval_eq_eval] using hx p hp

private lemma mem_of_vanishes_on_zeroLocus2 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)} (hP : P.IsPrime)
    (q : MvPolynomial ι ℂ) (hq : ∀ x ∈ zeroLocus ℂ P, eval x q = 0) : q ∈ P := by
  have : q ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    simpa [MvPolynomial.coe_aeval_eq_eval] using hq x hx
  rwa [vanishingIdeal_zeroLocus_eq_radical, hP.radical] at this

private lemma mem_prime_of_vanishes_on_generic [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)} (hP : P.IsPrime)
    (𝒢 : PrimitiveElementPresentation ι d) (hD : aeval 𝒢.coord 𝒢.additional_joint_input_proof ∉ P) (q : MvPolynomial ι ℂ)
    (hq : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 → eval x q = 0) : q ∈ P := by
  have h := mem_of_vanishes_on_zeroLocus2 hP (q * aeval 𝒢.coord 𝒢.additional_joint_input_proof) fun x hx => by
    by_cases h0 : eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof = 0
    · rw [map_mul, eval_aeval_coord, h0, mul_zero]
    · simp [hq x hx h0]
  exact (hP.mem_or_mem h).resolve_right hD

private lemma exists_minimal_relation_linear_form [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)} (hP : P.IsPrime)
    (𝒢 : PrimitiveElementPresentation ι d) (hind : ∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval 𝒢.coord R ∉ P)
    (c : ι → ℂ) (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      E.eval₂ (aeval 𝒢.coord).toRingHom (X i) ∈ P) :
    ∃ μ : Polynomial (MvPolynomial (Fin d) ℂ), μ.Monic ∧ 0 < μ.natDegree ∧
      μ.eval₂ (aeval 𝒢.coord).toRingHom (∑ i, C (c i) * X i) ∈ P ∧
      ∀ p : Polynomial (MvPolynomial (Fin d) ℂ),
        p.eval₂ (aeval 𝒢.coord).toRingHom (∑ i, C (c i) * X i) ∈ P → μ ∣ p := by
  have := hP
  set φ : MvPolynomial (Fin d) ℂ →+* MvPolynomial ι ℂ := (aeval 𝒢.coord).toRingHom
  let _ : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp φ).toAlgebra
  let _ : SMul (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := Algebra.toSMul
  let _ : Module (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := Algebra.toModule
  have hPolynomialEval : ∀ (p : Polynomial (MvPolynomial (Fin d) ℂ)) (q : MvPolynomial ι ℂ),
      Polynomial.aeval (Ideal.Quotient.mk P q) p = Ideal.Quotient.mk P (p.eval₂ φ q) := by
    intro p q
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
    rfl
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P)) := by
    rw [injective_iff_map_eq_zero]
    intro R hR
    by_contra h0
    exact hind R h0 (Ideal.Quotient.eq_zero_iff_mem.mp hR)
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have hX : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, hEBound20, hE⟩ := hint i
    refine ⟨E, hEBound20, ?_⟩
    rw [← Polynomial.aeval_def, hPolynomialEval]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hE
  have hL : IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P (∑ i, C (c i) * X i)) := by
    have : Ideal.Quotient.mk P (∑ i, C (c i) * X i) ∈
        integralClosure (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) := by
      rw [map_sum]
      refine Subalgebra.sum_mem _ fun i _ => ?_
      rw [map_mul]
      refine Subalgebra.mul_mem _ ?_ (hX i)
      have : Ideal.Quotient.mk P (C (c i)) =
          algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C (c i)) := by
        simp [RingHom.algebraMap_toAlgebra, φ]
      rw [this]
      exact Subalgebra.algebraMap_mem _ _
    exact this
  refine ⟨minpoly _ (Ideal.Quotient.mk P (∑ i, C (c i) * X i)), minpoly.monic hL,
    minpoly.natDegree_pos hL, ?_, fun p hp => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← hPolynomialEval]
    exact minpoly.aeval _ _
  · refine minpoly.isIntegrallyClosed_dvd hL ?_
    rw [hPolynomialEval]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp

private lemma resultant_eval_eq_root_product (F Λ : Polynomial (MvPolynomial (Fin d) ℂ))
    (D : MvPolynomial (Fin d) ℂ) (hF : F.Monic) (s : Fin d → ℂ) (y : ℂ) :
    nestedEval ((F.map Polynomial.C).resultant
        (Polynomial.C (Polynomial.C D * Polynomial.X) - Λ.map Polynomial.C)
        F.natDegree Λ.natDegree) s y =
      ((F.map (eval s)).roots.map fun α => eval s D * y - (Λ.map (eval s)).eval α).prod := by
  set φ : Polynomial (MvPolynomial (Fin d) ℂ) →+* ℂ :=
    (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (eval s))
  have hCompC : φ.comp Polynomial.C = eval s := RingHom.ext fun r => by simp [φ]
  have h1 : ∀ N, nestedEval N s y = φ N := fun N => rfl
  have hDegPos8 : (Polynomial.C (φ (Polynomial.C D * Polynomial.X)) -
      Λ.map (eval s)).natDegree ≤ Λ.natDegree :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (by rw [Polynomial.natDegree_C]; exact Nat.zero_le _)
      Polynomial.natDegree_map_le)
  rw [h1, ← Polynomial.resultant_map_map, Polynomial.map_map, hCompC, Polynomial.map_sub,
    Polynomial.map_C, Polynomial.map_map, hCompC, ← hF.natDegree_map (eval s),
    Polynomial.resultant_eq_prod_eval _ _ _ hDegPos8 (IsAlgClosed.splits _),
    (hF.map _).leadingCoeff, one_pow, one_mul]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  simp [φ]

private lemma exists_root_dist_pow_le_norm_eval (p : Polynomial ℂ) (hp : p.Monic) (hDegPos8 : 0 < p.natDegree)
    (y : ℂ) : ∃ r, p.IsRoot r ∧ ‖y - r‖ ^ p.natDegree ≤ ‖p.eval y‖ := by
  have hs := IsAlgClosed.splits p
  have hcard : Multiset.card p.roots = p.natDegree := hs.natDegree_eq_card_roots.symm
  have hNonzero : p.roots ≠ 0 := by
    intro h
    rw [h, Multiset.card_zero] at hcard
    omega
  obtain ⟨r, hr, hMin⟩ := Multiset.exists_min_image (fun z => ‖y - z‖₊) hNonzero
  refine ⟨r, (Polynomial.mem_roots hp.ne_zero).mp hr, ?_⟩
  have key : ‖y - r‖₊ ^ p.natDegree ≤ ‖p.eval y‖₊ := by
    rw [hs.eval_eq_prod_roots_of_monic hp, ← hcard]
    calc ‖y - r‖₊ ^ Multiset.card p.roots
        ≤ (p.roots.map fun z => ‖y - z‖₊).prod := by
          have := Multiset.pow_card_le_prod (s := p.roots.map fun z => ‖y - z‖₊)
            (a := ‖y - r‖₊) fun x hx => by
              obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
              exact hMin z hz
          simpa using this
      _ = ‖(p.roots.map (y - ·)).prod‖₊ := by
          rw [show ‖(p.roots.map (y - ·)).prod‖₊ =
              (nnnormHom.toMonoidHom : ℂ →* NNReal) (p.roots.map (y - ·)).prod from rfl,
            map_multiset_prod, Multiset.map_map]
          rfl
  exact_mod_cast key

private lemma root_norm_le_coeff_sum (E : Polynomial (MvPolynomial (Fin d) ℂ))
    (hE : E.Monic) (s : Fin d → ℂ) (y : ℂ) (hy : nestedEval E s y = 0) :
    ‖y‖ ≤ 1 + ∑ j ∈ Finset.range E.natDegree, ‖eval s (E.coeff j)‖ := by
  have hm := hE.map (eval s)
  have h := Polynomial.IsRoot.norm_lt_cauchyBound hm.ne_zero
    (show (E.map (eval s)).IsRoot y from hy)
  have hb : Polynomial.cauchyBound (E.map (eval s)) ≤
      1 + ∑ j ∈ Finset.range E.natDegree, ‖eval s (E.coeff j)‖₊ := by
    rw [Polynomial.cauchyBound, hm.leadingCoeff, hE.natDegree_map, nnnorm_one, div_one, add_comm]
    gcongr
    exact Finset.sup_le fun j hj => by
      rw [Polynomial.coeff_map]
      exact Finset.single_le_sum (f := fun j => ‖eval s (E.coeff j)‖₊)
        (fun _ _ => bot_le) hj
  have h2 : (‖y‖₊ : ℝ) ≤
      ((1 + ∑ j ∈ Finset.range E.natDegree, ‖eval s (E.coeff j)‖₊ : NNReal) : ℝ) := by
    exact_mod_cast (h.trans_le hb).le
  simpa using h2

private lemma continuous_chart_pair_eval_left (E : Polynomial (MvPolynomial (Fin d) ℂ)) (y : ℂ) :
    Continuous fun s => nestedEval E s y := by
  have : (fun s => nestedEval E s y) =
      fun s => ∑ j ∈ Finset.range (E.natDegree + 1), eval s (E.coeff j) * y ^ j := by
    funext s
    rw [nestedEval, Polynomial.eval_eq_sum_range' (n := E.natDegree + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    simp [Polynomial.coeff_map]
  rw [this]
  exact continuous_finsetSum _ fun j _ => (MvPolynomial.continuous_eval _).mul continuous_const

private lemma eval_aeval_eq_eval_comp10 (g : Fin d → Polynomial ℂ) (z : ℂ) (R : MvPolynomial (Fin d) ℂ) :
    (aeval g R).eval z = eval (fun j => (g j).eval z) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

private lemma exists_seq_tendsto_nonvanishing {D : MvPolynomial (Fin d) ℂ} (hD : D ≠ 0) (s₀ : Fin d → ℂ) :
    ∃ sq : ℕ → Fin d → ℂ, Tendsto sq atTop (𝓝 s₀) ∧ ∀ᶠ k in atTop, eval (sq k) D ≠ 0 := by
  obtain ⟨w, hw⟩ : ∃ w, eval w D ≠ 0 := by
    by_contra! h
    exact hD (MvPolynomial.funext fun x => by simp [h x])
  set q : Polynomial ℂ :=
    aeval (fun j => Polynomial.C (s₀ j) + Polynomial.C (w j - s₀ j) * Polynomial.X) D
  have hq : ∀ z, q.eval z = eval (fun j => s₀ j + (w j - s₀ j) * z) D := by
    intro z
    rw [eval_aeval_eq_eval_comp10]
    simp
  have hqNeZero : q ≠ 0 := fun h => hw (by
    have := hq 1
    rw [h] at this
    simpa using this.symm)
  set z : ℕ → ℂ := Complex.ofReal ∘ fun k : ℕ => 1 / ((k : ℝ) + 1)
  have hz : Tendsto z atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [Complex.ofReal_zero] at h
  have hzInj : Function.Injective z := by
    intro a b h
    simpa [z] using h
  refine ⟨fun k j => s₀ j + (w j - s₀ j) * z k, ?_, ?_⟩
  · rw [tendsto_pi_nhds]
    intro j
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hz)
  · have hfin := (Polynomial.finite_setOfPred_isRoot hqNeZero).preimage hzInj.injOn
    have := hfin.eventually_cofinite_notMem
    rw [Nat.cofinite_eq_atTop] at this
    filter_upwards [this] with k hk
    rw [← hq]
    exact hk

private lemma exists_linear_form_injOn_finite [Fintype ι] (T : Set (ι → ℂ)) (hT : T.Finite) :
    ∃ c : ι → ℂ, Set.InjOn (fun x => ∑ i, c i * x i) T := by
  classical
  set Q : MvPolynomial ι ℂ := ∏ p ∈ hT.toFinset.offDiag, ∑ i, C (p.1 i - p.2 i) * X i
  have hQ : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp h0
    obtain ⟨-, -, hNonzero⟩ := Finset.mem_offDiag.mp hp
    apply hNonzero
    funext i
    have := congrArg (eval (Pi.single i 1)) h0
    simp [Pi.single_apply] at this
    exact sub_eq_zero.mp this
  obtain ⟨c, hc⟩ : ∃ c, eval c Q ≠ 0 := by
    by_contra! h
    exact hQ (MvPolynomial.funext fun x => by simp [h x])
  refine ⟨c, fun x hx y hy hxy => ?_⟩
  by_contra hNonzero
  apply hc
  simp only [Q, map_prod]
  refine Finset.prod_eq_zero (i := (x, y))
    (Finset.mem_offDiag.mpr ⟨hT.mem_toFinset.mpr hx, hT.mem_toFinset.mpr hy, hNonzero⟩) ?_
  simp only [map_sum, map_mul, eval_C, eval_X, sub_mul, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  simpa only [mul_comm] using hxy

public theorem generic_locus_dense : DiscriminantNonvanishingDense := by
  intro ι _ P _h d 𝒢 hP hG x₀ hx₀
  obtain ⟨gen, -, hD, hind, hint, hsep, hnum, hlift, -⟩ := hG
  set s₀ := 𝒢.coordProjection2 x₀ with hs₀
  choose E hEBound20 hE using hint
  have hfin : {x | x ∈ zeroLocus ℂ P ∧ 𝒢.coordProjection2 x = s₀}.Finite := by
    refine (Set.Finite.pi (t := fun i => {y | nestedEval (E i) s₀ y = 0}) fun i =>
      Polynomial.finite_setOfPred_isRoot ((hEBound20 i).map (eval s₀)).ne_zero).subset ?_
    rintro x ⟨hx, hxs⟩
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_ofPred_eq, true_implies]
    intro i
    rw [← hxs]
    exact hE i x hx
  obtain ⟨c, hc⟩ := exists_linear_form_injOn_finite _ hfin
  set L : MvPolynomial ι ℂ := ∑ i, C (c i) * X i
  have hEvalL : ∀ x, eval x L = ∑ i, c i * x i := fun x => by simp [L]
  have hEvalMem : ∀ i, (E i).eval₂ (aeval 𝒢.coord).toRingHom (X i) ∈ P := fun i =>
    mem_of_vanishes_on_zeroLocus2 hP _ fun x hx => by
      rw [eval_eval2_coords, eval_X]
      exact hE i x hx
  obtain ⟨μ, hμm, hMuEval, hMuRoot, hMuSpec9⟩ :=
    exists_minimal_relation_linear_form hP 𝒢 hind c fun i => ⟨E i, hEBound20 i, hEvalMem i⟩
  set Λ : Polynomial (MvPolynomial (Fin d) ℂ) := ∑ i, Polynomial.C (C (c i)) * 𝒢.polys i
  have hΛ : ∀ s α, (Λ.map (eval s)).eval α = ∑ i, c i * nestedEval (𝒢.polys i) s α := by
    intro s α
    simp [Λ, nestedEval, Polynomial.map_sum, Polynomial.eval_finsetSum]
  have hDL : ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0 →
      eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof * eval x L =
        (Λ.map (eval (𝒢.coordProjection2 x))).eval (eval x 𝒢.sep) := by
    intro x hx hx0
    rw [hΛ, hEvalL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← (hnum x hx hx0).2 i]
    ring
  have hEvalNotMem2 : aeval 𝒢.coord 𝒢.additional_joint_input_proof ∉ P := hind _ hD
  have hRootLift : ∀ s y, eval s 𝒢.additional_joint_input_proof ≠ 0 → nestedEval μ s y = 0 →
      ∃ x ∈ zeroLocus ℂ P, 𝒢.coordProjection2 x = s ∧ eval x L = y := by
    intro s y hs hy
    set N := (𝒢.eqn.map Polynomial.C).resultant
      (Polynomial.C (Polynomial.C 𝒢.additional_joint_input_proof * Polynomial.X) - Λ.map Polynomial.C)
      𝒢.eqn.natDegree Λ.natDegree with hN
    have hNEvalMem : N.eval₂ (aeval 𝒢.coord).toRingHom L ∈ P := by
      refine mem_prime_of_vanishes_on_generic hP 𝒢 hEvalNotMem2 _ fun x hx hx0 => ?_
      rw [eval_eval2_coords, hN, resultant_eval_eq_root_product _ _ _ gen]
      refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨eval x 𝒢.sep, ?_, ?_⟩)
      · exact (Polynomial.mem_roots (gen.map _).ne_zero).mpr (hsep x hx)
      · rw [hDL x hx hx0, sub_self]
    obtain ⟨r, hr⟩ := hMuSpec9 N hNEvalMem
    have hNRoot : nestedEval N s y = 0 := by
      rw [hr]
      simp only [nestedEval, Polynomial.map_mul, Polynomial.eval_mul] at hy ⊢
      rw [hy, zero_mul]
    rw [hN, resultant_eval_eq_root_product _ _ _ gen] at hNRoot
    obtain ⟨α, hα, hα0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hNRoot)
    obtain ⟨x, hx, hxs, hxEval⟩ :=
      hlift s α hs ((Polynomial.mem_roots (gen.map _).ne_zero).mp hα)
    refine ⟨x, hx, hxs, ?_⟩
    have h1 := hDL x hx (hxs ▸ hs)
    rw [hxs, hxEval] at h1
    apply mul_left_cancel₀ hs
    rw [h1]
    exact (sub_eq_zero.mp hα0).symm
  set Y₀ := eval x₀ L with hWAuxiliary
  have hμ0 : nestedEval μ s₀ Y₀ = 0 := by
    rw [hs₀, hWAuxiliary, ← eval_eval2_coords]
    exact eval_eq_zero_of_mem_zeroLocus hx₀ hMuRoot
  obtain ⟨sq, hsq, hSeqSpec⟩ := exists_seq_tendsto_nonvanishing hD s₀
  have hLiftSeq : ∀ k, eval (sq k) 𝒢.additional_joint_input_proof ≠ 0 → ∃ x ∈ zeroLocus ℂ P, 𝒢.coordProjection2 x = sq k ∧
      ‖Y₀ - eval x L‖ ^ μ.natDegree ≤ ‖nestedEval μ (sq k) Y₀‖ := by
    intro k hk
    obtain ⟨r, hr, hrn⟩ := exists_root_dist_pow_le_norm_eval _ (hμm.map (eval (sq k)))
      (by rwa [hμm.natDegree_map]) Y₀
    rw [hμm.natDegree_map] at hrn
    obtain ⟨x, hx, hxs, hxr⟩ := hRootLift (sq k) r hk hr
    exact ⟨x, hx, hxs, by rw [hxr]; exact hrn⟩
  choose! xs hZeroLocusMem hRestrictEq6 hPowLe20 using hLiftSeq
  have hTendsto : Tendsto (fun k => eval (xs k) L) atTop (𝓝 Y₀) := by
    have hμt : Tendsto (fun k => nestedEval μ (sq k) Y₀) atTop (𝓝 0) := by
      rw [← hμ0]
      exact ((continuous_chart_pair_eval_left μ Y₀).tendsto s₀).comp hsq
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := (tendsto_norm_zero.comp hμt).eventually (gt_mem_nhds (pow_pos hε μ.natDegree))
    filter_upwards [h1, hSeqSpec] with k hk hFactorD
    rw [dist_comm, dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ μ.natDegree hε.le ((hPowLe20 k hFactorD).trans_lt hk)
  set b : ι → (Fin d → ℂ) → ℝ :=
    fun i s => 1 + ∑ j ∈ Finset.range (E i).natDegree, ‖eval s ((E i).coeff j)‖
  have hbc : ∀ i, Continuous (b i) := fun i =>
    continuous_const.add (continuous_finsetSum _ fun j _ => (MvPolynomial.continuous_eval _).norm)
  have hnn : ∀ i, 0 ≤ b i s₀ + 1 := fun i => by
    simp only [b]
    positivity
  have hBounded : ∀ᶠ k in atTop, ‖xs k‖ ≤ ∑ i, (b i s₀ + 1) := by
    have h1 : ∀ᶠ k in atTop, ∀ i, b i (sq k) < b i s₀ + 1 := Filter.eventually_all.2 fun i =>
      (((hbc i).tendsto s₀).comp hsq).eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [h1, hSeqSpec] with k hk hFactorD
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _ => hnn i)).2 fun i => ?_
    have hr := root_norm_le_coeff_sum (E i) (hEBound20 i) (sq k) (xs k i)
      (by rw [← hRestrictEq6 k hFactorD]; exact hE i _ (hZeroLocusMem k hFactorD))
    exact hr.trans ((hk i).le.trans (Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)))
  obtain ⟨a, -, φ, hφ, ha⟩ := tendsto_subseq_of_frequently_bounded
    (Metric.isBounded_closedBall (x := (0 : ι → ℂ)) (r := ∑ i, (b i s₀ + 1)))
    (hBounded.mono fun k hk => mem_closedBall_zero_iff.mpr hk).frequently
  have hφt := hφ.tendsto_atTop
  have hEventually := hφt.eventually hSeqSpec
  have haMem : a ∈ zeroLocus ℂ P := by
    intro p hp
    suffices eval a p = 0 by simpa [MvPolynomial.coe_aeval_eq_eval] using this
    exact (isClosed_eq (MvPolynomial.continuous_eval p) continuous_const).mem_of_tendsto ha
      (hEventually.mono fun k hk => eval_eq_zero_of_mem_zeroLocus (hZeroLocusMem _ hk) hp)
  have hRestrict : 𝒢.coordProjection2 a = s₀ := by
    have hcc : Continuous 𝒢.coordProjection2 := continuous_pi fun j => MvPolynomial.continuous_eval _
    refine tendsto_nhds_unique ((hcc.tendsto a).comp ha) ?_
    exact (hsq.comp hφt).congr' (hEventually.mono fun k hk => (hRestrictEq6 _ hk).symm)
  have hEvalA : eval a L = Y₀ :=
    tendsto_nhds_unique (((MvPolynomial.continuous_eval L).tendsto a).comp ha) (hTendsto.comp hφt)
  have hax : a = x₀ := hc ⟨haMem, hRestrict⟩ ⟨hx₀, rfl⟩ (by
    show ∑ i, c i * a i = ∑ i, c i * x₀ i
    rw [← hEvalL, ← hEvalL]
    exact hEvalA)
  rw [hax] at ha
  exact mem_closure_of_tendsto ha
    (hEventually.mono fun k hk => ⟨hZeroLocusMem _ hk, by
      show eval (𝒢.coordProjection2 (xs (φ k))) 𝒢.additional_joint_input_proof ≠ 0
      rw [hRestrictEq6 _ hk]
      exact hk⟩)

end ArithmeticCore.AbelianHeights2
