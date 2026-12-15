/- Reading edition
Selects an algebraically independent subfamily and an additional algebraic element to
derive a bounded polynomial relation for a dependent family.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial

private theorem bounded_mono85 {σ : Type} {e e' : ℕ} (hee : e ≤ e') {P : MvPolynomial σ ℤ} (hP : Bounded2 e P) :
    Bounded2 e' P :=
  ⟨hP.1.trans hee, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hee)⟩

private theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (hee : e ≤ e')
    (hx : AlgOfSize2 e y x) : AlgOfSize2 e' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono85 hee hb, hz⟩

private theorem self_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b := by
  have hPowBound8 : b + 2 < (b + 2) ^ (b + 2) := Nat.lt_pow_self (by omega)
  have hGood := hG.2 b
  omega

private theorem twice_add_one_le_growth2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  have hsq : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hGood := hG.2 b
  nlinarith

private theorem growth_twice_le_lift {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G (G b) ≤ G' b := by
  have hn : ∀ n, G^[2] b ≤ G^[n + 2] b := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Function.iterate_succ_apply' G (n + 2)]
      exact ih.trans (self_le_growth h.1 _)
  exact (hn 97).trans (h.2 b)

private theorem coeff_coeff_sum_alg_equiv5 {α β : Type} (R : MvPolynomial (α ⊕ β) ℤ) (a : α →₀ ℕ) (b : β →₀ ℕ) :
    ((sumAlgEquiv ℤ α β R).coeff a).coeff b = R.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) := by
  simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
    AddMonoidAlgebra.curryAddEquiv]

private theorem sum_combined_exponents {α β : Type} (a : α →₀ ℕ) (b : β →₀ ℕ) :
    ((Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)).sum fun _ e => e) =
      (a.sum fun _ e => e) + (b.sum fun _ e => e) := by
  simp [Finsupp.sumFinsuppAddEquivProdFinsupp, Finsupp.sum_sumElim]
  rfl

private theorem bounded_coeff_sum_alg_equiv5 {α β : Type} {e : ℕ} {R : MvPolynomial (α ⊕ β) ℤ} (hR : Bounded2 e R)
    (a : α →₀ ℕ) : Bounded2 e ((sumAlgEquiv ℤ α β R).coeff a) := by
  classical
  have hj : Function.Injective fun b : β →₀ ℕ => Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) := by
    intro b b' h
    have := congrArg (fun m => (Finsupp.sumFinsuppAddEquivProdFinsupp m).2) h
    simpa using this
  have hsupp : ∀ b ∈ ((sumAlgEquiv ℤ α β R).coeff a).support,
      Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b) ∈ R.support := by
    intro b hb
    rw [mem_support_iff] at hb ⊢
    rwa [← coeff_coeff_sum_alg_equiv5]
  refine ⟨Finset.sup_le fun b hb => ?_, ?_⟩
  · have h1 := (le_totalDegree (hsupp b hb)).trans hR.1
    rw [sum_combined_exponents] at h1
    omega
  · calc ∑ b ∈ ((sumAlgEquiv ℤ α β R).coeff a).support, (((sumAlgEquiv ℤ α β R).coeff a).coeff b).natAbs
          = ∑ m ∈ ((sumAlgEquiv ℤ α β R).coeff a).support.image
              (fun b => Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)), (R.coeff m).natAbs := by
          rw [Finset.sum_image hj.injOn]
          simp only [coeff_coeff_sum_alg_equiv5]
      _ ≤ ∑ m ∈ R.support, (R.coeff m).natAbs := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
          intro m hm
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hm
          exact hsupp b hb
      _ ≤ 2 ^ e := hR.2

private theorem bounded_rename_of_injective15 {σ τ : Type} {e : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 e P) {f : σ → τ}
    (hf : Function.Injective f) : Bounded2 e (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  simpa [coeff_rename_mapDomain f hf] using hP.2

private theorem exists_independent_subset_and_algebraic {ι K : Type} [Fintype ι] [Field K] [CharZero K] (z : ι → K)
    (hz : ¬ AlgebraicIndependent ℚ z) : ∃ (S : Finset ι) (i₀ : ι), i₀ ∉ S ∧ AlgebraicIndepOn ℚ z S ∧
      IsAlgebraic (Algebra.adjoin ℚ (z '' S)) (z i₀) := by
  classical
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun S : Finset ι => AlgebraicIndepOn ℚ z S) Finset.card
    ⟨∅, by simpa [AlgebraicIndepOn] using (algebraMap ℚ K).injective⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ ∉ S := by
    by_contra h
    push Not at h
    exact hz (hS.comp (fun i => ⟨i, h i⟩) fun i j hij => congrArg Subtype.val hij)
  refine ⟨S, i₀, hi₀, hS, ?_⟩
  by_contra hStepError
  have hInsert : AlgebraicIndepOn ℚ z (insert i₀ S : Finset ι) := by
    rw [Finset.coe_insert, AlgebraicIndepOn.insert_iff (by simpa using hi₀)]
    exact ⟨hS, hStepError⟩
  have := hmax _ hInsert
  rw [Finset.card_insert_of_notMem hi₀] at this
  omega

theorem transcendence_bound_reduction : TranscendenceBoundOfLift := by
  intro G G' hL hMAux8 hC E g ι _ z hz hOneLe
  classical
  obtain ⟨S, i₀, hi₀, hS, halg⟩ := exists_independent_subset_and_algebraic z hOneLe
  set M := AlgebraicIndependent.matroid ℚ E.K
  set I : Set E.K := z '' S
  have hIProperty : M.Indep I := AlgebraicIndependent.matroid_indep_iff.2 hS.image
  obtain ⟨J, hIndexJ, hIJ⟩ := hIProperty.subset_isBasis_of_subset (Set.subset_union_left (t := Set.range E.y))
  set Q : Set E.K := J \ I
  have hQLe8 : ∀ q ∈ Q, q ∈ Set.range E.y := fun q hq =>
    (hIndexJ.subset hq.1).resolve_left hq.2
  have : Fintype Q := ((Set.finite_range E.y).subset hQLe8).fintype
  have hYIndep3 : M.Indep (Set.range E.y) :=
    AlgebraicIndependent.matroid_indep_iff.2 E.indep.to_subtype_range
  have hJComparison : (Set.range E.y).encard ≤ J.encard :=
    (hYIndep3.encard_le_eRk_of_subset (Set.subset_union_right.trans hIndexJ.subset_closure)).trans
      ((M.eRk_closure_eq J).le.trans (M.eRk_le_encard J))
  have hRangeCard2 : (Set.range E.y).encard = Fintype.card E.τ := by
    rw [← Set.image_univ, E.indep.injective.injOn.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
  have hICardLe : I.encard ≤ S.card := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    exact Set.encard_image_le _ _
  have hQEncard : Q.encard = Fintype.card Q := by
    rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  have hJEncardLe : J.encard ≤ I.encard + Q.encard := by
    calc J.encard ≤ (I ∪ Q).encard := Set.encard_le_encard fun x hx => by
          by_cases h : x ∈ I
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
      _ ≤ I.encard + Q.encard := Set.encard_union_le _ _
  have hcard : Fintype.card E.τ ≤ S.card + Fintype.card Q := by
    have h : (Fintype.card E.τ : ℕ∞) ≤ S.card + Fintype.card Q := by
      calc (Fintype.card E.τ : ℕ∞) = (Set.range E.y).encard := hRangeCard2.symm
        _ ≤ J.encard := hJComparison
        _ ≤ I.encard + Q.encard := hJEncardLe
        _ ≤ S.card + Fintype.card Q := by rw [hQEncard]; exact add_le_add hICardLe le_rfl
    exact_mod_cast h
  have hQCard : Fintype.card Q ≤ Fintype.card E.τ := by
    have h : (Fintype.card Q : ℕ∞) ≤ Fintype.card E.τ := by
      rw [← hQEncard, ← hRangeCard2]
      exact Set.encard_le_encard hQLe8
    exact_mod_cast h
  have hIndep44 : AlgebraicIndepOn ℚ id J := AlgebraicIndependent.matroid_indep_iff.1 hIndexJ.indep
  have hIQ2 : AlgebraicIndependent ℚ (Sum.elim (fun q : Q => (q : E.K)) fun i : I => (i : E.K)) := by
    have hinj : Function.Injective
        (Sum.elim (fun q : Q => (⟨q, q.2.1⟩ : J)) fun i : I => (⟨i, hIJ i.2⟩ : J)) := by
      refine Function.Injective.sumElim ?_ ?_ ?_
      · intro a b h
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h
      · intro a b h
        simp only [Subtype.mk.injEq] at h
        exact Subtype.ext h
      · intro q i h
        have h' : (q : E.K) = i := congrArg Subtype.val h
        exact q.2.2 (h' ▸ i.2)
    convert hIndep44.comp _ hinj using 1
    funext x
    cases x <;> rfl
  set R₀ := Algebra.adjoin ℚ (Set.range fun i : I => (i : E.K))
  set ua_mem_univ := Subalgebra.algebraicClosure R₀ E.K
  have hQAlgIndep : AlgebraicIndependent ua_mem_univ (fun q : Q => (q : E.K)) :=
    (AlgebraicIndependent.sumElim_iff.1 hIQ2).2.subalgebraAlgebraicClosure
  set v : Option S → E.K := fun o => o.elim (z i₀) fun s => z s
  set w : Q ⊕ Option S → E.K := Sum.elim (fun q => (q : E.K)) v
  have hYAlgOfSize : ∀ t, AlgOfSize2 (G g) E.y (E.y t) := (hMAux8 E g (z i₀) (z i₀) (hz.2.2 i₀) (hz.2.2 i₀)).2.2.2.2.1
  have hgLe : g ≤ G g := self_le_growth hL.1 g
  have hSc : S.card ≤ Fintype.card ι := Finset.card_le_univ S
  have hCardBound6 : Fintype.card E.τ < Fintype.card (Q ⊕ Option S) := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
    omega
  have hCardLe46 : Fintype.card (Q ⊕ Option S) ≤ G g := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_coe]
    have := twice_add_one_le_growth2 hL.1 g
    have := hz.1
    have := hz.2.1
    omega
  have product_le_saturatedFamily : E.StructuralData (G g) w := by
    refine ⟨hz.1.trans hgLe, hCardLe46, ?_⟩
    rintro (q | _ | s)
    · obtain ⟨t, ht⟩ := hQLe8 q q.2
      change AlgOfSize2 (G g) E.y (q : E.K)
      rw [← ht]
      exact hYAlgOfSize t
    · exact alg_of_size_mono2 hgLe (hz.2.2 i₀)
    · exact alg_of_size_mono2 hgLe (hz.2.2 s)
  obtain ⟨H, hHNonneg, hErrorBound, hEstimate11⟩ := hC E (G g) (Q ⊕ Option S) w product_le_saturatedFamily hCardBound6
  have hHPrimeNonneg : sumAlgEquiv ℤ Q (Option S) H ≠ 0 :=
    (map_ne_zero_iff _ (sumAlgEquiv ℤ Q (Option S)).injective).2 hHNonneg
  obtain ⟨a, ha⟩ := ne_zero_iff.1 hHPrimeNonneg
  have hcb : Bounded2 (G (G g)) ((sumAlgEquiv ℤ Q (Option S) H).coeff a) := bounded_coeff_sum_alg_equiv5 hErrorBound a
  have hvBase : ∀ o, v o ∈ ua_mem_univ := by
    rintro (_ | s)
    · refine (Subalgebra.mem_algebraicClosure _ _).2 ?_
      change IsAlgebraic (Algebra.adjoin ℚ (Set.range fun i : I => (i : E.K))) (z i₀)
      rw [Subtype.range_coe]
      exact halg
    · exact (Subalgebra.mem_algebraicClosure _ _).2
        (isAlgebraic_algebraMap (⟨z s, Algebra.subset_adjoin ⟨⟨z s, Set.mem_image_of_mem z s.2⟩, rfl⟩⟩ : R₀))
  set φ : MvPolynomial (Option S) ℤ →ₐ[ℤ] ua_mem_univ := aeval fun o => ⟨v o, hvBase o⟩
  have hφ : ∀ p, (φ p : E.K) = aeval v p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => simp [φ]
    | add p q hp hq => simp [hp, hq]
    | mul_X p o hp => simp [hp, φ]
  have key : ∀ P : MvPolynomial (Q ⊕ Option S) ℤ,
      aeval (fun q : Q => (q : E.K)) (map (φ : MvPolynomial (Option S) ℤ →+* ua_mem_univ) (sumAlgEquiv ℤ Q (Option S) P)) =
        aeval w P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      rcases i with q | o
      · simp [hp, w]
      · simp [hp, w, φ]
  have hMapEq12 : map (φ : MvPolynomial (Option S) ℤ →+* ua_mem_univ) (sumAlgEquiv ℤ Q (Option S) H) = 0 :=
    hQAlgIndep.eq_zero_of_aeval_eq_zero _ (by rw [key]; exact hEstimate11)
  have hvc : aeval v ((sumAlgEquiv ℤ Q (Option S) H).coeff a) = 0 := by
    have h := congrArg (fun P : MvPolynomial Q ua_mem_univ => P.coeff a) hMapEq12
    simp only [coeff_map] at h
    have h0 : φ ((sumAlgEquiv ℤ Q (Option S) H).coeff a) = 0 := by simpa using h
    rw [← hφ, h0, ZeroMemClass.coe_zero]
  set f : Option S → ι := fun o => o.elim i₀ Subtype.val
  have hf : Function.Injective f := by
    rintro (_ | ⟨s, hs⟩) (_ | ⟨s', hs'⟩) h
    · rfl
    · simp only [f, Option.elim_none, Option.elim_some] at h
      exact absurd (h ▸ hs') hi₀
    · simp only [f, Option.elim_none, Option.elim_some] at h
      exact absurd (h ▸ hs) hi₀
    · simp only [f, Option.elim_some] at h
      subst h
      rfl
  have hzf : z ∘ f = v := by
    funext o
    cases o <;> rfl
  refine ⟨rename f ((sumAlgEquiv ℤ Q (Option S) H).coeff a), ?_, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (rename_injective f hf)).2 ha
  · exact bounded_mono85 (growth_twice_le_lift hL g) (bounded_rename_of_injective15 hcb hf)
  · rw [aeval_rename, hzf]
    exact hvc

end ArithmeticCore.V.Vojta.Size2
