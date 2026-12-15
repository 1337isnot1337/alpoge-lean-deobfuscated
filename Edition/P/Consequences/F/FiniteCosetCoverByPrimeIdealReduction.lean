/- Reading edition
Reduces finite coset covers of subgroup points satisfying homogeneous equations to prime
ideals determined by those points, then applies generic specialisation arguments.
-/

module
public import P.Consequences.D.DenseSubgroupsAndLogFormCriteria

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace FiniteCosetCoverReduction
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}
  {G : ω.importedGroupLaw} {E : Type} [Field E] [Algebra k E]

def IsChartSolution (Γ : AddSubgroup (G.RationalPoint2 E)) (σ : ι' → MvPolynomial (Fin (r + 1)) E) (o : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) (P : G.RationalPoint2 E) : Prop :=
  P ∈ Γ ∧ P.On2 σ ∧ ∃ x, P.Has2 x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0

def FiniteCosetCover (Γ : AddSubgroup (G.RationalPoint2 E)) (σ : ι' → MvPolynomial (Fin (r + 1)) E) (o : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) : Prop :=
  ∃ s : Finset (G.RationalPoint2 E × AddSubgroup (G.RationalPoint2 E)), (∀ c ∈ s, ∀ P, P - c.1 ∈ c.2 → P ∈ Γ ∧ P.On2 σ) ∧
    ∀ P, IsChartSolution Γ σ o I P → ∃ c ∈ s, P - c.1 ∈ c.2

variable {Γ : AddSubgroup (G.RationalPoint2 E)} {σ : ι' → MvPolynomial (Fin (r + 1)) E} {o : Fin (r + 1)}

theorem coset_cover_of_solution_imp {I J : Ideal (MvPolynomial (Fin (r + 1)) E)} (hIndexJ : FiniteCosetCover Γ σ o J)
    (h : ∀ P, IsChartSolution Γ σ o I P → IsChartSolution Γ σ o J P) : FiniteCosetCover Γ σ o I := by
  obtain ⟨s, hs, hs'⟩ := hIndexJ
  exact ⟨s, hs, fun P hP => hs' P (h P hP)⟩

theorem coset_cover_of_solution_disjunction {I J J' : Ideal (MvPolynomial (Fin (r + 1)) E)} (hIndexJ : FiniteCosetCover Γ σ o J)
    (hJ' : FiniteCosetCover Γ σ o J') (h : ∀ P, IsChartSolution Γ σ o I P → IsChartSolution Γ σ o J P ∨ IsChartSolution Γ σ o J' P) : FiniteCosetCover Γ σ o I := by
  classical
  obtain ⟨s, hs, hs'⟩ := hIndexJ
  obtain ⟨s', ht, ht'⟩ := hJ'
  refine ⟨s ∪ s', fun c hc => ?_, fun P hP => ?_⟩
  · rcases Finset.mem_union.1 hc with hc | hc
    exacts [hs c hc, ht c hc]
  · rcases h P hP with hP | hP
    · obtain ⟨c, hc, hPc⟩ := hs' P hP
      exact ⟨c, Finset.mem_union_left _ hc, hPc⟩
    · obtain ⟨c, hc, hPc⟩ := ht' P hP
      exact ⟨c, Finset.mem_union_right _ hc, hPc⟩

theorem coset_cover_top : FiniteCosetCover Γ σ o ⊤ :=
  ⟨∅, by simp, fun _ ⟨_, _, x, _, _, hx⟩ => absurd (hx 1 Submodule.mem_top) (by simp)⟩

theorem forall_eval_eq_zero_iff_le_ker (I : Ideal (MvPolynomial (Fin (r + 1)) E)) (x : Fin (r + 1) → E) :
    (∀ q ∈ I, eval x q = 0) ↔ I ≤ RingHom.ker (eval x) :=
  ⟨fun h _ hq => RingHom.mem_ker.2 (h _ hq), fun h _ hq => RingHom.mem_ker.1 (h hq)⟩

theorem coset_cover_of_prime_cases (hStepDistLe : ∀ I : Ideal (MvPolynomial (Fin (r + 1)) E), I.IsPrime →
      (∀ q, (∀ P x, P ∈ Γ → P.On2 σ → P.Has2 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) →
      FiniteCosetCover Γ σ o I) (I : Ideal (MvPolynomial (Fin (r + 1)) E)) : FiniteCosetCover Γ σ o I := by
  classical
  induction I using IsNoetherian.induction with
  | hgt I IH =>
  let J : Ideal (MvPolynomial (Fin (r + 1)) E) := ⨅ (x : Fin (r + 1) → E)
    (_ : ∃ P, P ∈ Γ ∧ P.On2 σ ∧ P.Has2 x ∧ x o = 1 ∧ ∀ q ∈ I, eval x q = 0), RingHom.ker (eval x)
  have hIndexJ : ∀ q, q ∈ J ↔
      ∀ P x, P ∈ Γ → P.On2 σ → P.Has2 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0 := by
    intro q
    simp only [J, Submodule.mem_iInf, RingHom.mem_ker]
    constructor
    · intro h P x h1 h2 h3 h4 h5
      exact h x ⟨P, h1, h2, h3, h4, h5⟩
    · rintro h x ⟨P, h1, h2, h3, h4, h5⟩
      exact h P x h1 h2 h3 h4 h5
  have hIJ : I ≤ J := fun q hq => (hIndexJ q).2 fun P x _ _ _ _ h5 => h5 q hq
  rcases hIJ.lt_or_eq with hlt | heq
  · refine coset_cover_of_solution_imp (IH J hlt) ?_
    rintro P ⟨h1, h2, x, h3, h4, h5⟩
    exact ⟨h1, h2, x, h3, h4, fun q hq => (hIndexJ q).1 hq P x h1 h2 h3 h4 h5⟩
  have hNullstellensatz8 : ∀ q, (∀ P x, P ∈ Γ → P.On2 σ → P.Has2 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) →
      eval x q = 0) → q ∈ I := fun q h => heq ▸ (hIndexJ q).2 h
  by_cases htop : I = ⊤
  · subst htop
    exact coset_cover_top
  by_cases hprime : Ideal.IsPrime I
  · exact hStepDistLe I hprime hNullstellensatz8
  obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g, f * g ∈ I ∧ f ∉ I ∧ g ∉ I := by
    by_contra h
    push_neg at h
    refine hprime ⟨htop, fun {f g} hfg => ?_⟩
    by_contra hc
    push_neg at hc
    exact hc.2 (h f g hfg hc.1)
  have hlt : ∀ f, f ∉ I → I < I ⊔ Ideal.span {f} := fun f hf =>
    SetLike.lt_iff_le_and_exists.2 ⟨le_sup_left, f, Ideal.mem_sup_right (Ideal.subset_span rfl), hf⟩
  refine coset_cover_of_solution_disjunction (IH _ (hlt f hf)) (IH _ (hlt g hg)) ?_
  rintro P ⟨h1, h2, x, h3, h4, h5⟩
  have hx : eval x f = 0 ∨ eval x g = 0 := by
    rw [← mul_eq_zero, ← map_mul]
    exact h5 _ hfg
  have hI := (forall_eval_eq_zero_iff_le_ker I x).1 h5
  rcases hx with hx | hx
  · exact Or.inl ⟨h1, h2, x, h3, h4, (forall_eval_eq_zero_iff_le_ker _ x).2
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)))⟩
  · exact Or.inr ⟨h1, h2, x, h3, h4, (forall_eval_eq_zero_iff_le_ker _ x).2
      (sup_le hI ((Ideal.span_singleton_le_iff_mem _).2 (RingHom.mem_ker.2 hx)))⟩

theorem coset_cover_of_generic_coordinates {p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop}
    (hC : DenseSubgroupLogFormCriterion p) (hTorsion22 : SpecialisationsClosedUnderSubAdd) [NumberField k] (hρ : Homogeneous2 ρ) (G : ω.importedGroupLaw)
    (hS : ω.Spanning2) (hCond19 : ω.Closed2) (hp : p ω.Λ) [IsAlgClosure k E] {σ : ι' → MvPolynomial (Fin (r + 1)) E}
    (hσ : Homogeneous2 σ) {Γ : AddSubgroup (G.RationalPoint2 E)} (hΓ : Γ.FG) {o : Fin (r + 1)} (ho : ω.Λ o = ∅)
    {I : Ideal (MvPolynomial (Fin (r + 1)) E)}
    (hNullstellensatz8 : ∀ q, (∀ P x, P ∈ Γ → P.On2 σ → P.Has2 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I)
    {K : Type} [Field K] [Algebra E K] [Algebra k K] [IsScalarTower k E K] (ξ : Fin (r + 1) → K)
    (hξ : ∀ q, aeval ξ q = 0 ↔ q ∈ I) (hadj : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    FiniteCosetCover Γ σ o I := by
  classical
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  by_cases hNonzero : ∃ s₀, IsChartSolution Γ σ o I s₀
  swap
  · exact ⟨∅, by simp, fun P hP => (hNonzero ⟨P, hP⟩).elim⟩
  obtain ⟨s₀, hs₀⟩ := hNonzero
  have hmem : ∀ q : MvPolynomial (Fin (r + 1)) E, (∀ P x, P ∈ Γ → P.On2 σ → P.Has2 x → x o = 1 →
      (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → aeval ξ q = 0 := fun q h => (hξ q).2 (hNullstellensatz8 q h)
  have hXiOne : ξ o = 1 := by
    have := hmem (X o - 1) fun P x _ _ _ h4 _ => by simp [h4]
    simpa [sub_eq_zero] using this
  have hRhoVanish : ∀ i, aeval ξ (ρ i) = 0 := by
    intro i
    rw [← MvPolynomial.aeval_map_algebraMap E]
    refine hmem _ fun P x _ _ h3 _ _ => ?_
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
    exact h3.satisfies_equations hρ i
  have hIn : ω.InChart2 o ξ := ⟨ho, hXiOne, hRhoVanish⟩
  have hWitness : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q ≠ 0 → ∃ γ ∈ Γ, ∃ x, γ.Has2 x ∧ eval x q ≠ 0 ∧
      ∀ q' : MvPolynomial (Fin (r + 1)) E, aeval ξ q' = 0 → eval x q' = 0 := by
    intro q hq
    have hqNotMem : q ∉ I := fun h => hq ((hξ q).2 h)
    have h := mt (hNullstellensatz8 q) hqNotMem
    push_neg at h
    obtain ⟨P, x, h1, -, h3, -, h5, hEvalNe⟩ := h
    exact ⟨P, h1, x, h3, hEvalNe, fun q' hq' => h5 q' ((hξ q').1 hq')⟩
  have hconst := hC k r ι ρ hρ ω G hS hCond19 hp E K o ξ hIn hadj Γ hΓ hWitness
  obtain ⟨P₀, hP₀⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hRhoVanish ⟨o, ho, by rw [hXiOne]; exact one_ne_zero⟩
  have hSpec := hTorsion22 k r ι ρ hρ ω G hS E K o ξ P₀ hIn hP₀ hadj hconst
  have hspec : ∀ P, IsChartSolution Γ σ o I P → importedLogForms.RationalPoint2.Specialises2 E P₀ P := by
    rintro P ⟨-, -, x, h3, h4, h5⟩
    refine (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval (E := E) hP₀ h3 hXiOne h4).2 fun q hq => ?_
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    exact h5 q ((hξ q).1 hq)
  have hPoint : importedLogForms.RationalPoint2.On2 P₀ σ := (hP₀.isOn_iff_of_chart_coordinates hσ).2 fun i => hmem (σ i) fun P x _ h2 h3 _ _ => by
    have := (h3.isOn_iff_of_chart_coordinates hσ).1 h2 i
    rwa [MvPolynomial.aeval_def, Algebra.algebraMap_self] at this
  have hSpecS := hspec s₀ hs₀
  let H : AddSubgroup (G.RationalPoint2 E) :=
    { carrier := {b | b ∈ Γ ∧ importedLogForms.RationalPoint2.Specialises2 E P₀ (s₀ + b)}
      zero_mem' := ⟨Γ.zero_mem, by simpa using hSpecS⟩
      add_mem' := fun {a b} ha hb => ⟨Γ.add_mem ha.1 hb.1, by
        have := hSpec _ _ _ ha.2 hSpecS hb.2
        rwa [show s₀ + a - s₀ + (s₀ + b) = s₀ + (a + b) by abel] at this⟩
      neg_mem' := fun {a} ha => ⟨Γ.neg_mem ha.1, by
        have := hSpec _ _ _ hSpecS ha.2 hSpecS
        rwa [show s₀ - (s₀ + a) + s₀ = s₀ + -a by abel] at this⟩ }
  have hAddSub : ∀ P : G.RationalPoint2 E, s₀ + (P - s₀) = P := fun P => by abel
  refine ⟨{(s₀, H)}, ?_, fun P hP => ⟨(s₀, H), Finset.mem_singleton_self _, Γ.sub_mem hP.1 hs₀.1, ?_⟩⟩
  · simp only [Finset.mem_singleton]
    rintro c rfl P ⟨h1, h2⟩
    rw [hAddSub] at h2
    refine ⟨by simpa [hAddSub] using Γ.add_mem hs₀.1 h1, fun i => ?_⟩
    obtain ⟨e, he⟩ := hσ i
    exact h2 (σ i) e he (hPoint i)
  · show importedLogForms.RationalPoint2.Specialises2 E P₀ (s₀ + (P - s₀))
    rw [hAddSub]
    exact hspec P hP

theorem coset_cover_of_prime_vanishing_ideal {p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop}
    (hC : DenseSubgroupLogFormCriterion p) (hTorsion22 : SpecialisationsClosedUnderSubAdd) [NumberField k] (hρ : Homogeneous2 ρ) (G : ω.importedGroupLaw)
    (hS : ω.Spanning2) (hCond19 : ω.Closed2) (hp : p ω.Λ) [IsAlgClosure k E] {σ : ι' → MvPolynomial (Fin (r + 1)) E}
    (hσ : Homogeneous2 σ) {Γ : AddSubgroup (G.RationalPoint2 E)} (hΓ : Γ.FG) {o : Fin (r + 1)} (ho : ω.Λ o = ∅)
    (I : Ideal (MvPolynomial (Fin (r + 1)) E)) [I.IsPrime]
    (hNullstellensatz8 : ∀ q, (∀ P x, P ∈ Γ → P.On2 σ → P.Has2 x → x o = 1 → (∀ q' ∈ I, eval x q' = 0) → eval x q = 0) → q ∈ I) :
    FiniteCosetCover Γ σ o I := by
  let A := MvPolynomial (Fin (r + 1)) E ⧸ I
  let ξ : Fin (r + 1) → FractionRing A := fun l => algebraMap A (FractionRing A) (Ideal.Quotient.mk I (X l))
  have h1 : ∀ q, aeval ξ q = algebraMap A (FractionRing A) (Ideal.Quotient.mk I q) := by
    intro q
    have : (IsScalarTower.toAlgHom E A (FractionRing A)).comp (Ideal.Quotient.mkₐ E I) = aeval ξ :=
      MvPolynomial.algHom_ext fun l => by simp [ξ]; rfl
    rw [← this]
    rfl
  refine coset_cover_of_generic_coordinates hC hTorsion22 hρ G hS hCond19 hp hσ hΓ ho hNullstellensatz8 ξ (fun q => ?_) ?_
  · rw [h1, map_eq_zero_iff _ (IsFractionRing.injective A (FractionRing A)), Ideal.Quotient.eq_zero_iff_mem]
  · refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    have hmem : ∀ c : A, algebraMap A (FractionRing A) c ∈ IntermediateField.adjoin E (Set.range ξ) := by
      intro c
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective c
      rw [← h1]
      refine IntermediateField.algebra_adjoin_le_adjoin E _ ?_
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨q, rfl⟩
    exact div_mem (hmem a) (hmem b)

end FiniteCosetCoverReduction

theorem derive_finite_coset_cover : FiniteCosetCoverReduction := by
  intro p hC hTorsion22 k _ _ r ι ι' ρ hρ ω G hS hCond19 hp E _ _ _ σ hσ Γ hΓ
  classical
  have hcov : ∀ o, ω.Λ o = ∅ → FiniteCosetCoverReduction.FiniteCosetCover Γ σ o ⊥ := fun o ho =>
    FiniteCosetCoverReduction.coset_cover_of_prime_cases (fun I _ hNullstellensatz8 => FiniteCosetCoverReduction.coset_cover_of_prime_vanishing_ideal hC hTorsion22 hρ G hS hCond19 hp hσ hΓ ho I hNullstellensatz8) ⊥
  let s : Finset (G.RationalPoint2 E × AddSubgroup (G.RationalPoint2 E)) :=
    Finset.univ.biUnion fun o => if h : ω.Λ o = ∅ then (hcov o h).choose else ∅
  refine ⟨s, fun P => ⟨fun ⟨hPMem, hPRest⟩ => ?_, fun ⟨c, hc, hPc⟩ => ?_⟩⟩
  · obtain ⟨o, x, ⟨ho, hxo, -⟩, hx⟩ := importedLogForms.RationalPoint2.exists_normalized_rep hρ (P : ω.RationalPoint2 E)
    obtain ⟨c, hc, hPc⟩ := (hcov o ho).choose_spec.2 P
      ⟨hPMem, hPRest, x, hx, hxo, fun q hq => by rw [Ideal.mem_bot.1 hq, map_zero]⟩
    exact ⟨c, Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, by rw [dif_pos ho]; exact hc⟩, hPc⟩
  · obtain ⟨o, -, ho'⟩ := Finset.mem_biUnion.1 hc
    split_ifs at ho' with ho
    · exact (hcov o ho).choose_spec.1 c ho' P hPc
    · simp at ho'

end ArithmeticResults.LogCotangent2
