/- Reading edition
Overwrites coordinates on a finite set to show a renamed copy is independent of the
original and of the fixed coordinates. Independent renamed copies then displace a point
by equal distances, through a conjugating element that fixes the comparison law.
-/

import P.ExplicitBounds.S.SymmetrizationLawStatements

noncomputable section
namespace ArithBounds.Symmetrization
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

private def overwriteOn (I : Finset CoordSlot) (t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))) (ω : SampleDomain) :
    SampleDomain :=
  fun n => if h : n ∈ I then t ⟨n, h⟩ else ω n

private theorem overwriteOn_eq_self {I : Finset CoordSlot} {t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))}
    {ω : SampleDomain} (h : restrictTo I ω = t) : overwriteOn I t ω = ω := by
  subst h
  funext n
  unfold overwriteOn
  split_ifs <;> rfl

private theorem dependsOn_overwrite {Γ : Type} {E : SampleDomain → Γ} {I K : Finset CoordSlot}
    (hE : DependsOn E ((I ∪ K : Finset CoordSlot) : Set CoordSlot))
    (t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))) :
    DependsOn (fun ω => E (overwriteOn I t ω)) (K : Set CoordSlot) := by
  intro ω ω' e
  apply hE
  intro n hn
  unfold overwriteOn
  split_ifs with h
  · rfl
  · exact e n ((Finset.mem_union.1 (Finset.mem_coe.1 hn)).resolve_left h)

private theorem prob_restrict_eq_pos (I : Finset CoordSlot) (t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))) :
    0 < prob (fun ω => restrictTo I ω = t) :=
  Locality.prob_pos_of_mem ((Locality.loc_restrict I).comp (· = t)) (ω := extend2 I t)
    (Locality.restrict_extend I t)

theorem swap_indep_law : SwapIndepLaw := by
  intro Γ E I K K' g hDisjointUnion hDisjointKPrimeK hEDependsOnUnion hex hind
  classical
  have hIK : Disjoint I K := hDisjointUnion.mono_right Finset.subset_union_left
  have hRenameRestrict : rename2 g (restrictTo I) = restrictTo I :=
    Renaming.rename_eq_of_disjoint (isInvolutiveSwap.renaming hex).1 hDisjointUnion.symm (Locality.restrict_dependsOn I)
  have hB : ∀ (b : Γ) (t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))),
      DependsOn (fun ω => E (overwriteOn I t ω) = b) (K : Set CoordSlot) := fun b t =>
    Locality.dependsOn_of_determined (dependsOn_overwrite hEDependsOnUnion t)
      (Locality.determined_comp _ (· = b))
  have hgB : ∀ (a : Γ) (t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))),
      DependsOn (rename2 g fun ω => E (overwriteOn I t ω) = a) (K' : Set CoordSlot) := fun a t => by
    simpa using isInvolutiveSwap.depends_on_rename hex (J := ∅) (Finset.disjoint_empty_left _)
      (Z := fun ω => E (overwriteOn I t ω) = a) (by simpa using hB a t)
  have hT : ∀ t : (n : I) → Fin (SizedIndex.size (n : CoordSlot)),
      DependsOn (fun ω => restrictTo I ω = t) (I : Set CoordSlot) := fun t =>
    Locality.dependsOn_of_determined (Locality.restrict_dependsOn I)
      (Locality.determined_comp _ (· = t))
  have pB : ∀ (b : Γ) (t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))),
      prob (fun ω => E (overwriteOn I t ω) = b) = prob (fun ω => E ω = b) := fun b t => by
    have h : prob (fun ω => E ω = b ∧ restrictTo I ω = t) =
        prob (fun ω => restrictTo I ω = t) * prob (fun ω => E (overwriteOn I t ω) = b) := by
      rw [← Locality.prob_and_of_disjoint (hT t) (hB b t) hIK]
      exact Locality.prob_congr fun ω =>
        ⟨fun ⟨e, x⟩ => ⟨x, by rwa [overwriteOn_eq_self x]⟩,
          fun ⟨x, e⟩ => ⟨by rwa [overwriteOn_eq_self x] at e, x⟩⟩
    exact mul_left_cancel₀ (prob_restrict_eq_pos I t).ne'
      (h.symm.trans ((hind.2.2 b t).trans (mul_comm _ _)))
  have triple : ∀ (a b : Γ) (t : (n : I) → Fin (SizedIndex.size (n : CoordSlot))),
      prob (fun ω => restrictTo I ω = t ∧ (rename2 g E ω = a ∧ E ω = b)) =
        prob (fun ω => restrictTo I ω = t) * (prob (fun ω => E ω = a) * prob (fun ω => E ω = b)) :=
      fun a b t => by
    have hKK' : DependsOn (fun ω => E (overwriteOn I t ω) = b ∧
        rename2 g (fun ω => E (overwriteOn I t ω) = a) ω) ((K ∪ K' : Finset CoordSlot) : Set CoordSlot) :=
      fun ω ω' e =>
        congrArg₂ And (hB b t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_left _ hn)))
          (hgB a t fun n hn => e n (Finset.mem_coe.2 (Finset.mem_union_right _ hn)))
    have hProbEq : prob (fun ω => restrictTo I ω = t ∧ (rename2 g E ω = a ∧ E ω = b)) =
        prob (fun ω => restrictTo I ω = t ∧
          (E (overwriteOn I t ω) = b ∧ rename2 g (fun ω => E (overwriteOn I t ω) = a) ω)) := by
      refine Locality.prob_congr fun ω => and_congr_right fun x => ?_
      have x' : restrictTo I (g.1.symm ω) = t := (congrFun hRenameRestrict ω).trans x
      have hg : (rename2 g E ω = a) ↔ rename2 g (fun ω => E (overwriteOn I t ω) = a) ω := by
        change E (g.1.symm ω) = a ↔ E (overwriteOn I t (g.1.symm ω)) = a
        rw [overwriteOn_eq_self x']
      rw [hg, overwriteOn_eq_self x, and_comm]
    rw [hProbEq, Locality.prob_and_of_disjoint (hT t) hKK' hDisjointUnion,
      Locality.prob_and_of_disjoint (hB b t) (hgB a t) hDisjointKPrimeK.symm,
      prob_rename g ⟨K, hB a t⟩, pB a t, pB b t, mul_comm (prob fun ω => E ω = b)]
  have hJointValue : ∀ a b : Γ, prob (fun ω => rename2 g E ω = a ∧ E ω = b) =
      prob (fun ω => E ω = a) * prob (fun ω => E ω = b) := fun a b => by
    have hJointLocal : Loc (fun ω => rename2 g E ω = a ∧ E ω = b) :=
      ((hind.1.rename2 g).pair2 hind.1).comp fun x => x.1 = a ∧ x.2 = b
    rw [← Locality.sum_prob_eq_and_eq_prob (Locality.loc_restrict I) hJointLocal (s := Finset.univ)
        fun _ _ => Finset.mem_univ _,
      Finset.sum_congr rfl fun t _ => triple a b t, ← Finset.sum_mul,
      Locality.sum_projections_eq_self (Locality.loc_restrict I) fun _ => Finset.mem_univ _, one_mul]
  have law : ∀ a : Γ, prob (fun ω => rename2 g E ω = a) = prob (fun ω => E ω = a) := fun a =>
    prob_rename g (hind.1.comp (· = a))
  refine ⟨⟨hind.1.rename2 g, hind.1, fun a b => by rw [hJointValue, law]⟩,
    (hind.1.rename2 g).pair2 hind.1, Locality.loc_restrict I, fun ⟨a, b⟩ t => ?_⟩
  have hPairRestrictValue : prob (fun ω => pair2 (rename2 g E) E ω = (a, b) ∧ restrictTo I ω = t) =
      prob (fun ω => restrictTo I ω = t ∧ (rename2 g E ω = a ∧ E ω = b)) :=
    Locality.prob_congr fun ω => by rw [Prod.ext_iff, and_comm]
  have hPairValue : prob (fun ω => pair2 (rename2 g E) E ω = (a, b)) =
      prob (fun ω => rename2 g E ω = a ∧ E ω = b) :=
    Locality.prob_congr fun ω => Prod.ext_iff
  rw [hPairRestrictValue, hPairValue, triple, hJointValue, mul_comm]

theorem indep_dist_equal : IndepDistEqual := by
  intro X _ _ _ Γ E w g g' hfix h1 h2
  have law : ApproxEqualJointLaws (rename2 g E) (rename2 g' E) := fun c =>
    (Locality.same_law_of_action h1.2.1 g c).trans (Locality.same_law_of_action h1.2.1 g' c).symm
  obtain ⟨γ, hγ, hGammaSpec⟩ := Locality.conj_pair (h1.1.pair2 h1.2.1) (h2.1.pair2 h2.2.1)
    (Locality.same_law_pair_of_indep h1 h2 law fun _ => rfl)
  have hk : rename2 (g'⁻¹ * γ * g) E = E := by
    funext ω
    change E (g.1.symm (γ.1.symm (g'.1 ω))) = E ω
    refine (congrFun hγ (g'.1 ω)).trans ?_
    change E (g'.1.symm (g'.1 ω)) = E ω
    rw [Equiv.symm_apply_apply]
  have hGammaSmul : γ • g • w = g' • w := by
    simpa [mul_smul] using congrArg (g' • ·) (hfix _ hk)
  rw [← dist_smul γ w (g • w), hfix γ hGammaSpec, hGammaSmul]

end ArithBounds.Symmetrization
