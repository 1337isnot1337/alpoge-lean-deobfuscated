/- Reading edition
Establishes a conditional property of the local data using a skeleton construction and a
characterization of membership, under assumptions on a scaling parameter of valuation at
most one.
-/

import P.SurfaceInequalities.L.LocalEstimateStatementCatalog

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Loc

open Module ValuedFunctionFields Val
open scoped NNReal Classical

theorem skeleton_property : SplitGadgetStep := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM hS μ hMuZero μ1 hμ
  have sk := T.loc.skel L S
  have en : ∀ {β}, β ∈ S.positiveDegreeBranches ↔ β ∈ S.nodeSupport2 ∧ 0 < S.d β.1 := Finset.mem_filter
  have fa : ∀ β ∈ S.positiveDegreeBranches, S.val (S.other4 β).1 = 2 ∧ S.proximity2 β ∈ S.positiveDegreeBranches := fun β h => (sk.2.2.2.2.1 hS β (en.1 h).1).2 h
  have fb := fun β h => sk.2.2.2.1 β (en.1 h).1 (fa β h).1
  have d0 : ∀ β ∈ S.positiveDegreeBranches, S.d (S.other4 β).1 = 0 := fun β h =>
    (hS.2 _ (S.swap_mem_branches_iff.mpr (en.1 h).1)).mpr (by rw [S.mapEq]; exact (en.1 h).2)
  have ne : ∀ β ∈ S.positiveDegreeBranches, S.other4 β ∉ S.positiveDegreeBranches := fun β h h' => by
    have := (en.1 h').2
    rw [d0 β h] at this
    exact lt_irrefl _ this
  obtain ⟨E, hESub, E2, -, -⟩ := exists_involution_transversal S.proximity2 S.positiveDegreeBranches (fun β h => (fa β h).2) (fun β h => (fb β h).2.2.1)
    (fun β h => (fb β h).2.1) (fun _ => True) fun _ _ => .inl trivial
  have hE : S.IsOneSidedNodeSet E := fun β h => ⟨(en.1 (hESub h)).1, fun h' => ne β (hESub h) (hESub h')⟩
  have μb : b.1 μ ≠ 0 := (map_ne_zero _).mpr hMuZero
  have mid : ∀ β ∈ E, M.IsAdmissibleScale b.1 β μ := fun β h => ⟨μ1, fun hn => by
    have x1 := (T.loc.coord L Ω F t hB X b S M hM β).2.2.1
    have x0 : M.v (S.other4 β).1 (M.par β) ≠ 0 := (map_ne_zero _).mpr fun h => by simp [h] at x1
    exact not_le.mp fun h' => (hμ β hn).not_ge ((negLog_le_iff x0 μb).mpr h')⟩
  obtain ⟨S₁, M₁, e, new, h₁, R, hm⟩ := T.point_bound_inputs.insert L Ω F t hB X b S M hM E (fun _ => μ) hE mid
  obtain ⟨r1, -, r2⟩ := T.point_bound_inputs.refined L Ω F S S₁ M M₁ e E new hE R
  have s1 := T.loc.skel L S₁
  let U : Set S₁.ι := e.ι '' {i | S.d i = 0}
  have hUpMemIff : ∀ β : S.ComponentPlace, (e.up β).1 ∈ U ↔ S.d β.1 = 0 := fun β => by
    rw [e.fst]
    exact e.ι.injective.mem_set_image
  have hNewNotMem : ∀ β ∈ E, new β ∉ U := fun β h ⟨i, _, hi⟩ => (R.newBranchProps β h).1 i hi
  have hDUp : ∀ β : S.ComponentPlace, S₁.d (e.up β).1 = S.d β.1 := fun β => by rw [e.fst, r1]
  have hUpNotMem : ∀ β ∈ S.positiveDegreeBranches, (e.up β).1 ∉ U := fun β h h' => (en.1 h).2.ne' ((hUpMemIff β).1 h')
  have hOfEquivUp : ∀ β ∈ S.positiveDegreeBranches, β ∉ E → S₁.other4 (e.up β) = e.up (S.other4 β) := fun β h h' =>
    R.keep β h' fun h'' => ne β h (hESub h'')
  have hTopUp : ∀ β ∈ S.positiveDegreeBranches, β ∉ E → S₁.proximity2 (e.up β) = S₁.other4 (e.up (S.other4 (S.proximity2 β))) ∧
      S₁.proximity2 (S₁.other4 (e.up (S.other4 (S.proximity2 β)))) = e.up β := fun β h h' => by
    obtain ⟨f1, f2, -, hBranchIff⟩ := fb β h
    have tt := (hBranchIff _ (S.swap_mem_branches_iff.mpr f1)).mpr (.inr rfl)
    have hValTwo : S₁.val (S₁.other4 (e.up β)).1 = 2 := by rw [hOfEquivUp β h h', e.fst, R.val, (fa β h).1]
    obtain ⟨-, -, hPosLevel, hInvariance⟩ := s1.2.2.2.1 _ ((R.nodes β).mpr (en.1 h).1) hValTwo
    have : S₁.proximity2 (e.up β) = S₁.other4 (e.up (S.other4 (S.proximity2 β))) := by
      rcases (hInvariance _ ((R.nodes _).mpr (S.swap_mem_branches_iff.mpr f1))).mp (by rw [hOfEquivUp β h h', e.fst, e.fst, tt]) with h2 | h2
      · exact (f2 (S.swap_injective2 (e.up.injective (h2.trans (hOfEquivUp β h h'))))).elim
      · rw [h2, S₁.mapEq]
    exact ⟨this, this ▸ hPosLevel⟩
  have hTopMem : ∀ β ∈ S.positiveDegreeBranches, β ∉ E → S.proximity2 β ∈ E := fun β h h' => by
    by_contra h2
    exact h' ((E2 β h).mpr h2)
  have cs : ∀ γ ∈ S₁.nodeSupport2, γ.1 ∉ U → (∃ β ∈ S.positiveDegreeBranches, γ = e.up β) ∨
      ∃ β ∈ E, γ.1 = new β ∧ (γ = S₁.other4 (e.up β) ∨ γ = S₁.other4 (e.up (S.other4 β))) := fun γ hγ h => by
    rcases R.all γ.1 with ⟨i, hi⟩ | ⟨β, hβ, hi⟩
    · obtain ⟨β, rfl⟩ := e.map_inl3 γ i hi.symm
      exact .inl ⟨β, en.2 ⟨(R.nodes β).mp hγ, (hS.1 _).1.lt_of_ne' fun h' => h ((hUpMemIff β).2 h')⟩, rfl⟩
    · exact .inr ⟨β, hβ, hi.symm, ((r2 β hβ).2 γ hγ).mp hi.symm⟩
  have two : ∀ i ∈ U, genus2 L (S₁.K i) = 0 ∧ S₁.val i = 2 := by
    rintro _ ⟨i, hi, rfl⟩
    have hSi := (hS.1 i).2 hi
    have := sk.1 i
    rw [hi, hSi] at this
    rw [e.genus2, R.val]
    exact ⟨hSi, by omega⟩
  have alt : ∀ γ ∈ S₁.nodeSupport2, γ.1 ∉ U → (S₁.d γ.1 = 0 ↔ 0 < S₁.d (S₁.next U γ).1) := fun γ hγ h => by
    rcases cs γ hγ h with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, rfl | rfl⟩
    · refine iff_of_false (by rw [hDUp]; exact (en.1 hβ).2.ne') (not_lt.mpr (le_of_eq ?_))
      by_cases h' : β ∈ E
      · rw [NodalConfiguration.next, if_neg (by rw [(R.cut β h').1]; exact hNewNotMem β h'), (R.cut β h').1, (r2 β h').1]
      · rw [NodalConfiguration.next, if_pos (by rw [hOfEquivUp β hβ h']; exact (hUpMemIff _).2 (d0 β hβ)), (hTopUp β hβ h').1,
          (R.cut _ (hTopMem β hβ h')).2, (r2 _ (hTopMem β hβ h')).1]
    · refine iff_of_true (by rw [hi, (r2 β hβ).1]) ?_
      rw [NodalConfiguration.next, S₁.mapEq, if_neg (hUpNotMem β (hESub hβ)), hDUp]
      exact (en.1 (hESub hβ)).2
    · refine iff_of_true (by rw [hi, (r2 β hβ).1]) ?_
      have := (hTopUp _ (fa β (hESub hβ)).2 ((E2 β (hESub hβ)).mp hβ)).2
      rw [(fb β (hESub hβ)).2.2.1] at this
      rw [NodalConfiguration.next, S₁.mapEq, if_pos ((hUpMemIff _).2 (d0 β (hESub hβ))), this, hDUp]
      exact (en.1 (fa β (hESub hβ)).2).2
  have hS1Prop : S₁.HasNonnegDegrees := fun i => by
    rcases R.all i with ⟨j, rfl⟩ | ⟨β, hβ, rfl⟩
    · rw [r1, e.genus2]
      exact hS.1 j
    · exact ⟨(r2 β hβ).1.ge, fun _ => (R.newBranchProps β hβ).2.1⟩
  have ap : S₁.DisjointSupport U := by
    rintro γ hγ ⟨i, hi, hi'⟩
    obtain ⟨β, rfl⟩ := e.map_inl3 γ i hi'.symm
    have n1 := (R.nodes β).mp hγ
    have hOfEquivMem : S.other4 β ∈ S.positiveDegreeBranches := en.2 ⟨S.swap_mem_branches_iff.mpr n1, (hS.2 β n1).mp ((hUpMemIff β).1 ⟨i, hi, hi'⟩)⟩
    by_cases h' : S.other4 β ∈ E
    · have := (R.cut _ h').2
      rw [S.mapEq] at this
      rw [this]
      exact hNewNotMem _ h'
    · have := hOfEquivUp _ hOfEquivMem h'
      rw [S.mapEq] at this
      rw [← this, S₁.mapEq]
      exact hUpNotMem _ hOfEquivMem
  refine ⟨S₁, M₁, U, h₁, ⟨fun i h => ⟨(two i h).1, .inr (two i h).2⟩, ap, fun γ hγ h _ h' => ?_⟩,
    fun i h => (two i h).2, hS1Prop, alt, fun γ hγ γ' hγ' hGammaNe h1 h2 h3 => ?_, fun γ hγ => ?_⟩
  · have := alt γ hγ fun h2 => ap γ hγ h2 h
    rw [NodalConfiguration.next, if_pos h, h'] at this
    rcases (hS1Prop γ.1).1.lt_or_eq with h3 | h3
    · exact h3.ne' (this.mpr h3)
    · exact (this.mp h3.symm).ne h3
  · rcases cs γ hγ h2 with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, h4⟩
    · exact ((en.1 hβ).2.ne' (hDUp β ▸ h3)).elim
    · have a1 := hUpNotMem β (hESub hβ)
      have a2 := (hUpMemIff _).2 (d0 β (hESub hβ))
      rcases ((r2 β hβ).2 γ' hγ').mp (h1 ▸ hi) with h5 | h5 <;> rcases h4 with h4 | h4
      · exact (hGammaNe (h4.trans h5.symm)).elim
      · rw [h4, h5, S₁.mapEq, S₁.mapEq]
        exact iff_of_true a2 a1
      · rw [h4, h5, S₁.mapEq, S₁.mapEq]
        exact iff_of_false a1 (not_not.mpr a2)
      · exact (hGammaNe (h4.trans h5.symm)).elim
  · obtain ⟨n1, hGammaCond⟩ := Finset.mem_filter.mp hγ
    have hU : γ.1 ∉ U := by
      rintro ⟨i, hi, hi'⟩
      rw [← hi', r1, hi] at hGammaCond
      exact lt_irrefl _ hGammaCond
    rcases cs γ n1 hU with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, -⟩
    · by_cases h' : β ∈ E
      · rw [if_neg (by rw [(R.cut β h').1]; exact hNewNotMem β h'), GaussianRayAgreement.branchLength, (R.cut β h').1, R.par]
        have := (hm β h').1.sub_const_of_scaled hMuZero 0
        rw [map_zero, sub_zero, map_zero] at this
        rw [this, max_eq_left zero_le]
      · rw [if_pos (by rw [hOfEquivUp β hβ h']; exact (hUpMemIff _).2 (d0 β hβ)), GaussianRayAgreement.branchLength, hOfEquivUp β hβ h', e.fst, e.v, R.par]
        exact hμ β (en.1 hβ).1
    · rw [hi, (r2 β hβ).1] at hGammaCond
      exact (lt_irrefl _ hGammaCond).elim

end ArithmeticCore.BogomolovMiyaokaYauTheory.Loc
