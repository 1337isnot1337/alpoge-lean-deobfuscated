/- Reading edition
Defines coefficient functionals on truncated polynomial spaces, describes annihilators of
support-restricted subspaces, and relates index weight with reversed slot degrees to
identify kernels of dual projections.
-/

module
public import P.CoordinateModels.W.WeightedCountsAndTruncatedDualRanks

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K] {N : ℝ}

variable (p K N) in
def conjugationEndomorphism (I : WittMultiIndex dep) : TruncatedDual p dep K N := (lcoeff K I).comp (truncatedSpace p dep K N).subtype

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem coeffFunctional_apply (I : WittMultiIndex dep) (Q : truncatedSpace p dep K N) : conjugationEndomorphism p K N I Q = (Q : CoordPolynomial K dep).coeff I := rfl

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem mem_truncatedAnnihilator_iff {M : Submodule K (CoordPolynomial K dep)} {φ : TruncatedDual p dep K N} :
    φ ∈ truncatedAnnihilator p dep K N M ↔ ∀ Q : truncatedSpace p dep K N, (Q : CoordPolynomial K dep) ∈ M → φ Q = 0 :=
  Submodule.mem_dualAnnihilator φ

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_mem_truncatedSpace {I : WittMultiIndex dep} (hI : indexWeight p 1 I < N) :
    (monomial I 1 : CoordPolynomial K dep) ∈ truncatedSpace p dep K N := by
  simp [weightBelow, hI]

omit [DecidableEq ι] in
theorem finite_indexWeight_lt (N : ℝ) : {I : WittMultiIndex dep | indexWeight p 1 I < N}.Finite :=
  (finite_index_weight_le (p := p) N).subset (Set.ofPred_subset_ofPred.2 fun _ => le_of_lt)

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
private theorem basisRestrictSupport_coe_eq_monomial (s : Set (WittMultiIndex dep)) (J : s) :
    ((basisRestrictSupport K s J : restrictSupport K s) : CoordPolynomial K dep) = monomial J.1 1 := by
  classical
  rw [← Module.Basis.repr_symm_single_one, basisRestrictSupport]
  ext m
  change (AddMonoidAlgebra.ofCoeff ((Finsupp.supportedEquivFinsupp (M := K) (R := K) s).symm
    (Finsupp.single J 1) : WittMultiIndex dep →₀ K)).coeff m = _
  rw [Finsupp.supportedEquivFinsupp_symm_single]
  rw [coeff_monomial, Finsupp.single_apply]

omit [DecidableEq ι] in
theorem dual_eq_sum_coeffFunctional (φ : TruncatedDual p dep K N) :
    φ = ∑ I ∈ (finite_indexWeight_lt (p := p) (dep := dep) N).toFinset.attach,
      φ ⟨monomial I.1 1, monomial_mem_truncatedSpace ((finite_indexWeight_lt N).mem_toFinset.1 I.2)⟩ •
        conjugationEndomorphism p K N I.1 := by
  classical
  let b : Module.Basis {a : WittMultiIndex dep | indexWeight p 1 a < N} K (truncatedSpace p dep K N) :=
    basisRestrictSupport K _
  refine b.ext fun J => ?_
  have hBEq : b J = ⟨monomial J.1 1, monomial_mem_truncatedSpace J.2⟩ :=
    Subtype.ext (basisRestrictSupport_coe_eq_monomial _ J)
  rw [hBEq]
  simp only [LinearMap.sum_apply]
  rw [Finset.sum_eq_single_of_mem ⟨J.1, (finite_indexWeight_lt N).mem_toFinset.2 J.2⟩
    (Finset.mem_attach _ _)]
  · simp [coeffFunctional_apply]
  · intro I _ hI
    simp [coeffFunctional_apply, coeff_monomial, show ¬(J : WittMultiIndex dep) = I.1 from fun h => hI (Subtype.ext h.symm)]

omit [DecidableEq ι] in
theorem annihilator_restrictSupport_eq_span (U : Set (WittMultiIndex dep)) :
    truncatedAnnihilator p dep K N (restrictSupport K U) = Submodule.span K (conjugationEndomorphism p K N '' Uᶜ) := by
  refine le_antisymm (fun φ hφ => ?_) (Submodule.span_le.2 ?_)
  · rw [dual_eq_sum_coeffFunctional φ]
    refine Submodule.sum_mem _ fun I _ => ?_
    by_cases hI : I.1 ∈ U
    · simp [mem_truncatedAnnihilator_iff.1 hφ ⟨monomial I.1 1, monomial_mem_truncatedSpace ((finite_indexWeight_lt N).mem_toFinset.1 I.2)⟩
        ((monomial_mem_restrictSupport K).2 (Or.inl hI))]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I.1, hI, rfl⟩)
  · rintro _ ⟨I, hI, rfl⟩
    exact mem_truncatedAnnihilator_iff.2 fun Q hQ => not_not.1 fun h => hI (hQ (mem_support_iff.2 h))

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem annihilator_weightBelow_eq_bot : truncatedAnnihilator p dep K N (weightBelow p dep K 1 N) = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hφ => LinearMap.ext fun Q => mem_truncatedAnnihilator_iff.1 hφ Q Q.2

omit [Fintype ι] [DecidableEq ι] in
theorem annihilator_weightAtLeast_eq_top : truncatedAnnihilator p dep K N (weightAtLeast p dep K 1 N) = ⊤ := by
  refine eq_top_iff.2 fun _ _ => mem_truncatedAnnihilator_iff.2 fun Q hQ => ?_
  have h0 : (Q : CoordPolynomial K dep) = 0 := support_eq_empty.1 <| Finset.eq_empty_of_forall_notMem
    fun a ha => not_le.2 (mem_weight_lt_iff.1 Q.2 a ha) (mem_weightedDegGeOne.1 hQ a ha)
  rw [show Q = 0 from Submodule.coe_eq_zero.1 h0, map_zero]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem annihilator_map_dualMap_eq_comap {u u' : Module.End K (truncatedSpace p dep K N)} {g : CoordPolynomial K dep →ₗ[K] CoordPolynomial K dep}
    (hu : ∀ Q, (u Q : CoordPolynomial K dep) = g Q) (h : ∀ Q, u (u' Q) = Q) (h' : ∀ Q, u' (u Q) = Q)
    (M : Submodule K (CoordPolynomial K dep)) :
    (truncatedAnnihilator p dep K N M).map u.dualMap = truncatedAnnihilator p dep K N (M.comap g) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun φ hφ => Submodule.mem_comap.2 <|
    mem_truncatedAnnihilator_iff.2 fun Q hQ => mem_truncatedAnnihilator_iff.1 hφ (u Q) (by rwa [hu])) fun ψ hψ => ?_
  refine ⟨ψ.comp u', mem_truncatedAnnihilator_iff.2 fun Q hQ => mem_truncatedAnnihilator_iff.1 hψ _ ?_,
    LinearMap.ext fun Q => congrArg ψ (h' Q)⟩
  rwa [Submodule.mem_comap, ← hu, h]

def reversedSlotDegree (p : ℕ) (a : WittMultiIndex dep) : ι → ℕ := slotDegree p (a.mapDomain reverseCoord)

variable (p dep) in
def slotVectorWeight (ω : ι → ℝ) (w : ι → ℕ) : ℝ := ∑ l, ω l * ((w l : ℝ) * p / (p : ℝ) ^ dep l)

theorem indexWeight_eq_slotVectorWeight (ω : ι → ℝ) (a : WittMultiIndex dep) : indexWeight p ω a = slotVectorWeight p dep ω (slotDegree p a) := indexWeight_eq_sum ω a

omit [Fintype ι] [DecidableEq ι] in
theorem mapDomain_reverse_reverse (a : WittMultiIndex dep) : (a.mapDomain (reverseCoord (dep := dep))).mapDomain reverseCoord = a := by
  rw [← Finsupp.mapDomain_comp, show (reverseCoord ∘ reverseCoord : CoordIndex dep → CoordIndex dep) = id from funext reverse_reverse2,
    Finsupp.mapDomain_id]

theorem reversedWeight_eq_slotVectorWeight (ω : ι → ℝ) (a : WittMultiIndex dep) : dualIndexWeight p ω a = slotVectorWeight p dep ω (reversedSlotDegree p a) :=
  (congrArg (dualIndexWeight p ω) (mapDomain_reverse_reverse a)).symm.trans
    ((dual_weight_reverse_eq_index_weight ω _).trans (indexWeight_eq_slotVectorWeight ω _))

omit [Fact p.Prime] [Fintype ι] in
theorem slot_degree_add (a b : WittMultiIndex dep) : slotDegree p (a + b) = slotDegree p a + slotDegree p b :=
  funext fun _ => map_add (Finsupp.weight _) a b

omit [Fact p.Prime] [Fintype ι] in
theorem slot_degree_zero : slotDegree p (0 : WittMultiIndex dep) = 0 := funext fun _ => map_zero (Finsupp.weight _)

omit [Fact p.Prime] [Fintype ι] in
theorem slot_degree_single (v : CoordIndex dep) (s : ℕ) :
    slotDegree p (Finsupp.single v s) = Pi.single v.1.1 (p ^ v.1.2 * s) := by
  funext l
  simp only [slotDegree, Finsupp.weight_single, Pi.single_apply, eq_comm (a := l), smul_eq_mul]
  split_ifs <;> ring

omit [Fact p.Prime] [Fintype ι] in
theorem reversedSlotDegree_add (a b : WittMultiIndex dep) : reversedSlotDegree p (a + b) = reversedSlotDegree p a + reversedSlotDegree p b := by
  simp only [reversedSlotDegree, Finsupp.mapDomain_add, slot_degree_add]

omit [Fact p.Prime] [Fintype ι] in
theorem reversedSlotDegree_zero : reversedSlotDegree p (0 : WittMultiIndex dep) = 0 := by
  simp only [reversedSlotDegree, Finsupp.mapDomain_zero, slot_degree_zero]

omit [Fact p.Prime] [Fintype ι] in
theorem reversedSlotDegree_single (v : CoordIndex dep) (s : ℕ) :
    reversedSlotDegree p (Finsupp.single v s) = Pi.single v.1.1 (p ^ (reverseCoord v).1.2 * s) :=
  (congrArg (slotDegree p) (Finsupp.mapDomain_single (f := reverseCoord))).trans (slot_degree_single _ _)

omit [DecidableEq ι] in
theorem finite_reversedWeight_lt (N : ℝ) : {a : WittMultiIndex dep | dualIndexWeight p 1 a < N}.Finite := by
  have hinj : Function.Injective (Finsupp.mapDomain (reverseCoord (dep := dep)) : WittMultiIndex dep → WittMultiIndex dep) :=
    Function.LeftInverse.injective (g := Finsupp.mapDomain reverseCoord) mapDomain_reverse_reverse
  refine ((finite_indexWeight_lt (p := p) (dep := dep) N).preimage hinj.injOn).subset fun a ha => ?_
  rw [Set.mem_preimage, Set.mem_ofPred_eq, ← dual_weight_reverse_eq_index_weight, mapDomain_reverse_reverse]
  exact ha

omit [DecidableEq ι] in
theorem finite_reversedWeightBelow (N : ℝ) : Module.Finite K (dualWeightLT p dep K 1 N) := by
  rw [dualWeightLT, restrictSupport_eq_span]
  exact Module.Finite.span_of_finite K ((finite_reversedWeight_lt N).image _)

theorem finrank_reversedWeightBelow_eq_dual (N : ℝ) :
    Module.finrank K (dualWeightLT p dep K 1 N) = Module.finrank K (TruncatedDual p dep K N) := by
  rw [finrank_eq_ncard_weight_lt]
  exact (Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)).trans (Nat.card_coe_set_eq _)

theorem ker_eq_of_map_top_map_bot (π : CoordPolynomial K dep →ₗ[K] TruncatedDual p dep K N) (hlt : (dualWeightLT p dep K 1 N).map π = ⊤)
    (hMapBot2 : (dualWeightGE p dep K 1 N).map π = ⊥) : LinearMap.ker π = dualWeightGE p dep K 1 N := by
  classical
  have := finite_reversedWeightBelow (p := p) (dep := dep) (K := K) N
  have hle : dualWeightGE p dep K 1 N ≤ LinearMap.ker π := LinearMap.le_ker_iff_map.2 hMapBot2
  have hinj : Function.Injective (π.domRestrict (dualWeightLT p dep K 1 N)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_reversedWeightBelow_eq_dual N)).2 <|
      LinearMap.range_eq_top.1 (by rw [LinearMap.range_domRestrict, hlt])
  have hdis : dualWeightLT p dep K 1 N ⊓ LinearMap.ker π = ⊥ := (Submodule.eq_bot_iff _).2 fun φ hφ =>
    congrArg Subtype.val (hinj (a₁ := ⟨φ, (Submodule.mem_inf.1 hφ).1⟩) (a₂ := 0)
      (by simpa using (Submodule.mem_inf.1 hφ).2))
  have htop : dualWeightGE p dep K 1 N ⊔ dualWeightLT p dep K 1 N = ⊤ := eq_top_iff.2 fun Q _ => by
    rw [Q.as_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rcases lt_or_ge (dualIndexWeight p 1 a) N with ha | ha
    · exact Submodule.mem_sup_right (by simp [dualWeightLT, ha])
    · exact Submodule.mem_sup_left (by simp [dualWeightGE, ha])
  rw [← top_inf_eq (LinearMap.ker π), ← htop, sup_inf_assoc_of_le _ hle, hdis, sup_bot_eq]

end AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
