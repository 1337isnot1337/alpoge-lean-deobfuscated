/- Reading edition
Reduces probabilities of finitely supported events to uniform counts on local
configurations and proves renaming invariance, fiber decompositions and independence for
disjoint supports.
-/

module

public import P.PrimeCoordinates.F.FiniteSampleProbabilityAndBlocksPart2

import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

variable {Γ Δ Θ : Type}

namespace Locality

abbrev localConfig (I : Finset CoordSlot) : Type := (n : I) → Fin (SizedIndex.size (n : CoordSlot))

theorem restrict_extend (I : Finset CoordSlot) (x : localConfig I) : restrictTo I (extend2 I x) = x :=
  funext fun n => by simp [restrictTo, extend2, n.2]

theorem apply_extend_restrict {Z : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn Z (I : Set CoordSlot)) (ω : SampleDomain) :
    Z (extend2 I (restrictTo I ω)) = Z ω :=
  h fun i hi => by simp [restrictTo, extend2, Finset.mem_coe.mp hi]

theorem restrict_dependsOn (I : Finset CoordSlot) : DependsOn (restrictTo I) (I : Set CoordSlot) :=
  fun _ _ h => funext fun n => h n n.2

theorem loc_restrict (I : Finset CoordSlot) : Loc (restrictTo I) := ⟨I, restrict_dependsOn I⟩

theorem dependsOn_of_determined {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {S : Set CoordSlot} (h : DependsOn Z S)
    (h' : determinedBy Z' Z) : DependsOn Z' S :=
  fun _ _ e => h' _ _ (h e)

theorem pair_dependsOn_support {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {I I' : Finset CoordSlot}
    (h : DependsOn Z (I : Set CoordSlot)) (h' : DependsOn Z' (I' : Set CoordSlot)) :
    DependsOn (pair2 Z Z') ((I ∪ I' : Finset CoordSlot) : Set CoordSlot) :=
  fun _ _ e => Prod.ext (h fun i hi => e i (by simp [hi])) (h' fun i hi => e i (by simp [hi]))

theorem determined_comp (Z : SampleDomain → Γ) (f : Γ → Δ) : determinedBy (fun ω => f (Z ω)) Z :=
  fun _ _ h => congrArg f h

theorem exists_pred_of_determined {Z : SampleDomain → Γ} {A : SampleDomain → Prop} (h : determinedBy A Z) :
    ∃ P : Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun hA => ⟨ω, rfl, hA⟩, fun ⟨ω', h₁, h₂⟩ => (h ω' ω h₁).mp h₂⟩⟩

theorem rename_mul (g h : RenamingGroup) (Z : SampleDomain → Γ) : rename2 (g * h) Z = rename2 g (rename2 h Z) := rfl

theorem rename_rename_inv (g : RenamingGroup) (Z : SampleDomain → Γ) : rename2 g (rename2 g⁻¹ Z) = Z := by
  rw [← rename_mul, mul_inv_cancel]; rfl

private theorem restrict_subtype_eq_iff {p : CoordSlot → Prop} {x y : SampleDomain} :
    (fun n : {n // p n} => x n) = (fun n : {n // p n} => y n) ↔ ∀ n, p n → x n = y n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

theorem dependsOn_rename {g : RenamingGroup} {I : Finset CoordSlot} (hg : Renaming g.1 I) {Z : SampleDomain → Γ}
    (h : DependsOn Z (I : Set CoordSlot)) : DependsOn (rename2 g Z) (I : Set CoordSlot) :=
  fun x y hxy => h (restrict_subtype_eq_iff.1 (hg.inv2.2 x y (restrict_subtype_eq_iff.2 hxy)))

theorem exists_common_support {Z : SampleDomain → Γ} (h : Loc Z) (g : RenamingGroup) :
    ∃ I : Finset CoordSlot, DependsOn Z (I : Set CoordSlot) ∧ Renaming g.1 I :=
  let ⟨J, hIndexJ⟩ := h; let ⟨K, hK⟩ := g.2; ⟨J ∪ K, hIndexJ.mono (by simp), hK.mono (by simp)⟩

theorem exists_common_dependence {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset CoordSlot, DependsOn Z (I : Set CoordSlot) ∧ DependsOn Z' (I : Set CoordSlot) :=
  let ⟨J, hIndexJ⟩ := h; let ⟨K, hK⟩ := h'; ⟨J ∪ K, hIndexJ.mono (by simp), hK.mono (by simp)⟩

theorem measurable_restrict (I : Finset CoordSlot) : Measurable (restrictTo I) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem map_restrict_singleton (I : Finset CoordSlot) (x : localConfig I) :
    (pairConsistencyIndicator.map (restrictTo I)).real {x} = 1 / Fintype.card (localConfig I) := by
  rw [show pairConsistencyIndicator.map (restrictTo I) = Measure.pi fun n : I =>
    (PMF.uniformOfFintype (Fin (SizedIndex.size (n : CoordSlot)))).toMeasure from
      Measure.infinitePi_map_restrict _, measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp [PMF.uniformOfFintype_apply, ENNReal.toReal_prod, Fintype.card_pi, Finset.prod_inv_distrib]

theorem uniform_prob_equiv {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    FiniteEntropy.prob (fun x => p (e x)) = FiniteEntropy.prob p := by
  classical simp [FiniteEntropy.prob, Fintype.card_congr e, Finset.card_equiv e (t := Finset.univ.filter p)]

theorem prob_nonneg (A : SampleDomain → Prop) : 0 ≤ prob A := measureReal_nonneg

theorem prob_le_one2 (A : SampleDomain → Prop) : prob A ≤ 1 := measureReal_le_one

theorem prob_congr {A B : SampleDomain → Prop} (h : ∀ ω, A ω ↔ B ω) : prob A = prob B :=
  congrArg prob (funext fun ω => propext (h ω))

theorem prob_eq_one {A : SampleDomain → Prop} (h : ∀ ω, A ω) : prob A = 1 := by simp [prob, h]

theorem prob_eq_zero {A : SampleDomain → Prop} (h : ∀ ω, ¬ A ω) : prob A = 0 := by simp [prob, h]

end Locality

theorem dependsOn_iff_kerOn {Z : SampleDomain → Γ} {I : Finset CoordSlot} :
    DependsOn Z (I : Set CoordSlot) ↔ ConfigPartition.DependsOnlyOn (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h fun i hi => congrFun e ⟨i, hi⟩, fun h _ _ e => h (funext fun n => e n n.2)⟩

theorem Loc.of_determined {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : determinedBy Z' Z) : Loc Z' :=
  let ⟨I, hI⟩ := h; ⟨I, Locality.dependsOn_of_determined hI h'⟩

theorem Loc.comp {Z : SampleDomain → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) :=
  h.of_determined (Locality.determined_comp Z f)

theorem Loc.pair2 {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Loc Z) (h' : Loc Z') : Loc (pair2 Z Z') :=
  let ⟨I, hI⟩ := h; let ⟨I', hI'⟩ := h'; ⟨I ∪ I', Locality.pair_dependsOn_support hI hI'⟩

theorem Loc.stack {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  classical
  have := Fintype.ofFinite σ
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun x y e => funext fun α => hI α fun i hi =>
    e i (Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hi⟩)⟩

theorem Loc.finite_range2 {Z : SampleDomain → Γ} (h : Loc Z) : (Set.range Z).Finite :=
  let ⟨I, hI⟩ := h
  (Set.finite_range fun x : Locality.localConfig I => Z (extend2 I x)).subset
    (Set.range_subset_iff.2 fun ω => ⟨restrictTo I ω, Locality.apply_extend_restrict hI ω⟩)

theorem ker_rename (g : RenamingGroup) (Z : SampleDomain → Γ) : Setoid.ker (rename2 g Z) = ConfigPartition.move g.1 (Setoid.ker Z) := rfl

theorem ker_restrict (I : Finset CoordSlot) : Setoid.ker (restrictTo I) = agreeOn I := rfl

theorem rename_eq_self_iff {g : RenamingGroup} {Z : SampleDomain → Γ} : rename2 g Z = Z ↔ g ∈ diagonal_equalizer_stable (Setoid.ker Z) :=
  ⟨fun h ω => Setoid.ker_def.2 <| Eq.symm <| by simpa [rename2] using congrFun h (g.1 ω),
    fun h => funext fun ω => by simpa [rename2] using (Setoid.ker_def.1 (h (g.1.symm ω))).symm⟩

theorem Loc.rename2 {Z : SampleDomain → Γ} (h : Loc Z) (g : RenamingGroup) : Loc (rename2 g Z) :=
  (Locality.exists_common_support h g).imp fun _ h => Locality.dependsOn_rename h.2 h.1

theorem prob_eq_local {A : SampleDomain → Prop} {I : Finset CoordSlot} (h : DependsOn A (I : Set CoordSlot)) :
    prob A = finiteProb I A := by
  classical rw [prob, finiteProb, FiniteEntropy.prob, show {ω | A ω} = restrictTo I ⁻¹' ↑({x | A (extend2 I x)} : Finset _)
    by ext ω; simp [Locality.apply_extend_restrict h ω],
    ← map_measureReal_apply (Locality.measurable_restrict I) (Set.toFinite _).measurableSet,
    ← sum_measureReal_singleton]
  simp only [Locality.map_restrict_singleton, Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem prob_rename (g : RenamingGroup) {A : SampleDomain → Prop} (h : Loc A) : prob (rename2 g A) = prob A := by
  open Locality in
  obtain ⟨I, hAI, hg⟩ := exists_common_support h g
  let e : localConfig I → localConfig I := fun x => rename2 g (restrictTo I) (extend2 I x)
  have he : Function.Surjective e := fun y => ⟨restrictTo I ((g : Equiv.Perm SampleDomain) (extend2 I y)), by
    change rename2 g (restrictTo I) (extend2 I (restrictTo I _)) = y
    rw [apply_extend_restrict (dependsOn_rename hg (restrict_dependsOn I))]; simp [rename2, restrict_extend]⟩
  rw [prob_eq_local (dependsOn_rename hg hAI), prob_eq_local hAI, finiteProb, finiteProb, ← uniform_prob_equiv
    (.ofBijective e ⟨Finite.injective_iff_surjective.mpr he, he⟩) fun y => A (extend2 I y)]
  exact congrArg _ (funext fun x => (apply_extend_restrict hAI _).symm)

namespace Locality

theorem measurableSet_of_loc {A : SampleDomain → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  convert measurable_restrict I (Set.toFinite {x | A (extend2 I x)}).measurableSet
  exact Set.ext fun ω => by simp [apply_extend_restrict hI ω]

theorem prob_pos_of_mem {A : SampleDomain → Prop} (h : Loc A) {ω : SampleDomain} (hω : A ω) : 0 < prob A := by
  obtain ⟨I, hI⟩ := h
  rw [prob_eq_local hI, finiteProb, FiniteEntropy.prob]
  refine div_pos ?_ (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨restrictTo I ω⟩)
  exact_mod_cast Finset.card_pos.mpr ⟨restrictTo I ω, by simp [apply_extend_restrict hI ω, hω]⟩

theorem sum_prob_eq_and_eq_prob {Z : SampleDomain → Γ} {A : SampleDomain → Prop} (hDataZ : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, prob (fun ω => Z ω = c ∧ A ω) = prob A := by
  have hU : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := Set.ext fun ω => by simpa using hs ω
  simp only [prob]
  rw [hU, measureReal_biUnion_finset _ fun c _ =>
    measurableSet_of_loc (A := fun ω => Z ω = c ∧ A ω) ((hDataZ.pair2 hA).comp fun p => p.1 = c ∧ p.2)]
  exact fun c _ d _ hcd => Set.disjoint_left.mpr fun ω h h' => hcd (h.1.symm.trans h'.1)

open Classical in
theorem prob_pred_eq_sum {Z : SampleDomain → Γ} (hDataZ : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    prob (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, prob fun ω => Z ω = c := by
  rw [← sum_prob_eq_and_eq_prob hDataZ (A := fun ω => P (Z ω)) (hDataZ.comp P) (s := s.filter P)
    fun ω h => Finset.mem_filter.mpr ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => prob_congr fun ω => ?_
  exact ⟨And.left, fun h => ⟨h, h ▸ (Finset.mem_filter.mp hc).2⟩⟩

theorem exists_finset_range {Z : SampleDomain → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.finite_range2.toFinset, fun ω => by simp⟩

theorem sum_projections_eq_self {Z : SampleDomain → Γ} (hDataZ : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, prob (fun ω => Z ω = c) = 1 := by
  simpa [prob_eq_one] using
    sum_prob_eq_and_eq_prob hDataZ (A := fun _ => True) (hDataZ.comp fun _ => True) fun ω _ => hs ω

theorem prob_uniform_pred [Fintype Γ] {E : SampleDomain → Γ} (h : Uniform2 E) (P : Γ → Prop) :
    prob (fun ω => P (E ω)) = FiniteEntropy.prob P := by
  rw [prob_pred_eq_sum h.1 P fun _ => Finset.mem_univ _]
  simp only [h.2, Finset.sum_const, nsmul_eq_mul, FiniteEntropy.prob, mul_one_div]

theorem prob_and_of_disjoint {A A' : SampleDomain → Prop} {I I' : Finset CoordSlot}
    (h : DependsOn A (I : Set CoordSlot)) (h' : DependsOn A' (I' : Set CoordSlot)) (hd : Disjoint I I') :
    prob (fun ω => A ω ∧ A' ω) = prob A * prob A' := by
  have hind : ProbabilityTheory.IndepFun (restrictTo I) (restrictTo I') pairConsistencyIndicator := by
    have : ProbabilityTheory.iIndepFun (fun n (ω : SampleDomain) => id (ω n)) pairConsistencyIndicator := by
      unfold pairConsistencyIndicator; exact ProbabilityTheory.iIndepFun_infinitePi fun _ => measurable_id
    exact this.indepFun_finset I I' hd fun n => measurable_pi_apply n
  have hpre {B : SampleDomain → Prop} {J : Finset CoordSlot} (hB : DependsOn B (J : Set CoordSlot)) :
      {ω | B ω} = restrictTo J ⁻¹' {x | B (extend2 J x)} := by
    ext ω; simp [apply_extend_restrict hB ω]
  simp only [prob, Measure.real, Set.ofPred_and, hpre h, hpre h']
  rw [hind.measure_inter_preimage_eq_mul _ _ (Set.toFinite _).measurableSet
    (Set.toFinite _).measurableSet, ENNReal.toReal_mul]

end Locality

end AuxiliaryTheory.PrimeCoordinates
