/- Reading edition
Characterizes uniformity of pairs and finite families through independence, proves
preservation under balanced maps and renaming, and derives mutual independence from
pairwise disjoint supports.
-/

module

public import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

@[expose] public section

open MeasureTheory

namespace AuxiliaryTheory.PrimeCoordinates

variable {Γ Δ Θ : Type}

theorem coordinate_restriction_nondegenerate (I : Finset CoordSlot) : Uniform2 (restrictTo I) := ⟨Locality.loc_restrict I, fun c => by
  rw [← Locality.map_restrict_singleton I c, MeasureTheory.map_measureReal_apply
    (Locality.measurable_restrict I) (measurableSet_singleton c)]; rfl⟩

theorem Uniform2.rename2 [Fintype Γ] {E : SampleDomain → Γ} (h : Uniform2 E) (g : RenamingGroup) : Uniform2 (rename2 g E) :=
  ⟨Loc.rename2 h.1 g, fun c => h.2 c ▸ prob_rename g (Loc.comp h.1 (· = c))⟩

theorem Uniform2.comp [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} (h : Uniform2 E) {f : Γ → Δ} (hf : isBalancedMap f) :
    Uniform2 (f ∘ E) := by
  classical
  refine ⟨Loc.comp h.1 f, fun c => ?_⟩
  have hc : (Nat.card {a // f a = c} : ℝ) * Fintype.card Δ = Fintype.card Γ := mod_cast hf c
  have : Nonempty Γ := ⟨E (Classical.arbitrary SampleDomain)⟩; have : Nonempty Δ := ⟨c⟩
  rw [Function.comp_def, Locality.prob_pred_eq_sum h.1 (f · = c) (s := .univ) (by simp)]
  simp [h.2, Nat.card_eq_fintype_card, Fintype.card_subtype] at hc ⊢
  field_simp; linarith

theorem uniform_fibers_equiv [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : isBalancedMap e := fun c => by
  simp [Nat.card_eq_fintype_card, Fintype.card_congr e, ← e.eq_symm_apply]

theorem uniform_fibers_surjective_add_hom [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : isBalancedMap f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := .univ) (t := .univ) (by simp),
    Finset.sum_congr rfl fun d _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf d) (hf c)]
  simp [mul_comm]

namespace Locality

theorem nondegenerate_comp_equiv [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} (h : Uniform2 E) (e : Γ ≃ Δ) :
    Uniform2 fun ω => e (E ω) := Uniform2.comp h (uniform_fibers_equiv e)

theorem prob_and_eq_mul_of_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    prob (fun ω => P (Z ω) ∧ Q (Z' ω)) = prob (fun ω => P (Z ω)) * prob fun ω => Q (Z' ω) := by
  classical
  obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := And.intro (exists_finset_range h.1) (exists_finset_range h.2.1)
  change (prob fun ω => P (pair2 Z Z' ω).1 ∧ Q (pair2 Z Z' ω).2) = _
  rw [prob_pred_eq_sum (Loc.pair2 h.1 h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t)
    (fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩), prob_pred_eq_sum h.1 P hs, prob_pred_eq_sum h.2.1 Q ht,
    Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_congr (by ext; simp [and_and_and_comm]) fun x _ => ?_
  rw [← h.2.2]; exact prob_congr fun ω => Prod.ext_iff

theorem factors_through_self (Z : SampleDomain → Γ) : determinedBy Z Z := fun _ _ h => h

theorem fst_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z (pair2 Z Z') :=
  fun _ _ h => congrArg Prod.fst h

theorem snd_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z' (pair2 Z Z') :=
  fun _ _ h => congrArg Prod.snd h

theorem nondegenerate_fst_of_pair [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} {E' : SampleDomain → Δ} (h : Uniform2 (pair2 E E')) :
    Uniform2 E := Uniform2.comp h (f := Prod.fst) fun c => by
  rw [Nat.card_congr (⟨fun a => a.1.2, fun d => ⟨(c, d), rfl⟩, by rintro ⟨⟨_, _⟩, rfl⟩; rfl,
    fun _ => rfl⟩ : {a : Γ × Δ // a.1 = c} ≃ Δ), Nat.card_eq_fintype_card, Fintype.card_prod,
    mul_comm]

theorem nondegenerate_snd_of_pair [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} {E' : SampleDomain → Δ} (h : Uniform2 (pair2 E E')) :
    Uniform2 E' := nondegenerate_fst_of_pair (E' := E) (nondegenerate_comp_equiv h (Equiv.prodComm Γ Δ))

end Locality

theorem nondegenerate_pair_iff [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} {E' : SampleDomain → Δ} :
    Uniform2 (pair2 E E') ↔ Uniform2 E ∧ Uniform2 E' ∧ Indep E E' := by
  have hcard : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  have hDetEventually (c : Γ) (z : Δ) : (prob fun ω => pair2 E E' ω = (c, z)) =
      prob fun ω => E ω = c ∧ E' ω = z := Locality.prob_congr fun _ => Prod.ext_iff
  refine ⟨fun h => ?_, fun ⟨h₁, h₂, _, _, hind⟩ => ⟨Loc.pair2 h₁.1 h₂.1, fun a => ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := And.intro (Locality.nondegenerate_fst_of_pair h) (Locality.nondegenerate_snd_of_pair h)
    exact ⟨h₁, h₂, h₁.1, h₂.1, fun c z => by rw [← hDetEventually, h.2 (c, z), h₁.2 c, h₂.2 z, hcard]⟩
  · rw [hDetEventually, hind a.1 a.2, h₁.2, h₂.2, hcard]

theorem nondegenerate_family_iff {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, SampleDomain → Γ α} : Uniform2 (fun ω α => E α ω) ↔ (∀ α, Uniform2 (E α)) ∧ mutuallyIndep E := by
  have hDetEventually (c : (α : σ) → Γ α) : (prob fun ω => (fun α => E α ω) = c) =
      prob fun ω => ∀ α, E α ω = c α := Locality.prob_congr fun _ => funext_iff
  have hcard : (1 : ℝ) / Fintype.card ((α : σ) → Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by
    rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
  refine ⟨fun h => ?_, fun ⟨hE, _, hind⟩ => ⟨Loc.stack fun α => (hE α).1, fun c => ?_⟩⟩
  · have hE : ∀ α, Uniform2 (E α) := fun α =>
      Locality.nondegenerate_fst_of_pair (E' := fun ω (j : {j // j ≠ α}) => E j ω)
        (Locality.nondegenerate_comp_equiv h (Equiv.piSplitAt α Γ))
    refine ⟨hE, fun α => (hE α).1, fun c => ?_⟩
    rw [← hDetEventually, h.2 c, hcard]
    exact Finset.prod_congr rfl fun α _ => ((hE α).2 (c α)).symm
  · rw [hDetEventually, hind c, hcard]
    exact Finset.prod_congr rfl fun α _ => (hE α).2 (c α)

theorem Indep.symm {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [Locality.prob_congr fun _ => and_comm, h.2.2 c z, mul_comm]⟩

theorem Indep.rename2 {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') (g : RenamingGroup) :
    Indep (rename2 g Z) (rename2 g Z') :=
  ⟨Loc.rename2 h.1 g, Loc.rename2 h.2.1 g, fun c z => (prob_rename g (Loc.comp (Loc.pair2 h.1 h.2.1) fun a =>
    a.1 = c ∧ a.2 = z)).trans ((h.2.2 c z).trans (congrArg₂ (· * ·)
      (prob_rename g (Loc.comp h.1 (· = c))).symm (prob_rename g (Loc.comp h.2.1 (· = z))).symm))⟩

theorem Indep.mono {Γ' Δ' : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {Y : SampleDomain → Γ'} {Y' : SampleDomain → Δ'}
    (h : Indep Z Z') (hY : determinedBy Y Z) (hY' : determinedBy Y' Z') : Indep Y Y' := by
  refine ⟨Loc.of_determined h.1 hY, Loc.of_determined h.2.1 hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := Locality.exists_pred_of_determined (A := (Y · = c)) fun ω ω' hω =>
    congrArg (· = c) (hY ω ω' hω)
  obtain ⟨Q, hQ⟩ := Locality.exists_pred_of_determined (A := (Y' · = z)) fun ω ω' hω =>
    congrArg (· = z) (hY' ω ω' hω)
  rw [hP, hQ, ← Locality.prob_and_eq_mul_of_indep h P Q]
  exact Locality.prob_congr fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem indep_of_disjoint_supports {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {I I' : Finset CoordSlot}
    (h : DependsOn Z (I : Set CoordSlot)) (h' : DependsOn Z' (I' : Set CoordSlot)) (hd : Disjoint I I') :
    Indep Z Z' := ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => Locality.prob_and_of_disjoint
    (Locality.dependsOn_of_determined h (Locality.determined_comp Z (· = c)))
    (Locality.dependsOn_of_determined h' (Locality.determined_comp Z' (· = z))) hd⟩

theorem Indep.box_assoc2 {Z₁ : SampleDomain → Γ} {Z₂ : SampleDomain → Δ} {Z₃ : SampleDomain → Θ} (h : Indep Z₁ (pair2 Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep (pair2 Z₁ Z₂) Z₃ ∧ Indep Z₂ (pair2 Z₁ Z₃) := by
  have e₁ := fun a b c => h.2.2 a (b, c)
  have e₂ := (Indep.mono h (Locality.factors_through_self Z₁) (Locality.fst_factors_through_pair Z₂ Z₃)).2.2
  have e₃ := (Indep.mono h (Locality.factors_through_self Z₁) (Locality.snd_factors_through_pair Z₂ Z₃)).2.2
  simp only [pair2, Prod.mk.injEq] at e₁ e₂ e₃
  refine ⟨⟨Loc.pair2 h.1 h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩,
    ⟨h'.1, Loc.pair2 h.1 h'.2.1, fun b ⟨a, c⟩ => ?_⟩⟩ <;>
    simp only [pair2, Prod.mk.injEq]
  · rw [e₂, mul_assoc, ← h'.2.2 b c, ← e₁]; exact Locality.prob_congr fun _ => and_assoc
  · rw [e₃, mul_left_comm, ← h'.2.2 b c, ← e₁]
    exact Locality.prob_congr fun _ => and_left_comm

theorem Indep.shearMatrix [Fintype Γ] {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : Uniform2 (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have hF : Loc fun ω => e (Z ω) (E ω) := Loc.comp (Loc.pair2 hE.1 h.2.1) fun p => e p.2 p.1
  have meet : ∀ c z, (prob fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) =
      1 / Fintype.card Γ * prob fun ω => Z ω = z := fun c z => by
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact Locality.prob_congr fun ω => and_congr_left fun hz => by
      rw [hz, Equiv.eq_symm_apply]
  obtain ⟨s, hs⟩ := Locality.exists_finset_range h.2.1
  have hUniform : ∀ c, (prob fun ω => e (Z ω) (E ω) = c) = 1 / Fintype.card Γ := fun c => by
    rw [← Locality.sum_prob_eq_and_eq_prob (A := fun ω => e (Z ω) (E ω) = c) h.2.1 (Loc.comp hF (· = c))
      fun ω _ => hs ω, Finset.sum_congr rfl fun z _ => (Locality.prob_congr fun _ =>
        and_comm).trans (meet c z), ← Finset.mul_sum, Locality.sum_projections_eq_self h.2.1 hs, mul_one]
  exact ⟨⟨hF, hUniform⟩, hF, h.2.1, fun c z => by rw [meet c z, hUniform]⟩

namespace Locality

private theorem prob_forall_of_disjoint_supports {σ : Type} {A : σ → SampleDomain → Prop} {I : σ → Finset CoordSlot}
    (h : ∀ α, DependsOn (A α) (I α : Set CoordSlot)) (hd : Pairwise fun α β => Disjoint (I α) (I β))
    (s : Finset σ) : prob (fun ω => ∀ α ∈ s, A α ω) = ∏ α ∈ s, prob (A α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using prob_eq_one (A := fun _ => True) fun _ => trivial
  | insert a s ha ih =>
    have hs : DependsOn (fun ω => ∀ α ∈ s, A α ω) ((s.biUnion I : Finset CoordSlot) : Set CoordSlot) :=
      fun x y hxy => propext (forall₂_congr fun α hα => Iff.of_eq ((h α) fun i hi =>
        hxy i (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨α, hα, hi⟩))))
    rw [Finset.prod_insert ha, ← ih, ← prob_and_of_disjoint (h a) hs
      ((Finset.disjoint_biUnion_right _ _ _).2 fun b hb => hd fun e => ha (e ▸ hb))]
    exact prob_congr fun ω => by simp

theorem joint_indep_of_disjoint_supports {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α}
    {I : σ → Finset CoordSlot} (h : ∀ α, DependsOn (Z α) (I α : Set CoordSlot))
    (hd : Pairwise fun α β => Disjoint (I α) (I β)) : mutuallyIndep Z :=
  ⟨fun α => ⟨I α, h α⟩, fun c => (prob_congr fun _ => by simp).trans (prob_forall_of_disjoint_supports
    (A := fun α ω => Z α ω = c α) (fun α => dependsOn_of_determined (h α) (determined_comp (Z α) (· = c α)))
    hd _)⟩

theorem same_law_of_action {Z : SampleDomain → Γ} (h : Loc Z) (g : RenamingGroup) : ApproxEqualJointLaws (rename2 g Z) Z :=
  fun c => prob_rename g (Loc.comp h (· = c))

theorem same_law_of_nondegenerate [Fintype Γ] {E E' : SampleDomain → Γ} (h : Uniform2 E) (h' : Uniform2 E') :
    ApproxEqualJointLaws E E' := fun c => (h.2 c).trans (h'.2 c).symm

theorem same_law_pair_of_indep {Z Y : SampleDomain → Γ} {Z' Y' : SampleDomain → Δ} (h : Indep Z Z') (h' : Indep Y Y')
    (l : ApproxEqualJointLaws Z Y) (l' : ApproxEqualJointLaws Z' Y') : ApproxEqualJointLaws (pair2 Z Z') (pair2 Y Y') := fun ⟨a, b⟩ => by
  simp only [pair2, Prod.mk.injEq]; rw [h.2.2 a b, h'.2.2 a b, l a, l' b]

end Locality

end AuxiliaryTheory.PrimeCoordinates
