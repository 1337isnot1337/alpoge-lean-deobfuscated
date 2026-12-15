/- Reading edition
Bounds how quotient values change when selected setoids are refined by a common setoid,
giving an upper bound in general and a matching lower bound under invariant, transitive
group actions.
-/

module

public import P.Auxiliary.F.FiberSumTensorsAndSetoidRefinementPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Measure2
open Flat (halfSupportIntegral)
variable {Ω P : Type} [Fintype Ω] [Fintype P] [DecidableEq P] (G : Flat) (w : Ω → ℚ)
  (y : P → EuclideanPlane) {κ : P → Setoid Ω} {σ : Setoid Ω}

omit [Fintype Ω] in
private theorem quotient_mk_out_of_le {s : Setoid Ω} (h : s ≤ σ) (x : Ω) :
    Quotient.mk σ (Quotient.mk s x).out = Quotient.mk σ x :=
  Quotient.sound (h (Quotient.mk_out x))

open Classical in
private theorem copy_quotient_tensor_eq_sum {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P)
    (z : ∀ p, Quotient (κ p) × Quotient σ) :
    copyColorToTag S q (fun _ a => Quotient.mk σ a.out) (fiberSumTensor w fun p => Quotient.mk (κ p)) z =
      ∑ x, if ∀ p, (z p).1 = Quotient.mk (κ p) x ∧ (p = q → (z p).2 = Quotient.mk σ x)
        then w x else 0 := by
  obtain ⟨o, ho⟩ := hS
  simp only [copyColorToTag, fiberSumTensor]
  split_ifs with hA
  · refine sum_congr rfl fun x _ => ite_eq_of_iff ⟨fun hx p => ⟨hx p, fun hp => ?_⟩, fun hx p => (hx p).1⟩
    subst hp
    rw [← hA o ho, hx o, quotient_mk_out_of_le (h o ho)]
  · refine (sum_eq_zero fun x _ => ite_eq_right fun hx => hA fun u hu => ?_).symm
    rw [(hx u).1, quotient_mk_out_of_le (h u hu), (hx q).2 rfl]

omit [Fintype P] in
theorem g_eq_volume {S : Finset P} (hS : S.Nonempty) : (G.g fun v : S => y v) = imageHalfSupportIntegral y S := by
  haveI := hS.to_subtype
  exact (G.g_eq_half_support_integral _).trans (half_support_restrict_eq_volume y S)

omit [Fintype Ω] [Fintype P] in
private theorem refine_on_le_of_outside_le {N : Finset P} {u : P} (h : u ∉ N → κ u ≤ σ) :
    refineOn κ N σ u ≤ σ := by
  by_cases hN : u ∈ N
  · rw [refine_on_of_mem κ σ hN]; exact inf_le_right
  · rw [refine_on_of_not_mem κ σ hN]; exact h hN

private theorem refine_singleton_value_le {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (q : P) :
    quotientValue G w y (refineOn κ {q} σ) ≤ quotientValue G w y κ + (imageHalfSupportIntegral y (insert q S) - imageHalfSupportIntegral y S) * logQuotientCard σ := by
  classical
  have key := TensorValuation.val_colorConstraint_le G.toTensorValuation (fiberSumTensor w fun p => Quotient.mk (κ p)) y S hS
    (fun p (a : Quotient (κ p)) => Quotient.mk σ a.out) (fun x hx u hu v hWitness => by
      obtain ⟨x₀, hx₀⟩ := exists_preimage_of_fiber_sum_ne_zero hx
      simp only [hx₀, quotient_mk_out_of_le (h u hu), quotient_mk_out_of_le (h v hWitness)]) q
  rw [g_eq_volume G y (insert_nonempty q S), g_eq_volume G y hS, Fintype.card_eq_nat_card] at key
  refine (G.upper_companion (RatRestricts.sub' (fun p a => (Quotient.mk (κ p) a.out, Quotient.mk σ a.out))
    fun z => ?_) y).trans key
  refine Eq.trans ?_ (copy_quotient_tensor_eq_sum w hS h q _).symm
  refine sum_congr rfl fun x _ => ite_eq_of_iff (forall_congr' fun p => ?_)
  rw [Quotient.eq_mk_iff_out, Quotient.eq, Quotient.eq]
  generalize (z p).out = a
  by_cases hp : p = q
  · subst hp
    rw [refine_on_of_mem κ σ (mem_singleton_self p)]
    exact Setoid.inf_iff_and.trans (by simp)
  · rw [refine_on_of_not_mem κ σ (by simpa using hp)]
    exact (and_iff_left fun hq => (hp hq).elim).symm

theorem refine_value_le {S : Finset P} (hS : S.Nonempty) (h : ∀ u ∈ S, κ u ≤ σ) (N : Finset P) :
    quotientValue G w y (refineOn κ N σ) ≤ quotientValue G w y κ + (imageHalfSupportIntegral y (N ∪ S) - imageHalfSupportIntegral y S) * logQuotientCard σ := by
  induction N using Finset.induction_on with
  | empty => simp [refine_on_empty]
  | insert q N hq ih =>
    have step := refine_singleton_value_le G w y (κ := refineOn κ N σ) (hS.mono subset_union_right)
      (fun u hu => refine_on_le_of_outside_le fun hN => h u ((mem_union.1 hu).resolve_left hN)) q
    rw [← refine_on_insert, ← insert_union] at step
    linarith

variable {Γ : Type} [Group Γ] [MulAction Γ Ω]

def IsInvariant2 (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ (g : Γ) x x', s x x' → s (g • x) (g • x')

def IsTransitiveMod (Γ : Type) [Group Γ] [MulAction Γ Ω] (s : Setoid Ω) : Prop :=
  ∀ x x', ∃ g : Γ, s (g • x) x'

omit [Fintype Ω] in
theorem invariant_top : IsInvariant2 Γ (⊤ : Setoid Ω) := fun _ _ _ _ => trivial

omit [Fintype Ω] [Fintype P] in
theorem IsInvariant2.refineOn (h : ∀ p, IsInvariant2 Γ (κ p)) (hσ : IsInvariant2 Γ σ) (N : Finset P) (p : P) :
    IsInvariant2 Γ (refineOn κ N σ p) := by
  unfold Measure2.refineOn
  split_ifs
  · exact fun g x x' hx => Setoid.inf_iff_and.2
      ⟨h p g x x' (Setoid.inf_iff_and.1 hx).1, hσ g x x' (Setoid.inf_iff_and.1 hx).2⟩
  · exact h p

omit [Fintype Ω] in
theorem IsTransitiveMod.mono {s s' : Setoid Ω} (h : IsTransitiveMod Γ s) (hs : s ≤ s') : IsTransitiveMod Γ s' :=
  fun x x' => let ⟨g, hg⟩ := h x x'; ⟨g, hs hg⟩

@[reducible] def IsInvariant2.quotientAction {s : Setoid Ω} (h : IsInvariant2 Γ s) : MulAction Γ (Quotient s) where
  smul g := Quotient.map (g • ·) (h g)
  one_smul a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (one_smul Γ x)
  mul_smul g g' a := Quotient.inductionOn a fun x => congrArg (Quotient.mk s) (mul_smul g g' x)

def IsInvariant2.perm_matrix {s : Setoid Ω} (h : IsInvariant2 Γ s) : Γ →* Equiv.Perm (Quotient s) :=
  letI := h.quotientAction
  MulAction.toPermHom Γ (Quotient s)

omit [Fintype Ω] in
theorem IsInvariant2.perm_apply_mk {s : Setoid Ω} (h : IsInvariant2 Γ s) (g : Γ) (x : Ω) :
    h.perm_matrix g (Quotient.mk s x) = Quotient.mk s (g • x) := rfl

variable {w}

private theorem le_refine_singleton_value (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hκ : ∀ p, IsInvariant2 Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : IsInvariant2 Γ σ)
    (hσ' : IsTransitiveMod Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (q : P) :
    quotientValue G w y κ + (imageHalfSupportIntegral y (insert q S) - imageHalfSupportIntegral y S) * logQuotientCard σ ≤ quotientValue G w y (refineOn κ {q} σ) := by
  classical
  letI := hσ.quotientAction
  haveI : MulAction.IsPretransitive Γ (Quotient σ) :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun x x' =>
      let ⟨g, hg⟩ := hσ' x x'; ⟨g, Quotient.sound hg⟩⟩
  have hg := equivariant_coordinate_value_gain G (fun p => (hκ p).perm_matrix) (fiberSumTensor w fun p => Quotient.mk (κ p))
    (fiber_sum_ne_zero_of_injective h0 fun x x' hx => hsep x x' fun p => Quotient.exact (hx p)) (fun g x => by
    unfold fiberSumTensor
    rw [← Equiv.sum_comp (MulAction.toPerm g)]
    refine sum_congr rfl fun x' _ => ?_
    simp only [MulAction.toPerm_apply, hw, ← IsInvariant2.perm_apply_mk (hκ _), EmbeddingLike.apply_eq_iff_eq]
    exact ite_eq_of_iff Iff.rfl) S (fun v hWitness x a => by
    rw [Function.update_eq_self_iff.2 (Quotient.inductionOn₂ (motive := (· = ·)) a (x v) fun b c =>
      Quotient.sound (Setoid.eq_top_iff.1 (hS v hWitness) b c))]) hu
    (fun p (a : Quotient (κ p)) => Quotient.mk σ a.out) (fun g x => Quotient.inductionOn x fun b =>
      (quotient_mk_out_of_le h (g • b)).trans (congrArg (g • ·) (quotient_mk_out_of_le h b)).symm) y q
  rw [half_support_restrict_eq_volume, half_support_restrict_eq_volume, Fintype.card_eq_nat_card] at hg
  refine hg.trans (G.upper_companion (rat_restricts_of_fiber_relations w _ (fun p (z : Quotient (κ p) × Quotient σ) x =>
    z.1 = Quotient.mk (κ p) x ∧ (p = q → z.2 = Quotient.mk σ x)) (fun p z x x' e hz => ?_)
    fun z => (copy_quotient_tensor_eq_sum w (singleton_nonempty u)
      (fun v hWitness => by rw [mem_singleton.1 hWitness]; exact h) q z).trans
        (sum_congr rfl fun _ _ => ite_eq_of_iff Iff.rfl)) y)
  have hl := Quotient.exact e
  refine ⟨hz.1.trans (Quotient.sound (refine_on_le κ {q} σ p hl)), fun hp => (hz.2 hp).trans ?_⟩
  rw [refine_on_of_mem κ σ (mem_singleton.2 hp)] at hl
  exact Quotient.sound (Setoid.inf_iff_and.1 hl).2

theorem le_refine_value (hw : ∀ (g : Γ) x, w (g • x) = w x) (h0 : w ≠ 0)
    (hκ : ∀ p, IsInvariant2 Γ (κ p)) (hsep : ∀ x x', (∀ p, κ p x x') → x = x') (hσ : IsInvariant2 Γ σ)
    (hσ' : IsTransitiveMod Γ σ) {S : Finset P} (hS : ∀ p ∉ S, κ p = ⊤) {u : P} (hu : u ∈ S) (h : κ u ≤ σ)
    (N : Finset P) :
    quotientValue G w y κ + (imageHalfSupportIntegral y (N ∪ S) - imageHalfSupportIntegral y S) * logQuotientCard σ ≤ quotientValue G w y (refineOn κ N σ) := by
  induction N using Finset.induction_on with
  | empty => simp [refine_on_empty]
  | insert q N hq ih =>
    have step := le_refine_singleton_value G y hw h0 (IsInvariant2.refineOn hκ hσ N) (fun x x' hx =>
      hsep x x' fun p => refine_on_le κ N σ p (hx p)) hσ hσ' (S := N ∪ S) (fun p hp => by
        rw [mem_union, not_or] at hp; rw [refine_on_of_not_mem κ σ hp.1, hS p hp.2])
      (mem_union_right N hu) (refine_on_le_of_outside_le fun _ => h) q
    rw [← refine_on_insert, ← insert_union] at step
    linarith

end AuxiliaryTheory.PlanarValuation.Measure2
