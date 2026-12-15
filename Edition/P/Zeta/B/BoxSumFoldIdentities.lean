/- Reading edition
Proves folded box sums stay in the centered fixed set, commute with box sums over
independent coordinates, collapse to zero or a single term, and that stacks reindex along
split equivalences.
-/

module
public import P.Zeta.S.StackedPushCompatibility
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting
import P.ZeroEstimates.I.IndependentBoxSumIdentities
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.NodeCombination
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem foldr_mem_centeredFixedSet2 {Γ ι : Type} (Z : SampleDomain → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ stabilizerSlice w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ stabilizerSlice w.A Z := by
  induction l with
  | nil => exact (tangent_realization_stabilizer_slice w.A Z).zero
  | cons i l ih => exact (tangent_realization_stabilizer_slice w.A Z).box _ (hu i) _ ih

theorem boxSum_foldr_comm2 {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, SampleDomain → Γ k} (hDataZ : mutuallyIndep Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ stabilizerSlice w.A (Z k)) :
    coneSum Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => coneSum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, MetricCone.box_zero]
  | cons i l ih =>
    show coneSum Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      coneSum Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => coneSum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((dist_sq_and_box_sum_of_mutually_indep w.A hDataZ (fun k => hu k i)
      fun k => foldr_mem_centeredFixedSet2 (Z k) l (u k) fun j => hu k j).2).symm

theorem foldr_eq_zero {ι : Type} (l : List ι) (f : ι → w.A.M.F) (h : ∀ c ∈ l, f c = 0) :
    (l.map f).foldr (· ⊞₂ ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    show f c ⊞₂ (l.map f).foldr (· ⊞₂ ·) 0 = 0
    rw [h c List.mem_cons_self, ih fun d hd => h d (List.mem_cons_of_mem _ hd), MetricCone.box_zero]

theorem foldr_eq_single {ι : Type} (l : List ι) (hl : l.Nodup) (f : ι → w.A.M.F) {b : ι} (hb : b ∈ l)
    (h0 : ∀ c ∈ l, c ≠ b → f c = 0) : (l.map f).foldr (· ⊞₂ ·) 0 = f b := by
  induction l with
  | nil => exact absurd hb List.not_mem_nil
  | cons c l ih =>
    show f c ⊞₂ (l.map f).foldr (· ⊞₂ ·) 0 = f b
    obtain ⟨hNotMem, hl'⟩ := List.nodup_cons.1 hl
    by_cases hcb : c = b
    · subst hcb
      rw [foldr_eq_zero l f fun d hd => h0 d (List.mem_cons_of_mem _ hd) fun e => hNotMem (e ▸ hd), MetricCone.box_zero]
    · have hbl : b ∈ l := by
        rcases List.mem_cons.1 hb with e | e
        · exact absurd e.symm hcb
        · exact e
      rw [h0 c List.mem_cons_self hcb, ih hl' hbl fun d hd => h0 d (List.mem_cons_of_mem _ hd), box_comm,
        MetricCone.box_zero]

theorem stack_split_reindex_approx {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q : Φ × Fin (r + 1) → ℕ}
    [∀ α, NeZero (q α)] (F : ∀ α : Φ × Fin (r + 1), StructuralData w (ZMod (q α))) :
    ControlledApprox (StructuralData.stack F) (comap2 (GradedFlag.splitByRowEquiv q) (TransferCertificate.uniform_fibers_equiv (GradedFlag.splitByRowEquiv q))
      (StructuralData.stack fun φ => StructuralData.stack fun β : Unit × Fin (r + 1) => F (φ, β.2))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨hIndepPart, hI⟩ := (nondegenerate_family_iff (E := fun α o => X o α)).1 hX
  have hmem : ∀ α, (F α).Y (fun o => X o α) ∈ stabilizerSlice w.A (fun o => X o α) := fun α =>
    ⟨(F α).fix _ (hIndepPart α), (F α).mean _ (hIndepPart α)⟩
  have h0 : ∀ α, (0 : w.A.M.F) ∈ stabilizerSlice w.A (fun o => X o α) := fun α =>
    (tangent_realization_stabilizer_slice w.A _).zero
  set x : ∀ α : Φ × Fin (r + 1), w.A.M.F := fun α => (F α).Y fun o => X o α with hx
  have hFilterSplit : ∀ (P : Φ × Fin (r + 1) → Prop) [DecidablePred P] α,
      (if P α then x α else 0) ∈ stabilizerSlice w.A (fun o => X o α) := by
    intro P _ α
    split_ifs
    · exact hmem α
    · exact h0 α
  have hA : coneSum Finset.univ x = coneSum Finset.univ fun φ : Φ =>
      coneSum Finset.univ fun α : Φ × Fin (r + 1) => if α.1 = φ then x α else 0 := by
    have e := boxSum_foldr_comm2 hI (Finset.univ : Finset Φ).toList
      (fun α φ => if α.1 = φ then x α else 0) fun α φ => hFilterSplit (fun β => β.1 = φ) α
    refine (Eq.trans ?_ e).trans rfl
    refine finsetBoxSum_congr fun α _ => ?_
    rw [foldr_eq_single _ (Finset.nodup_toList _) _ (Finset.mem_toList.2 (Finset.mem_univ α.1))
      fun c _ hc => if_neg fun e => hc e.symm, if_pos rfl]
  have hB : ∀ φ : Φ, (coneSum Finset.univ fun α : Φ × Fin (r + 1) => if α.1 = φ then x α else 0) =
      coneSum Finset.univ fun β : Unit × Fin (r + 1) => x (φ, β.2) := by
    intro φ
    have e := boxSum_foldr_comm2 hI (Finset.univ : Finset (Unit × Fin (r + 1))).toList
      (fun α β => if α = (φ, β.2) then x α else 0) fun α β => hFilterSplit (fun γ => γ = (φ, β.2)) α
    refine (Eq.trans ?_ e).trans ?_
    · refine finsetBoxSum_congr fun α _ => ?_
      by_cases hα : α.1 = φ
      · rw [if_pos hα, foldr_eq_single _ (Finset.nodup_toList _) _
          (Finset.mem_toList.2 (Finset.mem_univ ((), α.2))) fun c _ hc => if_neg fun e => hc ?_]
        · split_ifs with h
          · rfl
          · exact (h (Prod.ext_iff.2 ⟨hα, rfl⟩)).elim
        · exact Prod.ext (Subsingleton.elim _ _) (by rw [e])
      · rw [if_neg hα, foldr_eq_zero _ _ fun c _ => if_neg fun e => hα (by rw [e])]
    · show ((Finset.univ : Finset (Unit × Fin (r + 1))).toList.map _).foldr (· ⊞₂ ·) 0 =
        ((Finset.univ : Finset (Unit × Fin (r + 1))).toList.map _).foldr (· ⊞₂ ·) 0
      congr 2
      funext β
      exact (foldr_eq_single _ (Finset.nodup_toList _) (fun k => if k = (φ, β.2) then x k else 0)
        (Finset.mem_toList.2 (Finset.mem_univ (φ, β.2))) fun c _ hc => if_neg hc).trans (if_pos rfl)
  show coneSum Finset.univ x = coneSum Finset.univ fun φ : Φ => coneSum Finset.univ fun β : Unit × Fin (r + 1) =>
    (F (φ, β.2)).Y fun o => X o (φ, β.2)
  rw [hA]
  exact finsetBoxSum_congr fun φ _ => hB φ

end ZetaTheory.Full2.NodeCombination
