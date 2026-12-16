/- Reading edition
Proves coneSum identities under HasCommonFlatCone and defines PolarFixedPair. Under
W.IsDense, mutually independent polar-fixed families share a flat subcone, and
PolarFixedPair families keep InFixedPolar with additive pairing2 and termwise box sums.
-/

module

public import P.PrimeCoordinates.A.ApproximateShiftOrderAndStabilizerProjection

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
namespace MixedLift

section Flat
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ τ : Type} {s t : Finset σ} {u v : σ → X}

def HasCommonFlatCone (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, FlatSubcone 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem finsetBoxSum_empty (u : σ → X) : coneSum ∅ u = 0 := by simp [coneSum]
theorem finsetBoxSum_singleton (a : σ) (u : σ → X) : coneSum {a} u = u a := by simp [coneSum]
theorem finsetBoxSum_congr (h : ∀ i ∈ s, u i = v i) : coneSum s u = coneSum s v := by
  rw [coneSum, coneSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem HasCommonFlatCone.mono (h : HasCommonFlatCone s u) (ht : t ⊆ s) : HasCommonFlatCone t u := h.imp fun _ h => ⟨h.1, fun i hi => h.2 i (ht hi)⟩
theorem HasCommonFlatCone.insert2 [DecidableEq σ] {a : σ} (h : HasCommonFlatCone (insert a s) u) (ha : a ∉ s) :
    coneSum (insert a s) u = u a ⊞₂ coneSum s u := h.elim fun _ h => finset_box_sum_insert_of_flat h.1 ha h.2
theorem HasCommonFlatCone.erase [DecidableEq σ] {a : σ} (h : HasCommonFlatCone s u) (ha : a ∈ s) :
    coneSum s u = u a ⊞₂ coneSum (s.erase a) u := by
  rw [← HasCommonFlatCone.insert2 (by rwa [Finset.insert_erase ha]) (Finset.notMem_erase a s), Finset.insert_erase ha]
theorem HasCommonFlatCone.eq_box_pair_erase [DecidableEq σ] {a b : σ} (h : HasCommonFlatCone s u) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    coneSum s u = (u a ⊞₂ u b) ⊞₂ coneSum ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (Finset.erase_subset a s)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨𝒦, flat, mem⟩ := h
  exact (flat.box_assoc2 (mem a ha) (mem b hb) (IsBoxCone.coneSum ⟨flat.zero, flat.smul, flat.box⟩ fun i hi =>
    mem i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm
theorem HasCommonFlatCone.map {s : Finset τ} (e : τ ↪ σ) (h : HasCommonFlatCone (s.map e) u) : coneSum (s.map e) u = coneSum s (u ∘ e) := by
  classical
  obtain ⟨𝒦, flat, mem⟩ := h
  induction s using Finset.induction_on with
  | empty => rw [Finset.map_empty, finsetBoxSum_empty, finsetBoxSum_empty]
  | insert a s ha ih =>
    rw [Finset.map_insert] at mem ⊢
    rw [finset_box_sum_insert_of_flat flat (by simpa using ha) mem, ih fun i hi => mem i (Finset.mem_insert_of_mem hi),
      finset_box_sum_insert_of_flat (u := u ∘ e) flat ha fun i hi => mem (e i) (by simpa using hi), Function.comp_apply]
theorem HasCommonFlatCone.coe (h : HasCommonFlatCone s u) : coneSum s u = coneSum Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (Function.Embedding.subtype _) = s := Finset.attach_map_val
  conv_lhs => rw [← e]
  exact HasCommonFlatCone.map _ (e.symm ▸ h)
theorem finsetBoxSum_eq_single [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) : coneSum s (fun i => if i = a then y else 0) = y := by
  have zero : ∀ l : List σ, a ∉ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = 0 := fun l hl => by
    induction l with
    | nil => rfl
    | cons b l ih =>
      rw [List.map_cons, List.foldr_cons, ite_eq_right fun e : b = a => hl (e ▸ List.mem_cons_self), zero_box,
        ih fun h => hl (List.mem_cons_of_mem b h)]
  have one : ∀ l : List σ, l.Nodup → a ∈ l → (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = y := by
    intro l hl ha
    induction l with
    | nil => simp at ha
    | cons b l ih =>
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      rcases eq_or_ne b a with rfl | hNe
      · rw [List.map_cons, List.foldr_cons, zero l hb, box_zero, ite_eq_left rfl]
      · rw [List.map_cons, List.foldr_cons, ite_eq_right hNe, zero_box, ih hl (by simpa [hNe.symm] using ha)]
  exact one _ s.nodup_toList (Finset.mem_toList.2 ha)
end Flat

variable {K : Type} [Field K] {W : EquivariantModel K} {σ Γ : Type} {Z : σ → SampleDomain → Γ} {s : Finset σ} {x x' : σ → W.M.F}

theorem zero_inFixedPolar : InFixedPolar (0 : W.M.F) := fun p _ => (inner_zero_left2 p).le
structure PolarFixedPair (E : SampleDomain → Γ) (x x' : W.M.F) : Prop where
  inFixedPolar : InFixedPolar x
  polarRight : InFixedPolar x'
  box : InFixedPolar (x ⊞₂ x')
  fix : Invariant2 E x
  fix' : Invariant2 E x'
theorem PolarFixedPair.symm {E : SampleDomain → Γ} {x x' : W.M.F} (h : PolarFixedPair E x x') : PolarFixedPair E x' x :=
  ⟨h.polarRight, h.inFixedPolar, box_comm x x' ▸ h.box, h.fix', h.fix⟩
theorem polarFixedPair_zero {E : SampleDomain → Γ} {x : W.M.F} (h : InFixedPolar x) (hx : Invariant2 E x) : PolarFixedPair E x 0 :=
  ⟨h, zero_inFixedPolar, by rwa [box_zero], hx, (stabilizer_fixed_closed_subcone E).1.zero⟩
theorem polarFixedPair_self {E : SampleDomain → Γ} {x : W.M.F} (h : InFixedPolar x) (hx : Invariant2 E x) : PolarFixedPair E x x :=
  ⟨h, h, by simpa [← smul_box_smul_same] using h.smul (1 + 1), hx, hx⟩

variable [W.IsDense]
theorem hasCommonFlatCone_of_indep (hIndepZ : mutuallyIndep fun i : s => Z i) (hx : ∀ i ∈ s, InFixedPolar (x i) ∧ Invariant2 (Z i) (x i)) : HasCommonFlatCone s x :=
  let ⟨𝒦, flat, mem, _⟩ := exists_flatSubcone_of_indep hIndepZ (x := fun i : s => x i) fun i => hx i i.2
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩

theorem finsetBoxSum_polarFixed_of_indep (hIndepZ : mutuallyIndep fun i : s => Z i) (hx : ∀ i ∈ s, PolarFixedPair (Z i) (x i) (x' i)) :
    InFixedPolar (coneSum s x) ∧ pairing2 (coneSum s x) (coneSum s x') = ∑ i ∈ s, pairing2 (x i) (x' i) ∧
      coneSum s x ⊞₂ coneSum s x' = coneSum s fun i => x i ⊞₂ x' i := by
  have loc : Loc fun ω (i : s) => Z i ω := Loc.stack hIndepZ.1
  obtain ⟨E, -, ind⟩ := exists_uniform_indep Unit loc
  have flat := fun i : s => flat_subcone_two_generators (x i) (x' i)
  have mem : ∀ i : s, ∀ y ∈ {y | ∃ a b : ℝ≥0, y = a • x i ⊞₂ b • x' i}, InFixedPolar y ∧ Invariant2 (Z i) y := by
    rintro i _ ⟨a, b, rfl⟩
    obtain ⟨n, n', n'', f, f'⟩ := hx i i.2
    exact ⟨polar_weighted_box n n' n'' (fun p hp => ⟨n.gram_eq_zero_of_finite_support (f.finitely_supported (hIndepZ.1 i)) hp, n'.gram_eq_zero_of_finite_support (f'.finitely_supported (hIndepZ.1 i)) hp⟩) a b,
      (stabilizer_fixed_closed_subcone _).1.box _ ((stabilizer_fixed_closed_subcone _).1.smul a _ f) _ ((stabilizer_fixed_closed_subcone _).1.smul b _ f')⟩
  obtain ⟨h₁, -, h₂, h₃⟩ := indep_sum_with_extra_factor hIndepZ ind.symm (fun i => ⟨(flat i).zero, (flat i).smul, (flat i).box⟩) mem
    (x := fun i => x i) (x' := fun i => x' i) (fun i => ⟨1, 0, by simp⟩) (fun i => ⟨0, 1, by simp⟩)
    (stabilizer_fixed_closed_subcone E).1.zero (stabilizer_fixed_closed_subcone E).1.zero
  rw [(hasCommonFlatCone_of_indep hIndepZ fun i hi => ⟨(hx i hi).inFixedPolar, (hx i hi).fix⟩).coe,
    (hasCommonFlatCone_of_indep hIndepZ fun i hi => ⟨(hx i hi).polarRight, (hx i hi).fix'⟩).coe,
    (hasCommonFlatCone_of_indep hIndepZ (x := fun i => x i ⊞₂ x' i) fun i hi =>
      ⟨(hx i hi).box, (stabilizer_fixed_closed_subcone _).1.box _ (hx i hi).fix _ (hx i hi).fix'⟩).coe, ← Finset.sum_coe_sort]
  exact ⟨h₁, by simpa using h₂, h₃⟩

theorem finsetBoxSum_box_single_of_indep [DecidableEq σ] (hIndepZ : mutuallyIndep fun i : s => Z i) (hx : ∀ i ∈ s, InFixedPolar (x i) ∧ Invariant2 (Z i) (x i))
    {a : σ} (ha : a ∈ s) {y : W.M.F} (hy : PolarFixedPair (Z a) (x a) y) : pairing2 (coneSum s x) y = pairing2 (x a) y ∧
      coneSum s x ⊞₂ y = coneSum s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, h₁, h₂⟩ := finsetBoxSum_polarFixed_of_indep hIndepZ (x := x) (x' := fun i => if i = a then y else 0) fun i hi => by
    split_ifs with e
    exacts [e ▸ hy, polarFixedPair_zero (hx i hi).1 (hx i hi).2]
  rw [finsetBoxSum_eq_single ha] at h₁ h₂
  refine ⟨h₁.trans ?_, h₂.trans (finsetBoxSum_congr fun i _ => ?_)⟩
  · rw [Finset.sum_eq_single_of_mem a ha fun i _ hi => by rw [ite_eq_right hi, inner_zero_right2], ite_eq_left rfl]
  · split_ifs with e
    exacts [by rw [e], box_zero _]

end MixedLift
end AuxiliaryTheory.PrimeCoordinates
