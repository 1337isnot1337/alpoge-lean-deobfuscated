/- Reading edition
Develops box sums over finite sets lying in a common flat cone and shows that box sums of
independent, stabilizer-fixed polar elements are polar with additive Gram pairings.
-/

module

public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

namespace MixedLift

section Flat

variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ τ : Type} {s t : Finset σ}
  {u v : σ → X}

def HasCommonFlatCone (s : Finset σ) (u : σ → X) : Prop := ∃ 𝒦 : Set X, FlatSubcone 𝒦 ∧ ∀ i ∈ s, u i ∈ 𝒦

theorem finsetBoxSum_empty (u : σ → X) : coneSum ∅ u = 0 := by
  simp [coneSum]

theorem finsetBoxSum_singleton (a : σ) (u : σ → X) : coneSum {a} u = u a := by
  simp [coneSum, box_zero]

theorem finsetBoxSum_congr (h : ∀ i ∈ s, u i = v i) : coneSum s u = coneSum s v := by
  exact congrArg (List.foldr box 0) (List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi))

theorem HasCommonFlatCone.mono (h : HasCommonFlatCone s u) (ht : t ⊆ s) : HasCommonFlatCone t u := by
  obtain ⟨K, hK, hu⟩ := h; exact ⟨K, hK, fun i hi => hu i (ht hi)⟩

theorem HasCommonFlatCone.insert2 [DecidableEq σ] {a : σ} (h : HasCommonFlatCone (insert a s) u) (ha : a ∉ s) :
    coneSum (insert a s) u = u a ⊞₂ coneSum s u := by
  obtain ⟨_, hK, hu⟩ := h; exact finset_box_sum_insert_of_flat hK ha hu

theorem HasCommonFlatCone.erase [DecidableEq σ] {a : σ} (h : HasCommonFlatCone s u) (ha : a ∈ s) :
    coneSum s u = u a ⊞₂ coneSum (s.erase a) u := by
  have hs := Finset.insert_erase ha
  rw [← HasCommonFlatCone.insert2 (hs.symm ▸ h) (Finset.notMem_erase a s), hs]

theorem HasCommonFlatCone.eq_box_pair_erase [DecidableEq σ] {a b : σ} (h : HasCommonFlatCone s u) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≠ b) : coneSum s u = (u a ⊞₂ u b) ⊞₂ coneSum ((s.erase a).erase b) u := by
  rw [h.erase ha, (h.mono (s.erase_subset a)).erase (Finset.mem_erase.2 ⟨hab.symm, hb⟩)]
  obtain ⟨K, hK, hu⟩ := h
  exact (hK.box_assoc2 (hu a ha) (hu b hb) (IsBoxCone.coneSum ⟨hK.zero, hK.smul, hK.box⟩ fun i hi =>
    hu i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi)))).symm

theorem HasCommonFlatCone.map {s : Finset τ} (e : τ ↪ σ) (h : HasCommonFlatCone (s.map e) u) :
    coneSum (s.map e) u = coneSum s (u ∘ e) := by
  classical
  obtain ⟨K, hK, hu⟩ := h
  induction s using Finset.induction_on with
  | empty => simp [coneSum]
  | insert a s ha ih =>
    simp only [Finset.map_insert, Finset.mem_insert, forall_eq_or_imp] at hu ⊢
    rw [finset_box_sum_insert_of_flat hK (by simpa using ha) (by simpa using hu), ih hu.2,
      finset_box_sum_insert_of_flat hK ha (by simpa using hu)]; rfl

theorem HasCommonFlatCone.coe (h : HasCommonFlatCone s u) : coneSum s u = coneSum Finset.univ fun i : s => u i := by
  have e : (Finset.univ : Finset s).map (.subtype (· ∈ s)) = s := by ext; simp
  have := HasCommonFlatCone.map (.subtype (· ∈ s)) (s := Finset.univ) (u := u) (by rwa [e])
  rwa [e] at this

theorem finsetBoxSum_eq_single [DecidableEq σ] {a : σ} (ha : a ∈ s) (y : X) :
    coneSum s (fun i => if i = a then y else 0) = y := by
  suffices ∀ l : List σ, l.Nodup →
      (l.map fun i => if i = a then y else 0).foldr (· ⊞₂ ·) 0 = if a ∈ l then y else 0 by
    simp [coneSum, this _ s.nodup_toList, ha]
  intro l hl
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, ih (List.nodup_cons.mp hl).2]
    by_cases hi : i = a <;> simp_all [box_zero, zero_box, eq_comm]

end Flat

variable {K : Type} [Field K] {W : EquivariantModel K} {σ Γ : Type} {Z : σ → SampleDomain → Γ} {s : Finset σ}
  {x x' : σ → W.M.F}

theorem zero_inFixedPolar : InFixedPolar (0 : W.M.F) := fun p _ => by rw [gram_zero_left4]

structure PolarFixedPair (E : SampleDomain → Γ) (x x' : W.M.F) : Prop where
  outputNode : InFixedPolar x
  polarPrime : InFixedPolar x'
  box : InFixedPolar (x ⊞₂ x')
  fix : Invariant2 E x
  fix' : Invariant2 E x'

theorem PolarFixedPair.symm {E : SampleDomain → Γ} {x x' : W.M.F} (h : PolarFixedPair E x x') : PolarFixedPair E x' x :=
  ⟨h.polarPrime, h.outputNode, box_comm x x' ▸ h.box, h.fix', h.fix⟩

theorem polarFixedPair_zero {E : SampleDomain → Γ} {x : W.M.F} (h : InFixedPolar x) (hx : Invariant2 E x) : PolarFixedPair E x 0 :=
  ⟨h, zero_inFixedPolar, by rwa [box_zero], hx, fun g _ => action_zero g⟩

theorem polarFixedPair_self {E : SampleDomain → Γ} {x : W.M.F} (h : InFixedPolar x) (hx : Invariant2 E x) : PolarFixedPair E x x := by
  refine ⟨h, h, fun p hp => ?_, hx, hx⟩
  rw [← one_smul NNReal x, smul_box_smul_same, one_add_one_eq_two, inner_smul_left2]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (h p hp)

variable [W.IsDense]

theorem hasCommonFlatCone_of_indep (hDataZ : mutuallyIndep fun i : s => Z i)
    (hx : ∀ i ∈ s, InFixedPolar (x i) ∧ Invariant2 (Z i) (x i)) : HasCommonFlatCone s x := by
  obtain ⟨C, hC, hmem, -⟩ := exists_flatSubcone_of_indep hDataZ (x := fun i : s => x i) fun i => hx i i.2
  exact ⟨C, hC, fun i hi => hmem ⟨i, hi⟩⟩

private theorem indep_of_mem_not_mem_subset [DecidableEq σ] {Z : σ → SampleDomain → Γ} {s t : Finset σ} {a : σ}
    (hDataZ : mutuallyIndep fun i : s => Z i) (htSpec : t ⊆ s) (ha : a ∈ s) (hat : a ∉ t) :
    Indep (Z a) (fun ω (i : t) => Z i ω) := by
  obtain ⟨g, I, hI, hAction⟩ := hDataZ.exists_injective_variable_code
  have e : ∀ {Δ : Type} (Y : SampleDomain → Δ), rename2 g⁻¹ (rename2 g Y) = Y := fun Y => by
    simpa using Locality.rename_rename_inv g⁻¹ Y
  have h := (indep_of_disjoint_supports (hAction ⟨a, ha⟩) (Z' := rename2 g fun ω (i : t) => Z i ω)
    (I' := t.attach.biUnion fun i => I ⟨i, htSpec i.2⟩) (fun x y hxy => funext fun i =>
      hAction ⟨i, htSpec i.2⟩ fun n hn => hxy n (by
        simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨i, by simp, hn⟩))
    ((Finset.disjoint_biUnion_right _ _ _).2 fun i _ => hI fun h => hat (by
      have := congrArg Subtype.val h; simp only at this; exact this ▸ i.2))).rename2 g⁻¹
  rwa [e, e] at h

omit [W.IsDense] in
private theorem fixedByStabilizer_finsetBoxSum {t : Finset σ} {x : σ → W.M.F} (hx : ∀ i ∈ t, Invariant2 (Z i) (x i)) :
    Invariant2 (fun ω (i : t) => Z i ω) (coneSum t x) := fun g hg => by
  rw [smul_finset_box_sum]
  exact finsetBoxSum_congr fun i hi => hx i hi g (funext fun ω => congrFun (congrFun hg ω) ⟨i, hi⟩)

theorem finsetBoxSum_polarFixed_of_indep (hDataZ : mutuallyIndep fun i : s => Z i) (hx : ∀ i ∈ s, PolarFixedPair (Z i) (x i) (x' i)) :
    InFixedPolar (coneSum s x) ∧ pairing2 (coneSum s x) (coneSum s x') = ∑ i ∈ s, pairing2 (x i) (x' i) ∧
      coneSum s x ⊞₂ coneSum s x' = coneSum s fun i => x i ⊞₂ x' i := by
  classical
  have F := fun (y : σ → W.M.F) (hy : ∀ i ∈ s, InFixedPolar (y i) ∧ Invariant2 (Z i) (y i)) =>
    hasCommonFlatCone_of_indep hDataZ hy
  have F₁ := F x fun i hi => ⟨(hx i hi).outputNode, (hx i hi).fix⟩
  have F₂ := F x' fun i hi => ⟨(hx i hi).polarPrime, (hx i hi).fix'⟩
  have F₃ := F (fun i => x i ⊞₂ x' i) fun i hi => ⟨(hx i hi).box, fun g hg => by
    rw [smul_box2, (hx i hi).fix g hg, (hx i hi).fix' g hg]⟩
  suffices h : ∀ t ⊆ s, InFixedPolar (coneSum t x) ∧ pairing2 (coneSum t x) (coneSum t x') = ∑ i ∈ t, pairing2 (x i) (x' i) ∧
      coneSum t x ⊞₂ coneSum t x' = coneSum t fun i => x i ⊞₂ x' i from h s subset_rfl
  intro t
  induction t using Finset.induction_on with
  | empty => simpa [finsetBoxSum_empty, inner_zero_right2, box_zero] using zero_inFixedPolar (W := W)
  | insert a t hat ih =>
    intro hsub
    have htSpec := (Finset.subset_insert a t).trans hsub
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hx a (hsub (Finset.mem_insert_self a t))
    obtain ⟨inductionWitness, hip, hMeasurable2⟩ := ih htSpec
    have hind := indep_of_mem_not_mem_subset hDataZ htSpec (hsub (Finset.mem_insert_self a t)) hat
    have hfix := fixedByStabilizer_finsetBoxSum (Z := Z) fun i hi => (hx i (htSpec hi)).fix
    obtain ⟨-, hIndepAux, hProductFormula⟩ := indep_product_formulas hind h₁ h₂ h₃ h₄ h₅ hfix
      (fixedByStabilizer_finsetBoxSum (Z := Z) fun i hi => (hx i (htSpec hi)).fix')
    rw [(F₁.mono hsub).insert2 hat, (F₂.mono hsub).insert2 hat, (F₃.mono hsub).insert2 hat,
      Finset.sum_insert hat, hIndepAux, hProductFormula, hip, hMeasurable2]
    exact ⟨(invariantPart_and_polar_box_of_indep hind h₁ h₄ hfix).2 inductionWitness, rfl, rfl⟩

theorem finsetBoxSum_box_single_of_indep [DecidableEq σ] (hDataZ : mutuallyIndep fun i : s => Z i)
    (hx : ∀ i ∈ s, InFixedPolar (x i) ∧ Invariant2 (Z i) (x i)) {a : σ} (ha : a ∈ s) {y : W.M.F}
    (hy : PolarFixedPair (Z a) (x a) y) : pairing2 (coneSum s x) y = pairing2 (x a) y ∧
      coneSum s x ⊞₂ y = coneSum s fun i => if i = a then x a ⊞₂ y else x i := by
  obtain ⟨-, hip, hMeasurable2⟩ := finsetBoxSum_polarFixed_of_indep hDataZ (x' := fun i => if i = a then y else 0) fun i hi => by
    by_cases h : i = a
    · subst h; simpa using hy
    · simpa [h] using polarFixedPair_zero (E := Z i) (hx i hi).1 (hx i hi).2
  rw [finsetBoxSum_eq_single ha y] at hip hMeasurable2
  refine ⟨hip.trans ?_, hMeasurable2.trans ?_⟩
  · simp [apply_ite, inner_zero_right2, ha]
  · congr 1
    funext i
    by_cases h : i = a <;> simp [h, box_zero]

end MixedLift

end AuxiliaryTheory.PrimeCoordinates
