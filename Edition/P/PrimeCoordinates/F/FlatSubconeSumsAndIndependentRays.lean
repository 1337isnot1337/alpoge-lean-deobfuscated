/- Reading edition
Develops finite box sum identities in flat subcones and proves Gram product formulas and
controlled approximation bounds for independent stabilizer components.
-/

module

public import P.PrimeCoordinates.I.IndependentFiltrationsAndPolarCones

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry
open MetricCone CompleteCATZeroSpace

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} {𝒦 : Set X} {s : Finset σ} {u v : σ → X}

theorem toClosedCone (h : FlatSubcone 𝒦) : TangentRealization 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem finsetBoxSum_empty (u : σ → X) : coneSum ∅ u = 0 := by simp [coneSum]
theorem finsetBoxSum_congr (h : ∀ i ∈ s, u i = v i) : coneSum s u = coneSum s v := by
  rw [coneSum, coneSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem smul_box_sum (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • coneSum s u = coneSum s fun i => c • u i := by
  rw [coneSum, coneSum]
  induction s.toList with
  | nil => exact MetricCone.smul_zero2 c
  | cons a l ih => exact (smul_box c _ _).trans (congrArg _ ih)

theorem box_translation_interchange (h : FlatSubcone 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [h.box_assoc2 hx hy (h.box _ hz _ hw), ← h.box_assoc2 hy hz hw, box_comm y z, h.box_assoc2 hz hy hw,
    ← h.box_assoc2 hx hz (h.box _ hy _ hw)]

theorem finsetBoxSum_box (h : FlatSubcone 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (hWitness : ∀ i ∈ s, v i ∈ 𝒦) :
    (coneSum s fun i => u i ⊞₂ v i) = coneSum s u ⊞₂ coneSum s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => hWitness i (Finset.mem_insert_of_mem hi)
    rw [finset_box_sum_insert_of_flat h ha fun i hi => h.box _ (hu i hi) _ (hWitness i hi), finset_box_sum_insert_of_flat h ha hu, finset_box_sum_insert_of_flat h ha hWitness,
      ih hu' hv', box_translation_interchange h (hu a (by simp)) (hWitness a (by simp)) ((toClosedCone h).coneSum hu') ((toClosedCone h).coneSum hv')]

theorem cone_sum_const (h : FlatSubcone 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (coneSum s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [finset_box_sum_insert_of_flat h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_comm,
      ← smul_box_smul_same, one_smul]

theorem gram_finset_box_sum (h : FlatSubcone 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    pairing2 z (coneSum s u) = ∑ i ∈ s, pairing2 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [finset_box_sum_insert_of_flat h ha hu, h.add _ (hu a (by simp)) _ ((toClosedCone h).coneSum hu') _ hz, ih hu', Finset.sum_insert ha]

theorem cone_sum_map (h : FlatSubcone 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    coneSum (t.map f) u = coneSum t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.map_insert, finset_box_sum_insert_of_flat h (by simpa using ha) (by simpa using hu), finset_box_sum_insert_of_flat h ha hu,
      ih fun i hi => hu i (Finset.mem_insert_of_mem hi)]

variable {u : ℕ → X} {n : ℕ}
theorem box_sum_range_succ (h : FlatSubcone 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    coneSum (Finset.range (n + 1)) u = coneSum (Finset.range n) u ⊞₂ u n := by
  rw [Finset.range_add_one, finset_box_sum_insert_of_flat h Finset.notMem_range_self (by simpa [← Finset.range_add_one] using hu),
    box_comm]
theorem box_sum_range_succ_head (h : FlatSubcone 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    coneSum (Finset.range (n + 1)) u = u 0 ⊞₂ coneSum (Finset.range n) fun i => u (i + 1) := by
  rw [Finset.range_add_one', finset_box_sum_insert_of_flat h (by simp) (by simpa [← Finset.range_add_one'] using hu),
    cone_sum_map h _ fun i hi => hu (i + 1) (by simpa using hi)]
  rfl
theorem box_sum_range_eq_fin (h : FlatSubcone 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    coneSum (Finset.range n) u = coneSum Finset.univ fun i : Fin n => u i := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, cone_sum_map h _ fun i _ => hu _ i.2]
  rfl
theorem box_sum_range_of_tail_zero (h : FlatSubcone 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : coneSum (Finset.range n) u = coneSum (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n hj ih =>
    have mem : ∀ i < n + 1, u i ∈ 𝒦 := fun i hi =>
      (lt_or_ge i j).elim (hu i) fun hji => (h0 i hji hi).symm ▸ h.zero
    rw [box_sum_range_succ h mem, h0 n hj n.lt_succ_self, box_zero, ih fun i hi hi' => h0 i hi (hi'.trans n.lt_succ_self)]

theorem orthogonal_set_subcone {n n' : X} (h : n ⊞₂ n' = 0) : TangentRealization {z | Orthogonal2 n n' z} :=
  ⟨compatible_zero n n', fun c _ hx => Orthogonal2.smul hx c, fun _ hx _ hy => Orthogonal2.box h hx hy⟩
end Cone

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense]
theorem box_sum_orthogonal_opposites {σ : Type} (s : Finset σ) {n n' : σ → W.M.F} (of_equiv2 : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, Orthogonal2 (n i) (n' i) (n l) ∧ Orthogonal2 (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, InFixedPolar (n i) ∧ FinitelySupported (n i)) (hn' : ∀ i ∈ s, InFixedPolar (n' i) ∧ FinitelySupported (n' i)) :
    coneSum s n ⊞₂ coneSum s n' = 0 ∧ InFixedPolar (coneSum s n) ∧ InFixedPolar (coneSum s n') ∧
      ∀ z, (∀ i ∈ s, Orthogonal2 (n i) (n' i) z) → Orthogonal2 (coneSum s n) (coneSum s n') z := by
  simp only [← Finset.mem_toList] at of_equiv2 comm hn hn' ⊢
  unfold coneSum
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s.toList) →
      (∀ i ∈ s.toList, Orthogonal2 (n i) (n' i) ((l.map n).foldr (· ⊞₂ ·) 0) ∧
        Orthogonal2 (n i) (n' i) ((l.map n').foldr (· ⊞₂ ·) 0)) ∧
      (l.map n).foldr (· ⊞₂ ·) 0 ⊞₂ (l.map n').foldr (· ⊞₂ ·) 0 = 0 ∧ InFixedPolar ((l.map n).foldr (· ⊞₂ ·) 0) ∧
      InFixedPolar ((l.map n').foldr (· ⊞₂ ·) 0) ∧ ∀ z, (∀ i ∈ s.toList, Orthogonal2 (n i) (n' i) z) →
        Orthogonal2 ((l.map n).foldr (· ⊞₂ ·) 0) ((l.map n').foldr (· ⊞₂ ·) 0) z from (this _ fun _ hi => hi).2
  intro l hl
  induction l with
  | nil => exact ⟨fun _ _ => ⟨compatible_zero _ _, compatible_zero _ _⟩, box_zero _, fun q _ => (inner_zero_left2 q).le,
      fun q _ => (inner_zero_left2 q).le, fun z _ => by simp [Orthogonal2]⟩
  | cons a l ih =>
    obtain ⟨admissibleMultiplicityFamilies, opposite_box_map_eq_zero, outputNode, hxPrime, eval_pairing_cancels⟩ := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    have ha := hl a List.mem_cons_self
    obtain ⟨sum, both⟩ := box_opposite_pairs_compatible (of_equiv2 a ha) opposite_box_map_eq_zero (admissibleMultiplicityFamilies a ha).1 (admissibleMultiplicityFamilies a ha).2
    have shift := fun {x : W.M.F} (hx : InFixedPolar x) (k : Orthogonal2 (n a) (n' a) x) =>
      polar_box_smul_opposites (of_equiv2 a ha) (hn a ha) (hn' a ha) hx ((Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero (of_equiv2 a ha) x).2 k) 1
    simp only [one_smul] at shift
    simp only [List.map_cons, List.foldr_cons]
    refine ⟨fun i hi => ⟨Orthogonal2.box (of_equiv2 i hi) (comm i hi a ha).1 (admissibleMultiplicityFamilies i hi).1,
      Orthogonal2.box (of_equiv2 i hi) (comm i hi a ha).2 (admissibleMultiplicityFamilies i hi).2⟩, ?_⟩
    rw [box_comm (n a), box_comm (n' a)]
    exact ⟨sum, (shift outputNode (admissibleMultiplicityFamilies a ha).1).1, (shift hxPrime (admissibleMultiplicityFamilies a ha).2).2, fun z hz => both z (hz a ha) (eval_pairing_cancels z hz)⟩

variable {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ}
omit [W.IsDense] in
theorem zero_inFixedPolar : InFixedPolar (0 : W.M.F) := fun q _ => (inner_zero_left2 q).le
theorem gram_box_of_indep (h : Indep Z Z') {x y u : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 Z x) (hy : Invariant2 Z' y) (hu : Invariant2 Z' u) :
    pairing2 (x ⊞₂ y) u = pairing2 y u := by
  simpa using (indep_product_formulas h hN zero_inFixedPolar (by simpa using hN) hx (stabilizer_fixed_closed_subcone Z).1.zero hy hu).2.1
theorem ray_adapted_product_formulas (h : Indep Z Z') {x y y' : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 Z x) (hy : Invariant2 Z' y) (hy' : Invariant2 Z' y')
    (a b : ℝ≥0) : pairing2 (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * norm2 x ^ 2 + pairing2 y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := (indep_product_formulas h (hN.smul a) (hN.smul b) (smul_box_smul_same a b x ▸ hN.smul _) ((stabilizer_fixed_closed_subcone Z).1.smul a _ hx)
    ((stabilizer_fixed_closed_subcone Z).1.smul b _ hx) hy hy').2
  rwa [inner_smul_smul, inner_self, smul_box_smul_same] at this
theorem controlledApprox_box (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : InFixedPolar F) (hF : Invariant2 Z F) (hXiSpec : Invariant2 Z' Ξ) (hx : Invariant2 Z' x)
    (hy : Invariant2 Z' y) (c : ℝ≥0) (hn : ControlledApprox Ξ x y) : ControlledApprox (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have cone := (stabilizer_fixed_closed_subcone (X := W.M.F) Z').1
  have split : ∀ (t : ℝ≥0) {z : W.M.F}, Invariant2 Z' z →
      (F ⊞₂ z) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (z ⊞₂ t • Ξ) := fun t z hz => by
    rw [smul_box, ← mul_smul, ← (ray_adapted_product_formulas h hN hF hz (cone.smul t _ hXiSpec) 1 (t * c)).2, one_smul]
  rw [ControlledApprox, asymptoticDist, ← hn, asymptoticDist]
  refine congrArg iInf (funext fun t => ?_)
  rw [split t hx, split t hy]
  exact (dist_box_and_assoc_of_indep h (hN.smul _) ((stabilizer_fixed_closed_subcone Z).1.smul _ _ hF) (cone.box _ hx _ (cone.smul t _ hXiSpec))
    (cone.box _ hy _ (cone.smul t _ hXiSpec))).1

end AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry
