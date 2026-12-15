/- Reading edition
Establishes algebraic identities for finite box sums in a flat subcone, including scaling,
reindexing and Gram additivity, plus orthogonality and independence lemmas for sums of
opposite pairs.
-/

module

public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry
open MetricCone CompleteCATZeroSpace
section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} {𝒦 : Set X} {s : Finset σ}
  {u v : σ → X}
theorem toClosedCone (h : FlatSubcone 𝒦) : IsBoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem finsetBoxSum_empty (u : σ → X) : coneSum ∅ u = 0 := by simp [coneSum]
theorem finsetBoxSum_congr (h : ∀ i ∈ s, u i = v i) : coneSum s u = coneSum s v := by
  rw [coneSum, coneSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem smul_box_sum (c : ℝ≥0) (s : Finset σ) (u : σ → X) :
    c • coneSum s u = coneSum s fun i => c • u i := by
  simp only [coneSum]
  induction s.toList with
  | nil => simp
  | cons a l ih => simp [smul_box, ih]
theorem box_translation_interchange (h : FlatSubcone 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦)
    (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [← h.box_assoc2 (h.box _ hx _ hy) hz hw, h.box_assoc2 hx hy hz, box_comm y z, ← h.box_assoc2 hx hz hy,
    h.box_assoc2 (h.box _ hx _ hz) hy hw]
theorem finsetBoxSum_box (h : FlatSubcone 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (hWitness : ∀ i ∈ s, v i ∈ 𝒦) :
    (coneSum s fun i => u i ⊞₂ v i) = coneSum s u ⊞₂ coneSum s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hHead, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    obtain ⟨va, hForallMem⟩ := (Finset.forall_mem_insert _ _ _).1 hWitness
    rw [finset_box_sum_insert_of_flat h ha fun i hi => h.box _ (hu i hi) _ (hWitness i hi), finset_box_sum_insert_of_flat h ha hu,
      finset_box_sum_insert_of_flat h ha hWitness, ih us hForallMem, box_translation_interchange h hHead va ((toClosedCone h).coneSum us) ((toClosedCone h).coneSum hForallMem)]
theorem cone_sum_const (h : FlatSubcone 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (coneSum s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [finset_box_sum_insert_of_flat h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ,
      add_comm, ← smul_box_smul_same, one_smul]
theorem gram_finset_box_sum (h : FlatSubcone 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    pairing2 z (coneSum s u) = ∑ i ∈ s, pairing2 z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hHead, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    rw [finset_box_sum_insert_of_flat h ha hu, h.add _ hHead _ ((toClosedCone h).coneSum us) _ hz, ih us, Finset.sum_insert ha]
theorem cone_sum_map (h : FlatSubcone 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ}
    (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) : coneSum (t.map f) u = coneSum t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    obtain ⟨hHead, us⟩ := (Finset.forall_mem_insert _ _ _).1 hu
    rw [Finset.map_insert, finset_box_sum_insert_of_flat h (by simpa using ha), finset_box_sum_insert_of_flat h ha hu, ih us]
    simpa using ⟨hHead, us⟩
variable {u : ℕ → X} {n : ℕ}
theorem box_sum_range_succ (h : FlatSubcone 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    coneSum (Finset.range (n + 1)) u = coneSum (Finset.range n) u ⊞₂ u n := by
  have hu' : ∀ i ∈ Finset.range (n + 1), u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_range.1 hi)
  rw [Finset.range_add_one] at hu' ⊢
  rw [finset_box_sum_insert_of_flat h Finset.notMem_range_self hu', box_comm]
theorem finset_box_sum_range_succ_head (h : FlatSubcone 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    coneSum (Finset.range (n + 1)) u = u 0 ⊞₂ coneSum (Finset.range n) fun i => u (i + 1) := by
  have hu' : ∀ i ∈ Finset.range (n + 1), u i ∈ 𝒦 := fun i hi => hu i (Finset.mem_range.1 hi)
  rw [Finset.range_add_one'] at hu' ⊢
  rw [finset_box_sum_insert_of_flat h (by simp) hu']
  exact congrArg (u 0 ⊞₂ ·) (cone_sum_map h _ fun i hi => hu (i + 1) (by simp at hi; omega))
theorem box_sum_range_eq_fin (h : FlatSubcone 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    coneSum (Finset.range n) u = coneSum Finset.univ fun i : Fin n => u i := by
  rw [show Finset.range n = (Finset.univ : Finset (Fin n)).map Fin.valEmbedding by ext; simp]
  exact cone_sum_map h _ fun i _ => hu i i.isLt
theorem box_sum_range_of_tail_zero (h : FlatSubcone 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : coneSum (Finset.range n) u = coneSum (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ m hjm ih =>
    have hK : ∀ i < m + 1, u i ∈ 𝒦 := fun i hi => (lt_or_ge i j).elim (hu i) fun hji => by
      rw [h0 i hji hi]; exact h.zero
    rw [box_sum_range_succ h hK, h0 m hjm (by omega), box_zero, ih fun i hi hi' => h0 i hi (by omega)]
theorem orthogonal_set_subcone {n n' : X} (h : n ⊞₂ n' = 0) : IsBoxCone {z | Orthogonal2 n n' z} :=
  ⟨compatible_zero n n', fun c _ hz => hz.smul c, fun _ hx _ hy => hx.box h hy⟩
end Cone
variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense]
omit [W.IsDense] in
theorem zero_inFixedPolar : InFixedPolar (0 : W.M.F) := fun p _ => (gram_zero_left4 p).le
theorem box_sum_orthogonal_opposites {σ : Type} (s : Finset σ) {n n' : σ → W.M.F}
    (of_equiv2 : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, Orthogonal2 (n i) (n' i) (n l) ∧ Orthogonal2 (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, InFixedPolar (n i) ∧ FinitelySupported (n i)) (hn' : ∀ i ∈ s, InFixedPolar (n' i) ∧ FinitelySupported (n' i)) :
    coneSum s n ⊞₂ coneSum s n' = 0 ∧ InFixedPolar (coneSum s n) ∧ InFixedPolar (coneSum s n') ∧
      ∀ z, (∀ i ∈ s, Orthogonal2 (n i) (n' i) z) → Orthogonal2 (coneSum s n) (coneSum s n') z := by
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s) → let x := (l.map n).foldr (· ⊞₂ ·) 0
      let x' := (l.map n').foldr (· ⊞₂ ·) 0
      x ⊞₂ x' = 0 ∧ InFixedPolar x ∧ InFixedPolar x' ∧ (∀ b ∈ s, Orthogonal2 (n b) (n' b) x ∧ Orthogonal2 (n b) (n' b) x') ∧
        ∀ z, (∀ i ∈ s, Orthogonal2 (n i) (n' i) z) → Orthogonal2 x x' z by
    obtain ⟨h1, h2, h3, -, h5⟩ := this s.toList fun i => Finset.mem_toList.1
    exact ⟨h1, h2, h3, h5⟩
  intro l hl
  induction l with
  | nil => exact ⟨box_zero 0, zero_inFixedPolar, zero_inFixedPolar, fun _ _ => ⟨compatible_zero _ _, compatible_zero _ _⟩,
      fun z _ => by simp [Orthogonal2]⟩
  | cons a l ih =>
    obtain ⟨o, hN, hN', hp, hz⟩ := ih fun i hi => hl i (.tail _ hi)
    have ha := hl a (.head _)
    obtain ⟨e, hESpec⟩ := box_opposite_pairs_compatible (of_equiv2 a ha) o (hp a ha).1 (hp a ha).2
    have sh := fun {x} (hx : InFixedPolar x) (k : Orthogonal2 (n a) (n' a) x) =>
      polar_box_smul_opposites (of_equiv2 a ha) (hn a ha) (hn' a ha) hx ((Filtration2.IsOpposite.compatible_iff_params_ok (of_equiv2 a ha)).2 k) 1
    simp only [List.map_cons, List.foldr_cons, box_comm (n a), box_comm (n' a)]
    exact ⟨e, by simpa using (sh hN (hp a ha).1).1, by simpa using (sh hN' (hp a ha).2).2,
      fun b hb => ⟨(hp b hb).1.box (of_equiv2 b hb) (comm b hb a ha).1,
        (hp b hb).2.box (of_equiv2 b hb) (comm b hb a ha).2⟩, fun z hz' => hESpec z (hz' a ha) (hz z hz')⟩
variable {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ}
theorem gram_box_of_indep (h : Indep Z Z') {x y u : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 Z x) (hy : Invariant2 Z' y)
    (hu : Invariant2 Z' u) : pairing2 (x ⊞₂ y) u = pairing2 y u := by
  have := (indep_product_formulas h hN zero_inFixedPolar (by rwa [box_zero]) hx (stabilizer_fixed_closed_subcone Z).1.zero hy hu).2.1
  rwa [zero_box, inner_zero_right2, zero_add] at this
theorem gram_and_box_add_smul_of_indep (h : Indep Z Z') {x y y' : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 Z x) (hy : Invariant2 Z' y)
    (hy' : Invariant2 Z' y') (a b : ℝ≥0) : pairing2 (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * norm2 x ^ 2 + pairing2 y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := indep_product_formulas h (hN.smul a) (hN.smul b) (by rw [smul_box_smul_same]; exact hN.smul _)
    ((stabilizer_fixed_closed_subcone Z).1.smul a x hx) ((stabilizer_fixed_closed_subcone Z).1.smul b x hx) hy hy'
  rw [inner_smul_smul, inner_self, smul_box_smul_same] at this
  exact this.2
theorem controlled_approx_box_add_of_indep (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : InFixedPolar F) (hF : Invariant2 Z F) (hOpposite6 : Invariant2 Z' Ξ)
    (hx : Invariant2 Z' x) (hy : Invariant2 Z' y) (c : ℝ≥0) (hn : ControlledApprox Ξ x y) :
    ControlledApprox (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have ht := fun t : ℝ≥0 => (stabilizer_fixed_closed_subcone Z').1.smul t Ξ hOpposite6
  have key : ∀ (t : ℝ≥0) {w}, Invariant2 Z' w →
      (F ⊞₂ w) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (w ⊞₂ t • Ξ) := fun t w hw => by
    rw [smul_box, smul_smul, ← (gram_and_box_add_smul_of_indep h hN hF hw (ht t) 1 (t * c)).2, one_smul]
  unfold ControlledApprox asymptoticDist at hn ⊢
  simp only [key _ hx, key _ hy, (dist_box_and_assoc_of_indep h (hN.smul _) ((stabilizer_fixed_closed_subcone Z).1.smul _ F hF)
    ((stabilizer_fixed_closed_subcone Z').1.box _ hx _ (ht _)) ((stabilizer_fixed_closed_subcone Z').1.box _ hy _ (ht _))).1]
  exact hn
end AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry
