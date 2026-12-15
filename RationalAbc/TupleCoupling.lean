import RationalAbc.CoordinateExperiment

/-!
# An optimal coupling for a finite family of residues

The distance concerns the joint distribution of the remainders. A single
bad coordinate counts as a mismatch of the entire tuple. The lower bound
works for every uniform tuple on the space. For the reverse inequality we
choose a fresh uniform tuple and permute the finite observations so that
as many tuple values as possible match.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open MeasureTheory ProbabilityTheory
noncomputable section

namespace RationalAbcReading.Preliminary.ResidueSampling.Coordinates

-- P.M17797, lines 55–60
theorem IsLocal.tuple {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, Outcome → Γ α} (h : ∀ α, IsLocal (Z α)) :
    IsLocal fun ω α => Z α ω := by
  have := Fintype.ofFinite σ
  choose I hI using h
  refine ⟨Finset.univ.biUnion I, fun ω ω' e => funext fun α => hI α fun n hn => e n ?_⟩
  exact Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hn⟩

-- P.M60024, lines 121–135
variable {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] in
theorem variation_le_disagreement {f g : Outcome → α} (hf : IsLocal f) (hg : IsLocal g) :
    variation (measure.map f) (measure.map g) ≤ measure.real {ω | f ω ≠ g ω} := by
  have key : ∀ (f g : Outcome → α) (A : Set α), measure.real (f ⁻¹' A) ≤ measure.real (g ⁻¹' A) + measure.real {ω | f ω ≠ g ω} := by
    intro f g A
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases h : f ω = g ω
    · exact Or.inl (show g ω ∈ A from h ▸ hω)
    · exact Or.inr h
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply (IsLocal.measurable hf) MeasurableSet.of_discrete,
    map_measureReal_apply (IsLocal.measurable hg) MeasurableSet.of_discrete]
  have h₁ := key f g A
  have h₂ := key g f A
  simp only [ne_comm (a := g _)] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

-- P.M19073, lines 32–49
theorem map_after_local {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] {Z : Outcome → α}
    (l : IsLocal Z) (f : α → β) : (measure.map Z).map f = measure.map fun ω => f (Z ω) :=
  Measure.map_map Measurable.of_discrete (IsLocal.measurable l)

theorem variation_after_local {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] {Z : Outcome → α} (l : IsLocal Z) (f : α → β) (p : Measure α) [IsProbabilityMeasure p] :
    variation (measure.map fun ω => f (Z ω)) (p.map f) ≤ variation (measure.map Z) p := by
  rw [← map_after_local l]
  exact variation_map_le _ _ _

theorem variation_unit {Z : Outcome → ℤ} (l : IsLocal Z) (p : Measure ℤ) [IsProbabilityMeasure p] :
    variation (measure.map fun ω (_ : Unit) => Z ω) (Measure.pi fun _ => p) = variation (measure.map Z) p := by
  have e := measurePreserving_funUnique p Unit
  refine le_antisymm ?_ ?_
  · have h := variation_after_local l (MeasurableEquiv.funUnique Unit ℤ).symm p
    rwa [e.symm.map_eq] at h
  · have h := variation_after_local (l.comp fun x (_ : Unit) => x) (MeasurableEquiv.funUnique Unit ℤ) (Measure.pi fun _ => p)
    rwa [e.map_eq] at h

-- P.M43777, lines 14–26. Insert an intermediate law before reducing.
variable {σ : Type} [Fintype σ]

theorem probability_mono {A B : Outcome → Prop} (h : ∀ ω, A ω → B ω) : probability A ≤ probability B := measureReal_mono fun ω => h ω

theorem probability_nonneg (A : Outcome → Prop) : 0 ≤ probability A := measureReal_nonneg

theorem variation_remainders_via {Z : σ → Outcome → ℤ} (l : ∀ α, IsLocal (Z α)) (Q : σ → ℤ) (hQ : ∀ α, 1 ≤ Q α) (p : Measure (σ → ℤ))
    [IsProbabilityMeasure p] :
    variation (measure.map fun ω α => Z α ω % Q α) (Measure.pi fun α => remainderLaw (Q α)) ≤
      variation (measure.map fun ω α => Z α ω) p + variation (p.map fun x α => x α % Q α) (Measure.pi fun α => remainderLaw (Q α)) := by
  have := fun α => remainderLaw_probability (hQ α)
  exact (variation_triangle _ _ _).trans (add_le_add (variation_after_local (IsLocal.tuple l) (fun x α => x α % Q α) p) le_rfl)

variable [DecidableEq σ] {q : ℕ} [NeZero q]

-- P.M43777, lines 30–54. The product measure vanishes outside the box
-- of representatives. Inside, every point has the same mass.
theorem representatives_law {E : Outcome → σ → ZMod q} (h : Uniform E) :
    measure.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun _ => remainderLaw q := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := remainderLaw_probability (u := q) (by exact_mod_cast hq)
  have l : IsLocal fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (IsLocal.measurable l) MeasurableSet.of_discrete]
  have hc : (Set.Ico (0 : ℤ) q).ncard = q := by rw [← Finset.coe_Ico, Set.ncard_coe_finset]; simp
  simp only [← measureReal_def, uniformOn_real_singleton (Set.finite_Ico _ _), hc]
  by_cases inside : ∀ α, c α ∈ Set.Ico (0 : ℤ) q
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (inside α).1 (inside α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [inside]
  · obtain ⟨α, hα⟩ := not_forall.1 inside
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

-- P.M43777, lines 56–65
theorem variation_le_mismatch {Z : σ → Outcome → ℤ} (l : ∀ α, IsLocal (Z α)) {E : σ → Outcome → ZMod q} (h : Uniform fun ω α => E α ω) :
    variation (measure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => remainderLaw q) ≤
      probability fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) := by
  rw [← representatives_law h]
  refine (variation_le_disagreement ((IsLocal.tuple l).comp fun x α => x α % (q : ℤ))
    (h.1.comp fun x α => ((x α).val : ℤ))).trans (measureReal_mono fun ω hω => ?_)
  by_contra hcon
  refine hω (funext fun α => ?_)
  have : E α ω = Z α ω := by_contra fun hne => hcon ⟨α, hne⟩
  simp only [Function.comp, this, ZMod.val_intCast]

-- P.M43777, lines 67–84. Apply the finite permutation directly to the
-- first map, as in align_uniform. Cast each event back to integer tuples.
theorem couple_tuple {Z : σ → Outcome → ℤ} (l : ∀ α, IsLocal (Z α)) : ∃ E : σ → Outcome → ZMod q,
    (Uniform fun ω α => E α ω) ∧ (probability fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤
      variation (measure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => remainderLaw q) := by
  obtain ⟨E₀, -, -, h₀, -⟩ := fresh_draw (σ → ZMod q) ∅
  have cast_local : IsLocal fun ω α => (Z α ω : ZMod q) := (IsLocal.tuple l).comp fun x α => (x α : ZMod q)
  have rem_local : IsLocal fun ω α => Z α ω % (q : ℤ) := (IsLocal.tuple l).comp fun x α => x α % (q : ℤ)
  have lv : IsLocal fun ω α => ((E₀ ω α).val : ℤ) := h₀.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨U, hu, mismatch⟩ := align_uniform (A := experiment) laws h₀ cast_local
      (variation (measure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => remainderLaw q))
      (fun A => by
        rw [← representatives_law h₀, variation_comm]
        have h := (abs_sub_le_iff.1 (abs_sub_le_variation (measure.map fun ω α => ((E₀ ω α).val : ℤ))
          (measure.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
        rw [map_measureReal_apply (IsLocal.measurable lv) MeasurableSet.of_discrete,
          map_measureReal_apply (IsLocal.measurable rem_local) MeasurableSet.of_discrete] at h
        simpa [experiment, probability, Set.preimage, ZMod.intCast_mod] using h)
  exact ⟨fun α ω => U ω α, hu, (probability_mono fun ω hω => Function.ne_iff.2 hω).trans mismatch⟩

/-- Combining both bounds identifies the best possible mismatch probability. -/
theorem optimal_tuple {Z : σ → Outcome → ℤ} (l : ∀ α, IsLocal (Z α)) :
    ∃ E : σ → Outcome → ZMod q, (Uniform fun ω α => E α ω) ∧
      (probability fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) =
        variation (measure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => remainderLaw q) := by
  obtain ⟨E, hu, h⟩ := couple_tuple (q := q) l
  exact ⟨E, hu, le_antisymm h (variation_le_mismatch (E := E) l hu)⟩

-- P.M48730, lines 42–50. The original route goes through Unit-indexed
-- tuples. Keeping that specialization explicit checks the change of space.
theorem sample_via_tuple (z : ℝ) (q : ℕ) [NeZero q] :
    ∃ E : Unit → Outcome → ZMod q, (Uniform fun ω α => E α ω) ∧
      (0 ≤ z → (probability fun ω => ∃ α, E α ω ≠ (centered z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := remainderLaw_probability (u := q) (by exact_mod_cast hq)
  obtain ⟨E, hE, h⟩ := couple_tuple (q := q) (Z := fun _ : Unit => centered z 0) fun _ => centered_local z 0
  refine ⟨E, hE, fun hz => h.trans ?_⟩
  rw [variation_unit (Z := fun ω => centered z 0 ω % (q : ℤ)) ((centered_local z 0).comp (· % (q : ℤ)))]
  refine (variation_triangle _ ((boxLaw z).map (· % (q : ℤ))) _).trans ?_
  linarith [variation_after_local (centered_local z 0) (· % (q : ℤ)) (boxLaw z), centered_variation hz,
    variation_remainder_le z hq]

end RationalAbcReading.Preliminary.ResidueSampling.Coordinates
