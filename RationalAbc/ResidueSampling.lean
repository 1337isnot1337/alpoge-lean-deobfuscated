import RationalAbc.FiniteCoupling
import RationalAbc.UniformRemainders
import RationalAbc.SizeConstruction

/-!
# Coupling an integer sample to a uniform residue

Separate the probability-space constructions from the comparison of laws.
A uniform draw from 2M + 1 residues, shifted by −M, gives the exact integer
box law. The distribution of its remainder is close to uniform. Aligning
the two finite-valued maps turns that discrepancy into a bound on the
probability of disagreement on the original space.

Reading edition of Alpöge–Anonymous–Claude, project 11. Here the argument
of P.M43777 is specialized to a single residue, as needed in P.M48730.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

namespace RationalAbcReading.Preliminary.ResidueSampling

/-- Only four fields of the arithmetic model affect the sampling problem.
Extracting them lets us prove the result directly on a probability space. -/
structure Experiment where
  Ω : Type
  localMap : ∀ {Γ : Type}, (Ω → Γ) → Prop
  probability : (Ω → Prop) → ℝ
  integerSample : ℝ → ℕ → Ω → ℤ

-- Project 11 · P.M27058 · line 29
def Experiment.uniform (A : Experiment) {Γ : Type} [Fintype Γ] (E : A.Ω → Γ) : Prop :=
  A.localMap E ∧ ∀ c, A.probability (fun ω => E ω = c) = 1 / Fintype.card Γ

-- Project 11 · P.M48730 · lines 42–43
def Experiment.sampling (A : Experiment) : Prop := ∀ (z : ℝ) (q : ℕ) [NeZero q],
  ∃ E : Unit → A.Ω → ZMod q, (A.uniform fun ω α => E α ω) ∧
    (0 ≤ z → (A.probability fun ω => ∃ α, E α ω ≠ (A.integerSample z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z)


/-- Properties of the underlying experiment used here. A local map reads
finitely many coordinates in P.M27058. Two such maps therefore factor
through the same finite uniform experiment. -/
structure Experiment.Laws (A : Experiment) [MeasurableSpace A.Ω] (μ : Measure A.Ω) : Prop where
  -- P.M27058, lines 15–18 and P.M60024, lines 14–18
  probability : ∀ B, A.probability B = μ.real {ω | B ω}
  measurable : ∀ {Γ : Type} [MeasurableSpace Γ] {f : A.Ω → Γ}, A.localMap f → Measurable f
  -- P.M27058, line 25. Postcomposition preserves dependence on a finite set.
  post : ∀ {Γ Δ : Type} {f : A.Ω → Γ}, A.localMap f → ∀ g : Γ → Δ, A.localMap (g ∘ f)
  -- P.M70893, line 42, with no forbidden coordinates
  draw : ∀ (Γ : Type) [Fintype Γ] [Nonempty Γ], ∃ E : A.Ω → Γ, A.uniform E
  -- P.M17797, lines 89–94 and 116–124. Read the union of the two
  -- finite coordinate sets and count each event on that finite space.
  joint : ∀ {Γ : Type} {U V : A.Ω → Γ}, A.localMap U → A.localMap V →
    ∃ (X : Type) (inst : Fintype X) (read : A.Ω → X) (f g : X → Γ), A.localMap read ∧
      (∀ B : X → Prop, A.probability (fun ω => B (read ω)) = @FiniteLaw.probability X inst B) ∧
      U = f ∘ read ∧ V = g ∘ read
  -- P.M84161, line 30 and P.M11481, lines 21–22. For z ≥ 0 the
  -- underlying coordinate has at least three possible values.
  coordinate : ∀ z : ℝ, 0 ≤ z →
    ∃ U : A.Ω → ZMod (2 * ⌊Real.exp z⌋₊ + 1), A.uniform U ∧
      A.integerSample z 0 = fun ω => (U ω).val + (-⌊Real.exp z⌋₊ : ℤ)

section
variable {A : Experiment} [MeasurableSpace A.Ω] {μ : Measure A.Ω}
variable [IsProbabilityMeasure μ] (S : Experiment.Laws A μ)

include S

-- P.M12605, lines 70–85, applied to a uniform first variable.
-- Permute what the first map reads, so its law is unchanged.
omit [IsProbabilityMeasure μ] in
theorem align_uniform {Γ : Type} [Fintype Γ] {U V : A.Ω → Γ} (hu : A.uniform U)
    (hv : A.localMap V) (ε : ℝ) (h : ∀ B : Set Γ, A.probability (fun ω => U ω ∈ B) -
      A.probability (fun ω => V ω ∈ B) ≤ ε) :
    ∃ E : A.Ω → Γ, A.uniform E ∧ A.probability (fun ω => E ω ≠ V ω) ≤ ε := by
  obtain ⟨X, inst, read, f, g, hread, law, rfl, rfl⟩ := S.joint hu.1 hv
  let _ : Fintype X := inst
  obtain ⟨e, B, he⟩ := match_by_permutation f g
  refine ⟨fun ω => f (e.symm (read ω)), ⟨S.post hread (fun x => f (e.symm x)), fun c => ?_⟩, ?_⟩
  · have hc := hu.2 c
    change A.probability (fun ω => f (read ω) = c) = _ at hc
    rw [law (fun x => f x = c)] at hc
    rw [law (fun x => f (e.symm x) = c), probability_equiv e.symm (fun x => f x = c)]
    exact hc
  · have hb := h B
    simp only [Function.comp_apply] at hb ⊢
    rw [law (fun x => f x ∈ B), law (fun x => g x ∈ B), ← he] at hb
    rw [law (fun x => f (e.symm x) ≠ g x), ← probability_equiv e (fun x => f (e.symm x) ≠ g x)]
    simpa using hb

-- P.M43777, lines 30–54, for a single residue. The representative
-- lies in [0,q), and its mass at each integer in this interval is 1/q.
theorem uniform_representatives {q : ℕ} [NeZero q] {U : A.Ω → ZMod q} (hu : A.uniform U) :
    μ.map (fun ω => ((U ω).val : ℤ)) = remainderLaw q := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have := remainderLaw_probability (u := q) (by exact_mod_cast hq)
  have hl : A.localMap fun ω => ((U ω).val : ℤ) := S.post hu.1 fun x => (x.val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply (S.measurable hl) MeasurableSet.of_discrete]
  have hc : (Set.Ico (0 : ℤ) q).ncard = q := by rw [← Finset.coe_Ico, Set.ncard_coe_finset]; simp
  rw [remainderLaw, uniformOn_real_singleton (Set.finite_Ico _ _), hc]
  split_ifs with h
  · have e : (fun ω => ((U ω).val : ℤ)) ⁻¹' {c} = {ω | U ω = (c : ZMod q)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · intro he
        rw [← he, Int.cast_natCast, ZMod.natCast_zmod_val]
      · intro he
        rw [he, ZMod.val_intCast, Int.emod_eq_of_lt h.1 h.2]
    have he := hu.2 (c : ZMod q)
    rw [S.probability, ZMod.card] at he
    rw [e]
    exact he
  · have e : (fun ω => ((U ω).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => h ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty]

-- P.M84161, lines 180–194 and P.M48730, lines 19–40.
-- Shifting the uniform interval proves equality on every event at once.
theorem integer_sample_law {z : ℝ} (hz : 0 ≤ z) :
    A.localMap (A.integerSample z 0) ∧ μ.map (A.integerSample z 0) = boxLaw z := by
  obtain ⟨U, hu, he⟩ := S.coordinate z hz
  rw [he]
  refine ⟨S.post hu.1 (fun x => (x.val : ℤ) + (-⌊Real.exp z⌋₊ : ℤ)), ?_⟩
  have hl : A.localMap fun ω => ((U ω).val : ℤ) := S.post hu.1 fun x => (x.val : ℤ)
  have e : (μ.map fun ω => ((U ω).val : ℤ)).map (· + (-⌊Real.exp z⌋₊ : ℤ)) =
      (remainderLaw (2 * ⌊Real.exp z⌋₊ + 1 : ℕ)).map (· + (-⌊Real.exp z⌋₊ : ℤ)) := by
    rw [uniform_representatives S hu]
  rw [Measure.map_map Measurable.of_discrete (S.measurable hl), remainderLaw,
    map_uniformOn_injective (Set.finite_Ico _ _) (add_left_injective _), Set.image_add_const_Ico] at e
  refine e.trans ?_
  rw [boxLaw, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
  congr 1
  ext x
  rw [Set.mem_Ico, Set.mem_Icc]
  omega

-- P.M43777, lines 67–84. Test the inequality on the preimage of each
-- event under the cast from integer representatives back to residues.
theorem couple_integer {q : ℕ} [NeZero q] {Z : A.Ω → ℤ} (hl : A.localMap Z) :
    ∃ E : A.Ω → ZMod q, A.uniform E ∧
      A.probability (fun ω => E ω ≠ (Z ω : ZMod q)) ≤
        variation (μ.map fun ω => Z ω % (q : ℤ)) (remainderLaw q) := by
  obtain ⟨U, hu⟩ := S.draw (ZMod q)
  have hv : A.localMap fun ω => (Z ω : ZMod q) := S.post hl fun x => (x : ZMod q)
  have hr : A.localMap fun ω => Z ω % (q : ℤ) := S.post hl (· % (q : ℤ))
  have hd : A.localMap fun ω => ((U ω).val : ℤ) := S.post hu.1 fun x => (x.val : ℤ)
  refine align_uniform S hu hv _ fun B => ?_
  rw [← uniform_representatives S hu, variation_comm, S.probability, S.probability]
  have h := (abs_sub_le_iff.1 (abs_sub_le_variation (μ.map fun ω => ((U ω).val : ℤ))
    (μ.map fun ω => Z ω % (q : ℤ)) {c | (c : ZMod q) ∈ B})).1
  rw [map_measureReal_apply (S.measurable hd) MeasurableSet.of_discrete,
    map_measureReal_apply (S.measurable hr) MeasurableSet.of_discrete] at h
  simpa [Set.preimage, ZMod.intCast_mod] using h

-- P.M19073, lines 32–49 and P.M48730, lines 42–50. We use Unit
-- only in the output. Evaluation at () identifies each tuple with one residue.
theorem sampling_of_experiment : A.sampling := by
  intro z q _
  by_cases hz : 0 ≤ z
  · obtain ⟨hl, hbox⟩ := integer_sample_law S hz
    obtain ⟨E, he, h⟩ := couple_integer S (q := q) hl
    refine ⟨fun _ => E, ⟨S.post he.1 (fun x (_ : Unit) => x), fun c => ?_⟩, fun _ => ?_⟩
    · have eq : (fun ω => (fun _ : Unit => E ω) = c) = (fun ω => E ω = c ()) := by
        funext ω
        exact propext ⟨fun h => congrFun h (), fun h => funext fun | () => h⟩
      rw [eq, he.2]
      simp
    · have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
      have bound := variation_remainder_le z hq
      rw [← hbox, Measure.map_map Measurable.of_discrete (S.measurable hl)] at bound
      simpa using h.trans bound
  · obtain ⟨E, hu⟩ := S.draw (Unit → ZMod q)
    exact ⟨fun i ω => E ω i, hu, fun h => (hz h).elim⟩

end

/-- Project the experiment out of a model without changing how it samples. -/
abbrev fromArithmetic (A : ArithmeticData) : Experiment where
  Ω := A.Ω
  localMap := A.localMap
  probability := A.probability
  integerSample := A.integerSample

abbrev SamplingLaws (A : ArithmeticData) [MeasurableSpace A.Ω] (μ : Measure A.Ω) : Prop :=
  Experiment.Laws (fromArithmetic A) μ

variable {A : ArithmeticData} [MeasurableSpace A.Ω] {μ : Measure A.Ω}
variable [IsProbabilityMeasure μ] (S : SamplingLaws A μ)

include S

theorem sampling_of_laws : Sampling A :=
  sampling_of_experiment (A := fromArithmetic A) S

-- P.M77876, lines 45–60, with the sampling premise discharged above.
theorem size_construction_of_sampling_laws
    (hc : A.heightBound 2000) (supply : ArithmeticSupply A)
    (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y)
    (lift : LevelLiftEstimate A) (first : FirstFamilyLaws A) (exchange : ExchangeLaw A) :
    SizeConstruction (CertifiedSizes A) :=
  size_construction hc supply degree_nn (sampling_of_laws S) lift first exchange

end RationalAbcReading.Preliminary.ResidueSampling
