import RationalAbc.ResidueSampling
import Mathlib.Logic.Function.DependsOn
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure

/-!
# Finite observations on an infinite product

Coordinate (n, l) is a uniform draw from Fin (n + 2). The second index
gives infinitely many copies of the same experiment. To compare two local
maps we read the union of their coordinate sets. On that finite space the
product law assigns every point the same mass, so the permutation argument
in FiniteCoupling applies.

Reading edition of Alpöge–Anonymous–Claude, project 11. The index and outcome
types specialize the variable alphabet of P.M64137 to its pairs of naturals.
-/

open MeasureTheory
noncomputable section

namespace RationalAbcReading.Preliminary.ResidueSampling.Coordinates

-- P.M64137, lines 13–32 and P.M27058, lines 13–18
abbrev Index := ℕ × ℕ
abbrev Outcome := (n : Index) → Fin (n.1 + 2)

def measure : Measure Outcome :=
  Measure.infinitePi fun n : Index => (PMF.uniformOfFintype (Fin (n.1 + 2))).toMeasure

instance : IsProbabilityMeasure measure := by unfold measure; infer_instance

def probability (A : Outcome → Prop) : ℝ := measure.real {ω | A ω}

variable {Γ Δ : Type}

-- P.M27058, lines 25 and 28–29
def IsLocal (Z : Outcome → Γ) : Prop := ∃ I : Finset Index, DependsOn Z (I : Set Index)
abbrev Values (I : Finset Index) := (n : I) → Fin (n.val.1 + 2)
def read (I : Finset Index) (ω : Outcome) : Values I := fun n => ω n
def Uniform [Fintype Γ] (E : Outcome → Γ) : Prop :=
  IsLocal E ∧ ∀ c, probability (fun ω => E ω = c) = 1 / Fintype.card Γ

-- P.M64137, lines 48–49. The zeros outside I have no effect on a map
-- that depends only on I.
def extend (I : Finset Index) (x : Values I) : Outcome :=
  fun n => if h : n ∈ I then x ⟨n, h⟩ else 0

-- P.M17797, lines 17–27 and 50
theorem read_extend (I : Finset Index) (x : Values I) : read I (extend I x) = x :=
  funext fun n => dite_eq_left n.2

theorem extend_read {Z : Outcome → Γ} {I : Finset Index} (h : DependsOn Z (I : Set Index))
    (ω : Outcome) : Z (extend I (read I ω)) = Z ω :=
  h fun _ hn => dite_eq_left hn

theorem read_local (I : Finset Index) : IsLocal (read I) :=
  ⟨I, fun _ _ h => funext fun n => h n n.2⟩

theorem IsLocal.comp {Z : Outcome → Γ} (h : IsLocal Z) (f : Γ → Δ) : IsLocal (f ∘ Z) :=
  h.imp fun _ hI _ _ e => congrArg f (hI e)

-- P.M17797, lines 89–92
theorem common_support {Z : Outcome → Γ} {Z' : Outcome → Δ} (h : IsLocal Z) (h' : IsLocal Z') :
    ∃ I : Finset Index, DependsOn Z (I : Set Index) ∧ DependsOn Z' (I : Set Index) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, hJ⟩ := h'
  exact ⟨I ∪ J, hI.mono (by simp), hJ.mono (by simp)⟩

-- P.M17797, lines 94–101 and P.M60024, lines 14–18
theorem measurable_read (I : Finset Index) : Measurable (read I) :=
  Measurable.of_eval fun n => measurable_pi_apply n.val

theorem IsLocal.measurable [MeasurableSpace Γ] {Z : Outcome → Γ} (h : IsLocal Z) : Measurable Z := by
  obtain ⟨I, hI⟩ := h
  have eq : Z = (Z ∘ extend I) ∘ read I := funext fun ω => (extend_read hI ω).symm
  rw [eq]
  exact Measurable.of_discrete.comp (measurable_read I)

theorem read_singleton (I : Finset Index) (x : Values I) :
    (measure.map (read I)).real {x} = 1 / Fintype.card (Values I) := by
  have h : measure.map (read I) = _ := Measure.infinitePi_map_restrict _
  rw [h, measureReal_def, Measure.pi_singleton]
  simp [Values, ENNReal.toReal_prod, ENNReal.toReal_add]

-- P.M74183, lines 13–16
theorem read_uniform (I : Finset Index) : Uniform (read I) := by
  refine ⟨read_local I, fun c => ?_⟩
  rw [← read_singleton I c, map_measureReal_apply (measurable_read I) MeasurableSet.of_discrete]
  rfl

-- P.M17797, lines 116–124. Sum the singleton masses over the event.
theorem probability_read (I : Finset Index) (B : Values I → Prop) :
    probability (fun ω => B (read I ω)) = FiniteLaw.probability B := by
  classical
  have e : {ω | B (read I ω)} = read I ⁻¹' (Finset.univ.filter B : Finset (Values I)) := by
    ext ω
    simp
  rw [probability, e, ← map_measureReal_apply (measurable_read I) MeasurableSet.of_discrete,
    ← sum_measureReal_singleton]
  simp only [read_singleton, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rfl

-- P.M13429, line 88. An equivalence preserves singleton probabilities.
theorem Uniform.equiv [Fintype Γ] [Fintype Δ] {E : Outcome → Γ} (h : Uniform E)
    (e : Γ ≃ Δ) : Uniform (e ∘ E) := by
  refine ⟨h.1.comp e, fun c => ?_⟩
  simpa only [Function.comp_apply, ← e.eq_symm_apply, Fintype.card_congr e] using
    h.2 (e.symm c)

-- P.M27058, lines 73–74
def index (q l : ℕ) : Index := (q - 2, l)
def residue (q l : ℕ) (ω : Outcome) : ZMod q := ((ω (index q l) : ℕ) : ZMod q)

-- P.M70893, lines 28–40. With one outcome the empty coordinate set works.
-- In every larger cardinality, avoid all second indices already in use.
theorem card_singleton {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (Values {index q l}) = q := by
  rw [Fintype.card_pi, Finset.prod_coe_sort {index q l} fun n => Fintype.card (Fin (n.1 + 2)),
    Finset.prod_singleton, Fintype.card_fin]
  exact Nat.sub_add_cancel hq

theorem fresh_support (I : Finset Index) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset Index, Disjoint I J ∧ Fintype.card (Values J) = q := by
  rcases (Nat.succ_le_of_lt hq).eq_or_lt with rfl | hq
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp [Values]⟩
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨{index q l}, Finset.disjoint_singleton_right.2 fun h =>
    hl (Finset.mem_image_of_mem Prod.snd h), card_singleton hq l⟩

-- P.M70893, lines 42–46. Express equality of the kernels pointwise.
theorem fresh_draw (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset Index) :
    ∃ (E : Outcome → Γ) (J : Finset Index), Disjoint I J ∧ Uniform E ∧
      ∀ ω ω', E ω = E ω' ↔ read J ω = read J ω' := by
  obtain ⟨J, hd, card⟩ := fresh_support I (Fintype.card_pos (α := Γ))
  let e := Fintype.equivOfCardEq card
  exact ⟨e ∘ read J, J, hd, (read_uniform J).equiv e, fun _ _ => e.injective.eq_iff⟩

-- P.M32900, lines 30–34
def finResidue (q : ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun a := ((a : ℕ) : ZMod q)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv a := Fin.ext (ZMod.val_cast_of_lt a.2)
  right_inv x := ZMod.natCast_zmod_val x

-- P.M11481, lines 14–22. Here we use the one-coordinate marginal of
-- the product measure directly, instead of projecting a Unit-indexed tuple.
theorem coordinate_uniform (n : Index) : Uniform (fun ω : Outcome => ω n) := by
  refine ⟨⟨{n}, fun _ _ h => h n (by simp)⟩, fun c => ?_⟩
  have h : measure.map (fun ω => ω n) = _ := Measure.infinitePi_map_eval _ n
  change measure.real ((fun ω : Outcome => ω n) ⁻¹' {c}) = _
  rw [← map_measureReal_apply (measurable_pi_apply n) MeasurableSet.of_discrete, h,
    measureReal_def]
  simp [ENNReal.toReal_add]

theorem residue_uniform {q : ℕ} [NeZero q] (hq : 2 ≤ q) (l : ℕ) : Uniform (residue q l) := by
  let e : Fin ((index q l).1 + 2) ≃ ZMod q :=
    (finCongr (Nat.sub_add_cancel hq)).trans (finResidue q)
  exact (coordinate_uniform (index q l)).equiv e

-- P.M84161, lines 17, 30–31 and 202–203
def centered (z : ℝ) (l : ℕ) (ω : Outcome) : ℤ :=
  ((residue (2 * ⌊Real.exp z⌋₊ + 1) l ω).val : ℤ) - ⌊Real.exp z⌋₊

theorem centered_local (z : ℝ) (l : ℕ) : IsLocal (centered z l) :=
  ⟨{index (2 * ⌊Real.exp z⌋₊ + 1) l}, fun _ _ h => by
    simp only [centered, residue, h (index (2 * ⌊Real.exp z⌋₊ + 1) l) (by simp)]⟩

abbrev experiment : Experiment where
  Ω := Outcome
  localMap := IsLocal
  probability := probability
  integerSample := centered

/-- All six requirements of the coupling construction follow from the product law. -/
theorem laws : Experiment.Laws experiment measure where
  probability _ := rfl
  measurable h := IsLocal.measurable h
  post h g := IsLocal.comp h g
  draw := by
    intro Γ inst inhabitedΓ
    obtain ⟨E, _, _, hu, _⟩ := fresh_draw Γ ∅
    exact ⟨E, hu⟩
  joint := by
    intro Γ U V hu hv
    obtain ⟨I, hU, hV⟩ := common_support hu hv
    exact ⟨Values I, inferInstance, read I, U ∘ extend I, V ∘ extend I, read_local I,
      probability_read I, funext fun ω => (extend_read hU ω).symm,
      funext fun ω => (extend_read hV ω).symm⟩
  coordinate z hz := by
    have h : 0 < ⌊Real.exp z⌋₊ := Nat.floor_pos.2 (Real.one_le_exp hz)
    exact ⟨residue (2 * ⌊Real.exp z⌋₊ + 1) 0, residue_uniform (q := 2 * ⌊Real.exp z⌋₊ + 1) (by omega) 0, by
      funext ω
      simp only [centered, sub_eq_add_neg]⟩

-- P.M48730, lines 19–40
theorem centered_variation {z : ℝ} (hz : 0 ≤ z) :
    variation (measure.map (centered z 0)) (boxLaw z) ≤ 0 := by
  have h : measure.map (centered z 0) = boxLaw z := (integer_sample_law laws hz).2
  simp only [h, variation_self, le_refl]

-- P.M48730, lines 42–50. No arithmetic model enters the conclusion.
theorem sample (z : ℝ) (q : ℕ) [NeZero q] :
    ∃ E : Unit → Outcome → ZMod q, (Uniform fun ω α => E α ω) ∧
      (0 ≤ z → (probability fun ω => ∃ α, E α ω ≠ (centered z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z) :=
  sampling_of_experiment laws z q

/-- A model using these four concrete definitions needs no separate sampling input. -/
theorem sampling {A : ArithmeticData} (h : fromArithmetic A = experiment) : Sampling A := by
  change (fromArithmetic A).sampling
  rw [h]
  exact sampling_of_experiment laws

theorem size_construction_of_coordinates {A : ArithmeticData} (h : fromArithmetic A = experiment)
    (hc : A.heightBound 2000) (supply : ArithmeticSupply A)
    (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y)
    (lift : LevelLiftEstimate A) (first : FirstFamilyLaws A) (exchange : ExchangeLaw A) :
    SizeConstruction (CertifiedSizes A) :=
  size_construction hc supply degree_nn (sampling h) lift first exchange

/-- The same identification gives the local composition rule used in selection. -/
theorem post_of_coordinates {A : ArithmeticData} (h : fromArithmetic A = experiment) :
    ∀ {Γ Δ : Type} {f : A.Ω → Γ}, A.localMap f → ∀ g : Γ → Δ, A.localMap (g ∘ f) := by
  change ∀ {Γ Δ : Type} {f : (fromArithmetic A).Ω → Γ}, (fromArithmetic A).localMap f →
    ∀ g : Γ → Δ, (fromArithmetic A).localMap (g ∘ f)
  rw [h]
  exact laws.post

end RationalAbcReading.Preliminary.ResidueSampling.Coordinates
