import RationalAbc.TupleCoupling

/-!
# The finite-coordinate test used to obtain a lift

Reading edition of Alpöge–Anonymous–Claude, project 11.
P.M84161 tests arbitrary integer events against the uniform box law by
counting on a finite set of coordinates. A product-law calculation supplies
the exact count for the centered draw. P.M27798 also tests residue mismatch
on a common finite set of coordinates. Both comparisons hold with the same
probability on the full experiment.
-/

open MeasureTheory
noncomputable section
namespace RationalAbcReading.Preliminary.ResidueSampling

open Classical in
-- P.M84161:26–29. The denominator is a real number.
def boxFraction (z : ℝ) (S : Set ℤ) : ℝ :=
  (((Box.box z).filter (· ∈ S)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1)

def Experiment.BoxTest (X : Experiment) (J z : ℝ) (L : X.Ω → ℤ) : Prop :=
  X.localMap L ∧ ∀ S : Set ℤ, |X.probability (fun ω => L ω ∈ S) - boxFraction z S| ≤ J⁻¹ ^ 5

namespace Coordinates

-- P.M27058:19–21. Assign zero to the unobserved coordinates.
def countOn (I : Finset Index) (B : Outcome → Prop) : ℝ :=
  FiniteLaw.probability fun x => B (extend I x)

-- P.M17797:116–124
theorem probability_eq_countOn {I : Finset Index} {B : Outcome → Prop}
    (h : DependsOn B (I : Set Index)) : probability B = countOn I B := by
  have eq : (fun ω => B (extend I (read I ω))) = B := funext (extend_read h)
  have he := probability_read I (fun x => B (extend I x))
  rw [eq] at he
  exact he

-- P.M84161:26–29, 159–178 and P.M17797:44–46. Equality on the
-- coordinates in I is precisely the kernel condition in the source.
def FiniteBoxTest (J z : ℝ) (L : Outcome → ℤ) : Prop :=
  ∃ I : Finset Index, DependsOn L (I : Set Index) ∧
    ∀ S : Set ℤ, |countOn I (fun ω => L ω ∈ S) - boxFraction z S| ≤ J⁻¹ ^ 5

theorem finiteBoxTest_iff {J z : ℝ} {L : Outcome → ℤ} :
    FiniteBoxTest J z L ↔ experiment.BoxTest J z L := by
  have agree : ∀ {I : Finset Index}, DependsOn L (I : Set Index) → ∀ S : Set ℤ,
      probability (fun ω => L ω ∈ S) = countOn I (fun ω => L ω ∈ S) :=
    fun hI S => probability_eq_countOn fun _ _ e => by rw [hI e]
  constructor
  · rintro ⟨I, hI, h⟩
    refine ⟨⟨I, hI⟩, fun S => ?_⟩
    change |probability (fun ω => L ω ∈ S) - boxFraction z S| ≤ J⁻¹ ^ 5
    rw [agree hI S]
    exact h S
  · rintro ⟨⟨I, hI⟩, h⟩
    exact ⟨I, hI, fun S => by rw [← agree hI S]; exact h S⟩

-- P.M48730:21–40. Count the intersection of the event and the interval.
theorem boxLaw_event (z : ℝ) (S : Set ℤ) : (boxLaw z).real S = boxFraction z S := by
  classical
  have card : ((Box.box z).card : ℝ) = 2 * ⌊Real.exp z⌋ + 1 := by
    have := Int.card_Icc_of_le (a := -⌊Real.exp z⌋) (b := ⌊Real.exp z⌋)
      (by linarith [Int.floor_nonneg.2 (Real.exp_pos z).le])
    rw [Box.box, ← Int.cast_natCast, this]
    push_cast
    ring
  have inter : (Box.box z : Set ℤ) ∩ S = ((Box.box z).filter (· ∈ S) : Finset ℤ) := by
    ext x
    simp
  rw [boxFraction, Box.boxLaw_eq_uniformOn, uniformOn_real (Finset.finite_toSet _), inter,
    Set.ncard_coe_finset, Set.ncard_coe_finset, card]

-- P.M84161:179–195. The extra copy index l need not be zero.
theorem centered_law {z : ℝ} (hz : 0 ≤ z) (l : ℕ) :
    measure.map (centered z l) = boxLaw z := by
  have h : 0 < ⌊Real.exp z⌋₊ := Nat.floor_pos.2 (Real.one_le_exp hz)
  let U := residue (2 * ⌊Real.exp z⌋₊ + 1) l
  have hu : experiment.uniform U :=
    residue_uniform (q := 2 * ⌊Real.exp z⌋₊ + 1) (by omega) l
  have hl : IsLocal fun ω => ((U ω).val : ℤ) :=
    IsLocal.comp hu.1 fun x => (x.val : ℤ)
  have e : (measure.map fun ω => ((U ω).val : ℤ)).map (· + (-⌊Real.exp z⌋₊ : ℤ)) =
      (remainderLaw (2 * ⌊Real.exp z⌋₊ + 1 : ℕ)).map (· + (-⌊Real.exp z⌋₊ : ℤ)) := by
    rw [uniform_representatives laws hu]
  rw [Measure.map_map Measurable.of_discrete (IsLocal.measurable hl), remainderLaw,
    map_uniformOn_injective (Set.finite_Ico _ _) (add_left_injective _), Set.image_add_const_Ico] at e
  have hc : centered z l = fun ω => ((U ω).val : ℤ) + (-⌊Real.exp z⌋₊ : ℤ) := by
    funext ω
    exact sub_eq_add_neg _ _
  rw [hc]
  refine e.trans ?_
  rw [boxLaw, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
  congr 1
  ext x
  rw [Set.mem_Ico, Set.mem_Icc]
  omega

theorem centered_box_test {J z : ℝ} (hJ : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) :
    FiniteBoxTest J z (centered z l) := by
  refine finiteBoxTest_iff.2 ⟨centered_local z l, fun S => ?_⟩
  change |measure.real ((centered z l) ⁻¹' S) - boxFraction z S| ≤ _
  rw [← map_measureReal_apply (IsLocal.measurable (centered_local z l)) MeasurableSet.of_discrete,
    centered_law hz, boxLaw_event, sub_self, abs_zero]
  positivity

-- P.M84161:196–203. These two facts also hold without assuming z ≥ 0.
theorem centered_bound (z : ℝ) (l : ℕ) (ω : Outcome) : |(centered z l ω : ℝ)| ≤ Real.exp z := by
  have hlt := ZMod.val_lt (residue (2 * ⌊Real.exp z⌋₊ + 1) l ω)
  have hb : |centered z l ω| ≤ (⌊Real.exp z⌋₊ : ℤ) := by
    rw [centered, abs_le]
    omega
  exact le_trans (by exact_mod_cast hb) (Nat.floor_le (Real.exp_pos z).le)

theorem centered_depends (z : ℝ) (l : ℕ) :
    DependsOn (centered z l) (({index (2 * ⌊Real.exp z⌋₊ + 1) l} : Finset Index) : Set Index) :=
  fun _ _ h => by simp only [centered, residue, h (index (2 * ⌊Real.exp z⌋₊ + 1) l) (by simp)]

-- P.M27798:68–78. The two variables may start on different supports.
theorem finite_mismatch {q : ℕ} {E : Outcome → ZMod q} {L : Outcome → ℤ}
    (hE : IsLocal E) (hL : IsLocal L) :
    ∃ I : Finset Index, DependsOn E (I : Set Index) ∧ DependsOn L (I : Set Index) ∧
      countOn I (fun ω => E ω ≠ (L ω : ZMod q)) = probability (fun ω => E ω ≠ (L ω : ZMod q)) := by
  obtain ⟨I, hI, hI'⟩ := common_support hE hL
  exact ⟨I, hI, hI', (probability_eq_countOn fun _ _ e => by simp only [hI e, hI' e]).symm⟩

theorem canonical_box_test {A : ArithmeticData} (h : fromArithmetic A = experiment)
    {J z : ℝ} (hJ : 0 ≤ J) (hz : 0 ≤ z) :
    (fromArithmetic A).BoxTest J z (A.integerSample z 0) := by
  change (fromArithmetic A).BoxTest J z ((fromArithmetic A).integerSample z 0)
  rw [h]
  exact finiteBoxTest_iff.1 (centered_box_test hJ hz 0)

-- Evaluating a uniform Unit-indexed tuple at () preserves uniformity.
theorem uniform_unit {A : ArithmeticData} (h : fromArithmetic A = experiment)
    {Γ : Type} [Fintype Γ] {E : Unit → A.Ω → Γ}
    (hu : A.uniform fun ω i => E i ω) : A.uniform (E ()) := by
  refine ⟨post_of_coordinates h hu.1 (fun f => f ()), fun c => ?_⟩
  have eq : (fun ω => (fun i => E i ω) = fun _ => c) = (fun ω => E () ω = c) := by
    funext ω
    exact propext ⟨fun he => congrFun he (), fun he => funext fun | () => he⟩
  simpa [eq, Fintype.card_fun] using hu.2 (fun _ => c)

end Coordinates
end RationalAbcReading.Preliminary.ResidueSampling
