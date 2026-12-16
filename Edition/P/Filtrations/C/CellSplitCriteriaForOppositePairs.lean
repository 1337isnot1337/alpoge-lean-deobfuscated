/- Reading edition
For an opposite pair of filtrations, gives valuation criteria for when an element splits
into its parts above and below each level, and shows these elements form a sublattice
closed under reparametrization.
-/

module

public import P.Filtrations.O.OppositeFiltrationCharacterization

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.Filtration2.FiltrationGeometry
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

variable {x x' : Filtration2 L}

theorem compatible_iff_inner_add_eq_zero (h : IsOpposite x x') (z : Filtration2 L) : CancelsOnSteps x x' z ↔ pairing2 z x + pairing2 z x' = 0 := by
  set d : ℝ → ℝ := fun a => pairing2 (indicator2 (z.step a)) x + pairing2 (indicator2 (z.step a)) x'
  have e : (fun a => pairing2 (indicator2 (z.step a)) x - (if a ≤ 0 then x.mean2 else 0)) +
      (fun a => pairing2 (indicator2 (z.step a)) x' - if a ≤ 0 then x'.mean2 else 0) =ᵐ[volume] d :=
    ae_of_all _ fun a => by simp only [Pi.add_apply, d, firstMoment_eq_neg h]; split_ifs <;> ring
  have hi : Integrable d := ((integrable_centered_inner_step z x).add (integrable_centered_inner_step z x')).congr e
  have he : pairing2 z x + pairing2 z x' = ∫ a, d a := by
    rw [inner_eq_integral_centered_step z x, inner_eq_integral_centered_step z x',
      ← integral_add (integrable_centered_inner_step z x) (integrable_centered_inner_step z x')]
    exact integral_congr_ae e
  rw [he]
  constructor
  · intro hk
    rw [show d = fun _ => 0 from funext hk, integral_zero]
  · intro h0 a
    exact eq_of_ae_eq_of_tendsto_left (ae_eq_of_ae_le_integral_ge hi (integrable_zero ℝ ℝ volume)
      (ae_of_all _ fun a => inner_add_nonpos_of_box_eq_zero h _) (by simp [h0]))
      ((tendsto_gram_indicator_step_left z x a).add (tendsto_gram_indicator_step_left z x' a)) tendsto_const_nhds

private theorem gram_boolIndicator_add_eq_integral (x x' : Filtration2 L) (S : L) :
    Integrable (fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) ∧
    pairing2 (indicator2 S) x + pairing2 (indicator2 S) x' =
      ∫ a, (val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S) := by
  have h1 := integrable_centered_val_inf_step S x
  have h2 : Integrable fun a => val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0 :=
    (integrable_centered_val_inf_step S x').comp_neg
  have hae : (fun a => (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) +
      (val (S ⊓ x'.step (-a)) - if -a ≤ 0 then val S else 0)) =ᵐ[volume]
      fun a => val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S := by
    filter_upwards [(Set.countable_singleton (0 : ℝ)).ae_notMem volume] with a ha
    rcases (show a ≠ 0 from ha).lt_or_gt with h0 | h0 <;> split_ifs <;> linarith
  refine ⟨(h1.add h2).congr hae, ?_⟩
  rw [inner_indicator_eq_integral S x, inner_indicator_eq_integral S x',
    ← integral_neg_eq_self (fun b => val (S ⊓ x'.step b) - if b ≤ 0 then val S else 0) volume,
    ← integral_add h1 h2]
  exact integral_congr_ae hae

private theorem val_sup_inf_steps_of_no_atom (h : IsOpposite x x') (S : L) {a : ℝ} (ha : x.extendedGroupLaw {a} = 0) :
    val (S ⊓ x.step a ⊔ S ⊓ x'.step (-a)) = val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  have hdis : S ⊓ x.step a ⊓ (S ⊓ x'.step (-a)) = ⊥ :=
    eq_bot_iff.2 ((inf_le_inf inf_le_right inf_le_right).trans (isCompl_step_of_no_atom2 h ha).inf_eq_bot.le)
  have := ValuedLattice.val_sup_add_val_inf2 (S ⊓ x.step a) (S ⊓ x'.step (-a))
  rw [hdis, CompleteValuedLattice.val_bot] at this
  linarith

theorem isCellSplit_iff_val_le (h : IsOpposite x x') (S : L) :
    IsCellSplit x x' S ↔ ∀ a, val S ≤ val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) := by
  obtain ⟨hi, he⟩ := gram_boolIndicator_add_eq_integral x x' S
  have hle : ∀ᵐ a, val (S ⊓ x.step a) + val (S ⊓ x'.step (-a)) - val S ≤ 0 := by
    filter_upwards [ae_law_singleton_zero x] with a ha
    linarith [val_sup_inf_steps_of_no_atom h S ha, ValuedLattice.strict.monotone
      (sup_le inf_le_left inf_le_left : S ⊓ x.step a ⊔ S ⊓ x'.step (-a) ≤ S)]
  unfold IsCellSplit
  rw [he]
  constructor
  · intro h0 a
    have hae := ae_eq_of_ae_le_integral_ge hi (integrable_zero ℝ ℝ volume) hle (by simp [h0])
    refine le_of_ae_le_of_tendsto_left (a := a) (f := fun _ => val S)
      (g := fun b => val (S ⊓ x.step b) + val (S ⊓ x'.step (-a))) ?_ tendsto_const_nhds
      ((tendsto_val_inf_step_left S x a).add tendsto_const_nhds)
    filter_upwards [hae] with b (hb : _ = (0 : ℝ)) hba
    have := ValuedLattice.strict.monotone (inf_le_inf_left S (x'.anti (show -a ≤ -b by linarith)))
    linarith
  · intro hWitness
    exact integral_eq_zero_of_ae (hle.mono fun a ha => le_antisymm ha (sub_nonneg.2 (hWitness a)))

theorem isCellSplit_iff (h : IsOpposite x x') (S : L) : IsCellSplit x x' S ↔
    ∀ a, x.extendedGroupLaw {a} = 0 → S = (S ⊓ x.step a) ⊔ (S ⊓ x'.step (-a)) := by
  constructor
  · intro hS a ha
    have hWitness := (isCellSplit_iff_val_le h S).1 hS a
    rw [← val_sup_inf_steps_of_no_atom h S ha] at hWitness
    exact (eq_of_le_of_not_lt (sup_le inf_le_left inf_le_left) fun hlt =>
      (ValuedLattice.strict hlt).not_ge hWitness).symm
  · intro hS
    refine ((gram_boolIndicator_add_eq_integral x x' S).2.trans (integral_eq_zero_of_ae ?_) :)
    filter_upwards [ae_law_singleton_zero x] with a ha
    rw [← val_sup_inf_steps_of_no_atom h S ha, ← hS a ha, sub_self]; rfl

theorem isCellSplit_sup_inf (h : IsOpposite x x') {S T : L} (hS : IsCellSplit x x' S)
    (hT : IsCellSplit x x' T) : IsCellSplit x x' (S ⊔ T) ∧ IsCellSplit x x' (S ⊓ T) := by
  have h1 := inner_indicator_supermodular x S T
  have h2 := inner_indicator_supermodular x' S T
  have h3 := inner_add_nonpos_of_box_eq_zero h (indicator2 (S ⊔ T))
  have h4 := inner_add_nonpos_of_box_eq_zero h (indicator2 (S ⊓ T))
  unfold IsCellSplit at *
  constructor <;> linarith

theorem compatible_elements_closed (h : IsOpposite x x') : IsCellSplit x x' ⊥ ∧ IsCellSplit x x' ⊤ ∧
    SupClosed {S | IsCellSplit x x' S} ∧ InfClosed {S | IsCellSplit x x' S} ∧
    ValuedLattice.valClosure {S | IsCellSplit x x' S} ⊆ {S | IsCellSplit x x' S} := by
  refine ⟨(isCellSplit_iff h ⊥).2 fun a _ => by simp,
    (isCellSplit_iff h ⊤).2 fun a ha => by rw [top_inf_eq, top_inf_eq, (isCompl_step_of_no_atom2 h ha).sup_eq_top],
    fun S hS T hT => (isCellSplit_sup_inf h hS hT).1, fun S hS T hT => (isCellSplit_sup_inf h hS hT).2,
    fun S hS => ?_⟩
  change ∀ ε > 0, ∃ b ∈ {S | IsCellSplit x x' S}, ValuedLattice.dist2 S b < ε at hS
  show pairing2 (indicator2 S) x + pairing2 (indicator2 S) x' = 0
  have key : ∀ ε ∈ Ioi (0 : ℝ), |pairing2 (indicator2 S) x + pairing2 (indicator2 S) x'| ≤ (norm2 x + norm2 x') * √ε := by
    intro ε hε
    obtain ⟨T, hT, hd⟩ := hS ε hε
    have hT : pairing2 (indicator2 T) x + pairing2 (indicator2 T) x' = 0 := hT
    have hs := Real.sqrt_le_sqrt hd.le
    have := mul_le_mul_of_nonneg_left hs (normOf_nonneg x)
    have := mul_le_mul_of_nonneg_left hs (normOf_nonneg x')
    obtain ⟨a1, a2⟩ := abs_le.1 (abs_inner_indicator_sub_le S T x)
    obtain ⟨b1, hAbsUpper⟩ := abs_le.1 (abs_inner_indicator_sub_le S T x')
    exact abs_le.2 ⟨by linarith, by linarith⟩
  exact abs_nonpos_iff.1 (ge_of_tendsto (((continuous_const.mul Real.continuous_sqrt).tendsto' 0 0
    (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall key))

theorem compatible_element_comp (h : IsOpposite x x') (φ : ℝ → ℝ) (hφ : MonotoneWithLinearGrowth φ) (hφ' : MonotoneWithLinearGrowth fun a => -φ (-a))
    {S : L} (hS : IsCellSplit x x' S) : IsCellSplit (Filtration2.comp φ hφ x) (Filtration2.comp _ hφ' x') S := by
  rw [isCellSplit_iff_val_le (isOpposite_comp_reflected h φ hφ hφ')]
  intro a
  have key : ∀ A B : L, (∀ b, a ≤ φ b → x.step b ≤ A) → (∀ c, φ c ≤ a → x'.step (-c) ≤ B) →
      val S ≤ val (S ⊓ A) + val (S ⊓ B) := by
    intro A B hA hB
    by_cases imported_bound_spec : ∀ b, a ≤ φ b
    · rw [inf_eq_left.2 (le_top.trans (x.top.ge.trans (iSup_le fun b => hA b (imported_bound_spec b))))]
      linarith [val_nonneg (S ⊓ B)]
    by_cases hnone : ∀ b, φ b < a
    · rw [inf_eq_left.2 (show S ≤ B from le_top.trans (x'.top.ge.trans
        (iSup_le fun b => by simpa using hB (-b) (hnone (-b)).le)))]
      linarith [val_nonneg (S ⊓ A)]
    push Not at imported_bound_spec hnone
    obtain ⟨hLeftBound, hRightBound⟩ := imported_bound_spec
    obtain ⟨b1, hb1⟩ := hnone
    have hbdd : BddBelow {b | a ≤ φ b} := ⟨hLeftBound, fun t (ht : a ≤ φ t) =>
      not_lt.1 fun hlt => by linarith [hφ.mono hlt.le]⟩
    set t := sInf {b | a ≤ φ b}
    have hWitness := (isCellSplit_iff_val_le h S).1 hS
    by_cases ht : a ≤ φ t
    · refine (le_of_ae_le_of_tendsto_left (a := t) (f := fun _ => val S)
        (g := fun c => val (S ⊓ x.step c) + val (S ⊓ B)) (Eventually.of_forall fun c hc => ?_)
        tendsto_const_nhds ((tendsto_val_inf_step_left S x t).add tendsto_const_nhds)).trans ?_
      · have hc' : φ c ≤ a := le_of_not_gt fun h' => (csInf_le hbdd (h'.le : a ≤ φ c)).not_gt hc
        linarith [hWitness c, ValuedLattice.strict.monotone (inf_le_inf_left S (hB c hc'))]
      · linarith [ValuedLattice.strict.monotone (inf_le_inf_left S (hA _ ht))]
    · refine (le_of_ae_le_of_tendsto_left (a := -t) (f := fun _ => val S)
        (g := fun c => val (S ⊓ A) + val (S ⊓ x'.step c)) (Eventually.of_forall fun c hc => ?_)
        tendsto_const_nhds (tendsto_const_nhds.add (tendsto_val_inf_step_left S x' (-t)))).trans ?_
      · obtain ⟨t', ht', htc⟩ := exists_lt_of_csInf_lt ⟨b1, hb1⟩ (show t < -c by linarith)
        have := hWitness (-c)
        rw [neg_neg] at this
        linarith [ValuedLattice.strict.monotone (inf_le_inf_left S (hA _ (ht'.trans (hφ.mono htc.le))))]
      · linarith [ValuedLattice.strict.monotone (inf_le_inf_left S (hB _ (not_le.1 ht).le))]
  rw [step_comp, step_comp]
  refine key _ _ (fun b hb => le_iSup₂_of_le b hb le_rfl)
    (fun c hc => le_iSup₂_of_le (-c) (by simpa using hc) le_rfl)

end AuxiliaryTheory.Filtration2.FiltrationGeometry
