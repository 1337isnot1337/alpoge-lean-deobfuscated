/- Reading edition
Constructs a supporting filtration for an upper semicontinuous supermodular degree under a
norm bound and proves lower semicontinuity and finite-step approximation for its
integrated defect.
-/

module

public import P.Auxiliary.O.OppositeFiltrationsAndMetricMaps
import P.Auxiliary.D.DegreeRepresentationByFiltration
import P.Auxiliary.L.LowerSemicontinuousFiltrationCosts
import P.Auxiliary.C.CATZeroProjectionsAndBarycentersPart2
import P.Auxiliary.C.CompleteCATZeroProductsAndRescaling

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace Filtration2
variable {L : Type*} [CompleteValuedLattice L]
open MetricCone
def IsSupportingFiltration (deg : L → EReal) (h : Filtration2 L) : Prop :=
  (∀ S, deg S ≤ (pairing2 (indicator2 S) h : ℝ)) ∧ ∀ a, deg (h.step a) = (pairing2 (indicator2 (h.step a)) h : ℝ)
structure DegreeAxioms (deg : L → EReal) : Prop where
  bot : deg ⊥ = 0
  top : deg ⊤ ≠ ⊥
  ne_top : ∀ a, deg a ≠ ⊤
  sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)
  upperSemicontinuous2 : @UpperSemicontinuous L _ (ValuedLattice.toMetricSpace2 (L := L)).toUniformSpace.toTopologicalSpace _ deg
private theorem DegreeAxioms.exists_finite_degree_sublattice {deg : L → EReal} (hd : DegreeAxioms deg) : ∃ P : Sublattice L, (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧
    ∀ a ∈ P, ∀ b ∈ P, (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have fin : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := fun a b ha hb =>
    EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (hd.sup a b))
  refine ⟨⟨{S | deg S ≠ ⊥}, fun a ha b hb => (fin a b ha hb).1, fun a ha b hb => (fin a b ha hb).2⟩,
    fun _ => .rfl, fun a ha b hb => ?_⟩
  have := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).1, ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).2] at this
  exact_mod_cast this
private theorem DegreeAxioms.le_of_approx {deg : L → EReal} (hd : DegreeAxioms deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, ValuedLattice.dist2 S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) : (c : EReal) ≤ deg T := by
  let _ := ValuedLattice.toMetricSpace2 (L := L)
  by_contra! lt
  obtain ⟨c', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨δ, hδ, controlled_approx_of_same_point⟩ := Metric.eventually_nhds_iff.1 (hd.upperSemicontinuous2 T c' h₁)
  obtain ⟨S, h₃, h₄⟩ := h (min δ (c - c')) (lt_min hδ (sub_pos.2 (EReal.coe_lt_coe_iff.1 h₂)))
  have := EReal.coe_lt_coe_iff.1 (h₄.trans (controlled_approx_of_same_point (h₃.trans_le (min_le_left _ _))))
  linarith [min_le_right δ (c - c')]
theorem DegreeAxioms.exists_supportingFiltration {deg : L → EReal} (hd : DegreeAxioms deg) (B : ℝ) (hB : ∀ x : Filtration2 L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → integratedDegree (fun S => (deg S).toReal) x ≤ B * norm2 x) :
    ∃ h : Filtration2 L, IsSupportingFiltration deg h ∧ norm2 h ≤ |B| := by
  obtain ⟨P, mem, sup⟩ := hd.exists_finite_degree_sublattice
  have coe : ∀ S ∈ P, ((deg S).toReal : EReal) = deg S := fun S hS => EReal.coe_toReal (hd.ne_top S) ((mem S).1 hS)
  have hB' : ∀ x : Filtration2 L, (Set.range x.step).Finite → (∀ a, x.step a ∈ P) →
      integratedDegree (fun S => (deg S).toReal) x ≤ B * norm2 x := fun x hx hx' => hB x hx fun a => (mem _).1 (hx' a)
  have bot : ⊥ ∈ P := (mem _).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (mem _).2 hd.top
  have h0 : (deg ⊥).toReal = 0 := by simp [hd.bot]
  have real : FiltrationCost.DegreeConditions P fun S => (deg S).toReal := by
    refine ⟨bot, top, h0, sup, fun T c controlled_approx_of_same_point => ?_, |B| * √(mass2 L), fun S hS => ?_⟩
    · have le : (c : EReal) ≤ deg T := hd.le_of_approx fun ε hε =>
        let ⟨S, hS, h₁, h₂⟩ := controlled_approx_of_same_point ε hε
        ⟨S, h₁, (EReal.coe_lt_coe_iff.2 h₂).trans_eq (coe S hS)⟩
      have hT : T ∈ P := (mem T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) le)
      exact ⟨hT, EReal.coe_le_coe_iff.1 (le.trans_eq (coe T hT).symm)⟩
    · exact (FiltrationCost.deg_le_bound_mul_sqrt h0 bot top hB' hS).trans (mul_le_mul (le_abs_self B)
        (Real.sqrt_le_sqrt (val_le_total S)) (Real.sqrt_nonneg _) (abs_nonneg B))
  obtain ⟨h, le, eq, norm⟩ := real.exists_filtration_ultralimit hB'
  refine ⟨h, ⟨fun S => ?_, fun a => by rw [← (eq a).2, coe _ (eq a).1]⟩, norm⟩
  rcases eq_or_ne (deg S) ⊥ with e | e
  · rw [e]; exact bot_le
  · exact (coe S ((mem S).2 e)).ge.trans (EReal.coe_le_coe_iff.2 (le S ((mem S).2 e)))
private theorem sum_coe_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]
theorem exists_supportingFiltration (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (upperSemicontinuous2 : @UpperSemicontinuous L _ (ValuedLattice.toMetricSpace2 (L := L)).toUniformSpace.toTopologicalSpace _ deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : Filtration2 L), Antitone S →
      (∀ z, pairing2 z x = ∑ i, w i * pairing2 z (indicator2 (S i)) - c * z.mean2) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * norm2 x : ℝ)) :
    ∃ h : Filtration2 L, IsSupportingFiltration deg h := by
  refine (DegreeAxioms.exists_supportingFiltration ⟨h0, h1, hT, sup, upperSemicontinuous2⟩ B fun x fin hx => ?_).imp fun _ => And.left
  obtain ⟨n, β, hβ, top, chain⟩ := exists_finite_step_representation fin
  let w : Fin (n + 1) → ℝ≥0 := Fin.cons (β 0).toNNReal fun i => (β i.succ - β i.castSucc).toNNReal
  have sum : ∀ f : L → ℝ, f ⊥ = 0 →
      integratedDegree f x = ∑ i, w i * f (x.step (β i)) - (-β 0).toNNReal * f ⊤ := fun f hf => by
    rw [FiltrationCost.integratedDegree_eq_sum_of_breakpoints hβ top chain fin hf, Fin.sum_univ_succ, top]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Real.coe_toNNReal',
      fun i : Fin n => max_eq_left (sub_nonneg.2 (hβ i.castSucc_lt_succ).le)]
    linear_combination -f ⊤ * max_zero_sub_max_neg_zero_eq_self (β 0)
  have key := hB (n + 1) (fun i => x.step (β i)) w (-β 0).toNNReal x (x.anti.comp_monotone hβ.monotone) fun z => by
    rw [inner_comm, inner_eq_indicator_extension, sum _ (FiltrationCost.gram_indicator_bot z), inner_indicator_top]
    simp only [inner_comm z]
  rw [sum _ (by simp [h0]), ← EReal.coe_le_coe_iff]
  refine le_of_eq_of_le ?_ key
  rw [EReal.coe_sub, ← sum_coe_ereal, EReal.coe_mul, EReal.coe_toReal (hT _) h1]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, EReal.coe_toReal (hT _) (hx _)])
def sectionMassDefect (deg : L → EReal) (h x : Filtration2 L) : ℝ≥0∞ :=
  ∫⁻ a, (((pairing2 (indicator2 (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg otherDegree : L → EReal} {h h' : Filtration2 L}
theorem IsSupportingFiltration.state_comparison_of_same_subset (H : IsSupportingFiltration deg h)
    (upperSemicontinuous2 : @UpperSemicontinuous L _ (ValuedLattice.toMetricSpace2 (L := L)).toUniformSpace.toTopologicalSpace _ deg) :
    deg ⊤ = (h.mean2 : ℝ) := by
  let _ := ValuedLattice.toMetricSpace2 (L := L)
  refine le_antisymm (inner_indicator_top h ▸ H.1 ⊤) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  have d1 : Tendsto (fun n : ℕ => ValuedLattice.dist2 (h.step (-n)) ⊤) atTop (𝓝 0) := by
    simpa only [ValuedLattice.valDist_of_le le_top, mass2, sub_self] using (tendsto_val_step_neg_nat h).const_sub (mass2 L)
  have lim : Tendsto (fun n : ℕ => pairing2 (indicator2 (h.step (-n))) h) atTop (𝓝 h.mean2) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => inner_indicator_top h ▸ abs_inner_indicator_sub_le (h.step (-n)) ⊤ h) ?_)
    simpa using d1.sqrt.const_mul (norm2 h)
  refine le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp lim) ?_
  filter_upwards [(tendsto_iff_dist_tendsto_zero.2 d1).eventually (upperSemicontinuous2 ⊤ c hc)] with n hn
  exact (H.2 _).ge.trans hn.le
private theorem sub_toENNReal_le_ofReal_iff {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simp [-EReal.coe_sub]
  | top => simp
  | coe g => rw [← EReal.coe_sub, EReal.real_coe_toENNReal, ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff,
      sub_le_comm]
private theorem IsSupportingFiltration.step_defect_properties (hd : DegreeAxioms deg) (H : IsSupportingFiltration deg h) :
    FiltrationCost.IsAdmissibleCost fun S => (((pairing2 (indicator2 S) h : ℝ) : EReal) - deg S).toENNReal := by
  refine ⟨by simp [FiltrationCost.gram_indicator_bot, hd.bot], by simp [H.state_comparison_of_same_subset hd.upperSemicontinuous2, inner_indicator_top], ?_⟩
  let _ := ValuedLattice.toMetricSpace2 (L := L)
  have cont : Continuous fun S : L => pairing2 (indicator2 S) h := continuous_iff_continuousAt.2 fun T => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun S => abs_inner_indicator_sub_le S T h) ?_)
    have lim : Tendsto (fun S => ValuedLattice.dist2 S T) (𝓝 T) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
    simpa using lim.sqrt.const_mul (norm2 h)
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => ?_
  induction c with
  | top => simp
  | coe r =>
    convert (upperSemicontinuous_iff_IsClosed_hypograph.1 hd.upperSemicontinuous2).preimage
      (continuous_id.prodMk (continuous_coe_real_ereal.comp (cont.sub (continuous_const (y := (r : ℝ)))))) using 1
    ext S
    simpa using sub_toENNReal_le_ofReal_iff r.coe_nonneg
theorem IsSupportingFiltration.lowerSemicontinuous_integratedDefect (hd : DegreeAxioms deg) (H : IsSupportingFiltration deg h) : LowerSemicontinuous (sectionMassDefect deg h) :=
  (H.step_defect_properties hd).lowerSemicontinuous_filtration_cost
theorem IsSupportingFiltration.exists_finite_steps_defect_le (hd : DegreeAxioms deg) (H : IsSupportingFiltration deg h) (x : Filtration2 L) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Filtration2 L, (Set.range y.step).Finite ∧ (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ sectionMassDefect deg h y ≤ sectionMassDefect deg h x := (H.step_defect_properties hd).exists_finite_range_approx_cost_le x hε
end Filtration2

end AuxiliaryTheory
