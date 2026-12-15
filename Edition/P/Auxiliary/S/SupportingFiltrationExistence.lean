/- Reading edition
Proves that a supermodular, upper semicontinuous degree function on a valued lattice
admits a supporting filtration of bounded norm, and studies the lower semicontinuous mass
defect attached to it.
-/

module

public import P.Auxiliary.F.FiltrationPairingAndOpposites
import P.Auxiliary.M.MaximalFiltrationForDegreeFunctions
import P.Auxiliary.L.LowerSemicontinuousFiltrationCost
import P.Auxiliary.C.CatZeroProjectionProperties
import P.Auxiliary.C.CatZeroProductsAndRescaling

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
  hUpperSemicont : @UpperSemicontinuous L _ (ValuedLattice.metricSpace2 (L := L)).toUniformSpace.toTopologicalSpace _
    deg

private theorem upper_semicontinuous_degree_aux {deg : L → EReal}
    (hUpperSemicont : @UpperSemicontinuous L _ (ValuedLattice.metricSpace2 (L := L)).toUniformSpace.toTopologicalSpace _
      deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, ValuedLattice.dist2 S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) :
    (c : EReal) ≤ deg T := by
  let _ := ValuedLattice.metricSpace2 (L := L)
  by_contra! hlt
  obtain ⟨r, hr1, hRealLtUpper⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hUpperSemicont T r hr1)
  obtain ⟨S, hS, hIndexWeightEq⟩ := h (min δ (c - r)) (lt_min hδ (sub_pos.2 (mod_cast hRealLtUpper)))
  have : c - min δ (c - r) < r := mod_cast hIndexWeightEq.trans (hball (hS.trans_le (min_le_left _ _)))
  linarith [min_le_right δ (c - r)]

private theorem DegreeAxioms.exists_finite_degree_sublattice {deg : L → EReal} (hd : DegreeAxioms deg) : ∃ P : Sublattice L,
    (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧ ∀ a ∈ P, ∀ b ∈ P,
      (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have key : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := by
    intro a b ha hb
    constructor <;> intro h0 <;> simpa [h0, ha, hb] using hd.sup a b
  refine ⟨{ carrier := {S | deg S ≠ ⊥}
            supClosed' := fun a ha b hb => (key a b ha hb).1
            infClosed' := fun a ha b hb => (key a b ha hb).2 }, fun S => Iff.rfl,
    fun a ha b hb => ?_⟩
  obtain ⟨hs, hi⟩ := key a b ha hb
  have h' := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) hs, ← EReal.coe_toReal (hd.ne_top _) hi] at h'
  exact_mod_cast h'

theorem DegreeAxioms.exists_supportingFiltration {deg : L → EReal} (hd : DegreeAxioms deg) (B : ℝ)
    (hB : ∀ x : Filtration2 L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → integratedDegree (fun S => (deg S).toReal) x ≤ B * norm2 x) :
    ∃ h : Filtration2 L, IsSupportingFiltration deg h ∧ norm2 h ≤ |B| := by
  obtain ⟨P, hP, hsup⟩ := hd.exists_finite_degree_sublattice
  set d : L → ℝ := fun S => (deg S).toReal
  have hcoe : ∀ S ∈ P, deg S = (d S : EReal) :=
    fun S hS => (EReal.coe_toReal (hd.ne_top S) ((hP S).1 hS)).symm
  have h0 : d ⊥ = 0 := by simp [d, hd.bot]
  have bot : ⊥ ∈ P := (hP ⊥).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (hP ⊤).2 hd.top
  have hB' : ∀ y : Filtration2 L, (Set.range y.step).Finite → (∀ a, y.step a ∈ P) →
      integratedDegree d y ≤ B * norm2 y := fun y hy hyPointwise => hB y hy fun a => (hP _).1 (hyPointwise a)
  have hR : FiltrationCost.DegreeConditions P d :=
    { bot_mem := bot
      top_mem := top
      bot := h0
      sup := hsup
      hUpperSemicont := fun T c hc => by
        have hle : (c : EReal) ≤ deg T := upper_semicontinuous_degree_aux hd.hUpperSemicont fun ε hε => by
          obtain ⟨S, hS, h1, h2⟩ := hc ε hε
          exact ⟨S, h1, by rw [hcoe S hS]; exact_mod_cast h2⟩
        have hT : T ∈ P := (hP T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) hle)
        exact ⟨hT, by rw [hcoe T hT] at hle; exact_mod_cast hle⟩
      bdd := ⟨|B| * √(mass2 L), fun S hS =>
        (FiltrationCost.deg_le_bound_mul_sqrt h0 bot top hB' hS).trans <| by
          gcongr; exacts [le_abs_self B, CompleteValuedLattice.val_le_total S]⟩ }
  obtain ⟨h, hle, hSupportingCond, hn⟩ := hR.exists_filtration_ultralimit hB'
  refine ⟨h, ⟨fun S => ?_, fun a => ?_⟩, hn⟩
  · by_cases hS : S ∈ P
    · rw [hcoe S hS]; exact_mod_cast hle S hS
    · simp [not_not.1 (mt (hP S).2 hS)]
  · rw [hcoe _ (hSupportingCond a).1, (hSupportingCond a).2]

private theorem sum_coe_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) :=
  (map_sum (⟨⟨Real.toEReal, EReal.coe_zero⟩, EReal.coe_add⟩ : ℝ →+ EReal) f s).symm

theorem exists_supportingFiltration (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (hUpperSemicont : @UpperSemicontinuous L _ (ValuedLattice.metricSpace2 (L := L)).toUniformSpace.toTopologicalSpace _
      deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : Filtration2 L), Antitone S →
      (∀ z, pairing2 z x = ∑ i, w i * pairing2 z (indicator2 (S i)) - c * z.mean2) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * norm2 x : ℝ)) :
    ∃ h : Filtration2 L, IsSupportingFiltration deg h := by
  set d : L → ℝ := fun S => (deg S).toReal
  have hDBotEqZero : d ⊥ = 0 := by simp [d, h0]
  refine (DegreeAxioms.exists_supportingFiltration ⟨h0, h1, hT, sup, hUpperSemicont⟩ B fun x hx hxPointwise => ?_).imp fun h hh => hh.1
  obtain ⟨n, β, hβ, htop, hxs⟩ := exists_finite_step_representation hx
  let S : Fin (n + 1) → L := fun i => x.step (β i)
  let w : Fin (n + 1) → ℝ≥0 :=
    Fin.cons (β 0).toNNReal fun i : Fin n => (β i.succ - β i.castSucc).toNNReal
  let c : ℝ≥0 := (-β 0).toNNReal
  have hw : ∀ i : Fin n, ((β i.succ - β i.castSucc).toNNReal : ℝ) = β i.succ - β i.castSucc :=
    fun i => Real.coe_toNNReal _ (sub_nonneg.2 (hβ.monotone (Fin.castSucc_le_succ i)))
  have key : ∀ f : L → ℝ, f ⊥ = 0 → integratedDegree f x = ∑ i, (w i : ℝ) * f (S i) - (c : ℝ) * f ⊤ := by
    intro f hf
    rw [FiltrationCost.integratedDegree_eq_sum_of_breakpoints hβ htop hxs hx hf, Fin.sum_univ_succ]
    simp only [w, S, c, Fin.cons_zero, Fin.cons_succ, hw, htop]
    rw [Real.coe_toNNReal', Real.coe_toNNReal']
    linear_combination (-f ⊤) * max_zero_sub_max_neg_zero_eq_self (β 0)
  have hIndexWeightEq : ∀ T, deg T ≠ ⊥ → deg T = (d T : EReal) :=
    fun T hT' => (EReal.coe_toReal (hT T) hT').symm
  have hchain := hB (n + 1) S w c x (fun i j hij => x.anti (hβ.monotone hij)) fun z => by
    rw [inner_comm z x, inner_eq_indicator_extension x z, key (fun T => pairing2 (indicator2 T) z) (FiltrationCost.gram_indicator_bot z)]
    rw [inner_indicator_top]
    simp only [inner_comm (indicator2 _) z]
  have e : ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ =
      ((∑ i, (w i : ℝ) * d (S i) - c * d ⊤ : ℝ) : EReal) := by
    rw [EReal.coe_sub, ← sum_coe_ereal, EReal.coe_mul, ← hIndexWeightEq ⊤ h1]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, ← hIndexWeightEq _ (hxPointwise _)]
  rw [key d hDBotEqZero]
  exact_mod_cast e ▸ hchain

def sectionMassDefect (deg : L → EReal) (h x : Filtration2 L) : ℝ≥0∞ :=
  ∫⁻ a, (((pairing2 (indicator2 (x.step a)) h : ℝ) : EReal) - deg (x.step a)).toENNReal
variable {deg otherDeg : L → EReal} {h h' : Filtration2 L}

private theorem exists_step_dist_top_lt (x : Filtration2 L) {ε : ℝ} (hε : 0 < ε) :
    ∃ a, ValuedLattice.dist2 (x.step a) ⊤ < ε := by
  have hm : Monotone fun n : ℕ => x.step (-(n : ℝ)) :=
    fun m n hmn => x.anti (neg_le_neg (Nat.cast_le.2 hmn))
  have hsup : ⨆ n : ℕ, x.step (-(n : ℝ)) = ⊤ := by
    rw [eq_top_iff, ← x.top]
    exact iSup_le fun a => (exists_nat_ge (-a)).elim fun n hn =>
      le_iSup_of_le n (x.anti (by linarith))
  have hlim := hsup ▸ CompleteValuedLattice.tendsto_val_iSup hm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
  refine ⟨-(N : ℝ), ?_⟩
  rw [ValuedLattice.valDist_of_le le_top]
  linarith [(abs_lt.1 (hN N le_rfl)).1]

private theorem gram_indicator_continuous_at (x : Filtration2 L) (T : L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S, ValuedLattice.dist2 S T < δ → |pairing2 (indicator2 S) x - pairing2 (indicator2 T) x| < ε := by
  have hn : 0 ≤ norm2 x := dist_nonneg
  refine ⟨(ε / (norm2 x + 1)) ^ 2, by positivity, fun S hS => (abs_inner_indicator_sub_le S T x).trans_lt ?_⟩
  have := (lt_div_iff₀ (by positivity)).1 ((Real.sqrt_lt' (by positivity)).2 hS)
  nlinarith [Real.sqrt_nonneg (ValuedLattice.dist2 S T)]

theorem IsSupportingFiltration.state_comparison_of_same_subset (H : IsSupportingFiltration deg h)
    (hUpperSemicont : @UpperSemicontinuous L _ (ValuedLattice.metricSpace2 (L := L)).toUniformSpace.toTopologicalSpace _
      deg) :
    deg ⊤ = (h.mean2 : ℝ) := by
  rw [← inner_indicator_top h]
  refine le_antisymm (H.1 ⊤) (upper_semicontinuous_degree_aux hUpperSemicont fun ε hε => ?_)
  obtain ⟨δ, hδ, hControlledApprox⟩ := gram_indicator_continuous_at h ⊤ hε
  obtain ⟨a, ha⟩ := exists_step_dist_top_lt h (lt_min hε hδ)
  refine ⟨h.step a, ha.trans_le (min_le_left _ _), ?_⟩
  rw [H.2 a]
  have := abs_lt.1 (hControlledApprox _ (ha.trans_le (min_le_right _ _)))
  exact_mod_cast (show pairing2 (indicator2 ⊤) h - ε < pairing2 (indicator2 (h.step a)) h by linarith)

private theorem sub_toENNReal_le_ofReal_iff {e : ℝ} {g : EReal} {r : ℝ} (hr : 0 ≤ r) :
    ((e : EReal) - g).toENNReal ≤ ENNReal.ofReal r ↔ ((e - r : ℝ) : EReal) ≤ g := by
  induction g with
  | bot => simpa using EReal.coe_ne_bot (e - r)
  | top => simp
  | coe g =>
    rw [← EReal.coe_sub, EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      ENNReal.ofReal_le_ofReal_iff hr, EReal.coe_le_coe_iff]
    constructor <;> intro <;> linarith

private theorem IsSupportingFiltration.gram_sub_degree_to_ennreal_condition (hd : DegreeAxioms deg) (H : IsSupportingFiltration deg h) :
    FiltrationCost.IsAdmissibleCost fun S => (((pairing2 (indicator2 S) h : ℝ) : EReal) - deg S).toENNReal where
  bot := by rw [FiltrationCost.gram_indicator_bot, hd.bot]; simp
  top := by rw [inner_indicator_top, H.state_comparison_of_same_subset hd.hUpperSemicont, ← EReal.coe_sub, sub_self]; simp
  hLowerSemicont2 := by
    let _ := ValuedLattice.metricSpace2 (L := L)
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun y => ?_
    rcases eq_or_ne y ⊤ with rfl | hy
    · simp
    have hpre : (fun S => (((pairing2 (indicator2 S) h : ℝ) : EReal) - deg S).toENNReal) ⁻¹' Set.Iic y =
        {S | ((pairing2 (indicator2 S) h - y.toReal : ℝ) : EReal) ≤ deg S} := by
      ext S
      simpa [ENNReal.ofReal_toReal hy] using sub_toENNReal_le_ofReal_iff (ENNReal.toReal_nonneg (a := y))
    rw [hpre]
    refine isClosed_of_closure_subset fun T hT => ?_
    rw [Metric.mem_closure_iff] at hT
    refine upper_semicontinuous_degree_aux hd.hUpperSemicont fun ε hε => ?_
    obtain ⟨δ, hδ, hControlledApprox⟩ := gram_indicator_continuous_at h T (half_pos hε)
    obtain ⟨S, hS, hTS⟩ := hT (min ε δ) (lt_min hε hδ)
    have hST : ValuedLattice.dist2 S T < min ε δ := by rwa [ValuedLattice.valDist_comm]
    refine ⟨S, hST.trans_le (min_le_left _ _), lt_of_lt_of_le ?_ hS⟩
    have := abs_lt.1 (hControlledApprox S (hST.trans_le (min_le_right _ _)))
    exact_mod_cast (show pairing2 (indicator2 T) h - y.toReal - ε < pairing2 (indicator2 S) h - y.toReal by linarith)

theorem IsSupportingFiltration.lowerSemicontinuous_integratedDefect (hd : DegreeAxioms deg) (H : IsSupportingFiltration deg h) : LowerSemicontinuous (sectionMassDefect deg h) :=
  (H.gram_sub_degree_to_ennreal_condition hd).lowerSemicontinuous_filtration_cost
theorem IsSupportingFiltration.exists_finite_steps_defect_le (hd : DegreeAxioms deg) (H : IsSupportingFiltration deg h) (x : Filtration2 L) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ y : Filtration2 L, (Set.range y.step).Finite ∧
      (∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, y.step a = x.step b) ∧
      dist x y < ε ∧ sectionMassDefect deg h y ≤ sectionMassDefect deg h x :=
  (H.gram_sub_degree_to_ennreal_condition hd).exists_finite_range_approx_cost_le x hε
end Filtration2

end AuxiliaryTheory
