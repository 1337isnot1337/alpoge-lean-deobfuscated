/- Reading edition
Defines functions on a valued lattice that vanish at bottom and are Lipschitz in
valuation, relates them to bounded filtrations, and bounds weighted sums along antitone
chains by 3R times a norm.
-/

module

public import P.PrimeCoordinates.B.BoundedFiltrationsDiscretizationAndIntegrals

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone Filtration2 ValuedLattice

variable {L : Type*} [CompleteValuedLattice L]

structure ValuationLipschitz (R : ℝ) (g : L → ℝ) : Prop where
  bot : g ⊥ = 0
  abs_le : ∀ {V W}, V ≤ W → |g W - g V| ≤ R * (val W - val V)

theorem IsBoundedBy.jetGramDiff {z : Filtration2 L} {R : ℝ} (hz : IsBoundedBy z R) (hR : 0 ≤ R) :
    ValuationLipschitz R fun V => pairing2 z (indicator2 V) where
  bot := by rw [indicator_bot, inner_zero_right2]
  abs_le := fun {V W} hVW => by
    have hi := intervalIntegrable_val_step_inf z
    have key : ∀ a, 0 ≤ val (z.step a ⊓ W) - val (z.step a ⊓ V) ∧
        val (z.step a ⊓ W) - val (z.step a ⊓ V) ≤ val W - val V := fun a => by
      have e := ValuedLattice.val_sup_add_val_inf2 (z.step a ⊓ W) V
      rw [inf_assoc, inf_eq_right.2 hVW] at e
      have := ValuedLattice.val_mono (sup_le inf_le_right hVW : z.step a ⊓ W ⊔ V ≤ W)
      exact ⟨sub_nonneg.2 (ValuedLattice.val_mono (inf_le_inf_left _ hVW)), by linarith⟩
    have hNegRLeR : -R ≤ R := by linarith
    have h₁ := intervalIntegral.integral_nonneg (μ := volume) hNegRLeR fun a _ => (key a).1
    have h₂ := intervalIntegral.integral_mono_on (μ := volume) hNegRLeR ((hi W _ _).sub (hi V _ _))
      intervalIntegrable_const fun a _ => (key a).2
    rw [intervalIntegral.integral_sub (hi W _ _) (hi V _ _)] at h₁ h₂
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [hz.inner_indicator_add_eq_step_sum hR, hz.inner_indicator_add_eq_step_sum hR, abs_le]
    constructor <;> nlinarith

namespace ValuationLipschitz
variable {R : ℝ} {g : L → ℝ}

theorem abs_sub_le_mul_dist (hg : ValuationLipschitz R g) (V W : L) : |g V - g W| ≤ R * dist2 V W := by
  have h₁ := _root_.abs_le.1 (hg.abs_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := _root_.abs_le.1 (hg.abs_le (inf_le_right : V ⊓ W ≤ W))
  rw [ValuedLattice.dist2, _root_.abs_le, show val (V ⊔ W) = val V + val W - val (V ⊓ W) by
    linarith [ValuedLattice.val_sup_add_val_inf2 V W]]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def meetValDefect (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem defect_mono_below (hg : ValuationLipschitz R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    meetValDefect R g V S ≤ meetValDefect R g V T := by
  have := (_root_.abs_le.1 (hg.abs_le hST)).2
  simp only [meetValDefect, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith

private theorem defect_antitone_above (hg : ValuationLipschitz R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    meetValDefect R g V T ≤ meetValDefect R g V S := by
  have := (_root_.abs_le.1 (hg.abs_le hST)).1
  simp only [meetValDefect, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith

private theorem defect_bot (hg : ValuationLipschitz R g) (V : L) : meetValDefect R g V ⊥ = 0 := by
  simp [meetValDefect, hg.bot, CompleteValuedLattice.val_bot]

private theorem exists_le_iSup_defect_le_sum (hg : ValuationLipschitz R g) (n : ℕ) : ∀ (S : Fin n → L), Antitone S →
    ∀ (w : Fin n → ℝ≥0) (c : ℝ≥0),
    ∃ V, V ≤ ⨆ i, S i ∧ c * meetValDefect R g V ⊤ ≤ ∑ i, w i * meetValDefect R g V (S i) := by
  induction n with
  | zero =>
    refine fun S _ w c => ⟨⊥, bot_le, ?_⟩
    simpa using mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
      ((defect_antitone_above hg (le_top : (⊥ : L) ≤ ⊤) le_rfl).trans (defect_bot hg ⊥).le)
  | succ n ih =>
    intro S hS w c
    have pos : ∀ {V} i, S i ≤ V → 0 ≤ meetValDefect R g V (S i) := fun i h =>
      (defect_bot hg _).ge.trans (defect_mono_below hg bot_le h)
    by_cases hc : c ≤ w 0
    · refine ⟨S 0, le_iSup S 0, ?_⟩
      rw [Fin.sum_univ_succ]
      have h₁ := mul_le_mul_of_nonneg_left (defect_antitone_above hg (le_top : S 0 ≤ ⊤) le_rfl) c.coe_nonneg
      have h₂ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hc) (pos 0 le_rfl)
      have h₃ := Finset.sum_nonneg fun (i : Fin n) (_ : i ∈ Finset.univ) =>
        mul_nonneg (w i.succ).coe_nonneg (pos i.succ (hS (Fin.zero_le _)))
      linarith
    · obtain ⟨V, hV, h⟩ := ih (fun i => S i.succ) (hS.comp_monotone Fin.strictMono_succ.monotone)
        (fun i => w i.succ) (c - w 0)
      have hV0 : V ≤ S 0 := hV.trans (iSup_le fun i => hS (Fin.zero_le _))
      refine ⟨V, hV0.trans (le_iSup S 0), ?_⟩
      rw [Fin.sum_univ_succ]
      rw [NNReal.coe_sub (not_le.1 hc).le] at h
      nlinarith [mul_le_mul_of_nonneg_left (defect_antitone_above hg (le_top : S 0 ≤ ⊤) hV0) (w 0).coe_nonneg]

theorem bound (hg : ValuationLipschitz R g) (hR : 0 ≤ R) (hm : mass2 L = 1) {n : ℕ} {S : Fin n → L}
    (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : Filtration2 L)
    (hx : ∀ z, pairing2 z x = ∑ i, w i * pairing2 z (indicator2 (S i)) - c * z.mean2) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * norm2 x := by
  obtain ⟨V, -, hV⟩ := exists_le_iSup_defect_le_sum hg n S hS w c
  have e : ∑ i, (w i : ℝ) * meetValDefect R g V (S i) = 2 * R * ∑ i, (w i : ℝ) * val (V ⊓ S i) -
      R * ∑ i, (w i : ℝ) * val (S i) - ∑ i, (w i : ℝ) * g (S i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [meetValDefect]; ring
  have cs : ∀ T : L, |pairing2 (indicator2 T) x| ≤ norm2 x := fun T => by
    have := norm_indicator_sq T ▸ (CompleteValuedLattice.val_le_total T).trans hm.le
    exact (abs_inner_le_norm_mul_norm _ _).trans
      (mul_le_of_le_one_left (normOf_nonneg x) (by nlinarith [normOf_nonneg (indicator2 T)]))
  have hV' := hx (indicator2 V)
  have hT := hx (indicator2 ⊤)
  simp only [inner_indicator_indicator, degree_indicator, top_inf_eq] at hV' hT
  rw [e] at hV
  simp only [meetValDefect, inf_top_eq] at hV
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (pairing2 (indicator2 V) x) |>.trans (cs V)) hR,
    mul_le_mul_of_nonneg_left (neg_le_abs (pairing2 (indicator2 ⊤) x) |>.trans (cs ⊤)) hR]

theorem bounded_of_step_gram_bounds (hg : ValuationLipschitz R g) {h : Filtration2 L} (htop : g ⊤ ≤ pairing2 (indicator2 ⊤) h)
    (hStepDistLe : ∀ a, pairing2 (indicator2 (h.step a)) h ≤ g (h.step a)) : IsBoundedBy h R := by
  refine ⟨?_, fun a ha => CompleteValuedLattice.eq_bot_of_val_nonpos ?_⟩
  · rw [h.left (-R), eq_top_iff]
    refine le_iInf₂ fun b (hb : b < -R) => (CompleteValuedLattice.eq_top_of_total_le ?_).ge
    have h₁ := gram_top_sub_gram_step_le h b
    have h₂ := (_root_.abs_le.1 (hg.abs_le (le_top : h.step b ≤ ⊤))).1
    rw [show val (⊤ : L) = mass2 L from rfl] at h₂
    nlinarith [hStepDistLe b]
  · have h₁ := (_root_.abs_le.1 (hg.abs_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, CompleteValuedLattice.val_bot] at h₁
    nlinarith [mul_val_step_le_gram_indicator h a, hStepDistLe a, CompleteValuedLattice.val_nonneg (h.step a)]

end ValuationLipschitz

end AuxiliaryTheory.PrimeCoordinates
