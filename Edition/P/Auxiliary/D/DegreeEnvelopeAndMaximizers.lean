/- Reading edition
Defines the Legendre-type degree envelope over a sublattice under supermodularity and
closure conditions, proves antitonicity and approximation, and constructs an antitone
maximizing filtration from differentiability on a dense set.
-/

module

public import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory
namespace FiltrationCost
open ValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

structure DegreeConditions (P : Sublattice L) (d : L → ℝ) : Prop where
  bot_mem : ⊥ ∈ P
  top_mem : ⊤ ∈ P
  bot : d ⊥ = 0
  sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)
  hUpperSemicont : ∀ T c, (∀ ε > 0, ∃ S ∈ P, dist2 S T < ε ∧ c - ε < d S) → T ∈ P ∧ c ≤ d T
  bdd : ∃ C, ∀ S ∈ P, d S ≤ C

def IsMaximizer (P : Sublattice L) (d : L → ℝ) (a : ℝ) (S : L) : Prop :=
  S ∈ P ∧ ∀ T ∈ P, d T - a * val T ≤ d S - a * val S

def degreeEnvelope (P : Sublattice L) (d : L → ℝ) (a : ℝ) : ℝ := sSup ((fun S => d S - a * val S) '' P)

variable {P : Sublattice L} {d : L → ℝ}

theorem IsMaximizer.le (sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) {a a' : ℝ}
    (h : a < a') {S S' : L}
    (hS : IsMaximizer P d a S) (hS' : IsMaximizer P d a' S') : S' ≤ S := by
  have h1 := hS.2 _ (P.sup_mem hS.1 hS'.1)
  have h2 := hS'.2 _ (P.inf_mem hS.1 hS'.1)
  rw [show val (S ⊔ S') = val S + val S' - val (S ⊓ S') by linarith [ValuedLattice.val_sup_add_val_inf2 S S']] at h1
  have key : (a' - a) * val S' ≤ (a' - a) * val (S ⊓ S') := by linarith [sup S hS.1 S' hS'.1]
  exact ValuedLattice.eq_of_le_of_val_le inf_le_right (le_of_mul_le_mul_left key (sub_pos.2 h)) ▸
    inf_le_left

private theorem nonpos_of_forall_nat_mul_le2 {x C : ℝ} (h : ∀ n : ℕ, n * x ≤ C) : x ≤ 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  linarith [h n, (div_lt_iff₀ (not_le.1 hx)).1 hn]

namespace DegreeConditions
variable (hd : DegreeConditions P d)
include hd

theorem mem_and_le_degree_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → L} {u : ι → ℝ} {T : L} {c : ℝ}
    (hS : ∀ᶠ i in l, S i ∈ P ∧ u i ≤ d (S i)) (lim : Tendsto (fun i => dist2 (S i) T) l (𝓝 0))
    (hu : Tendsto u l (𝓝 c)) : T ∈ P ∧ c ≤ d T := by
  refine hd.hUpperSemicont T c fun ε hε => ?_
  have h1 := lim.eventually (gt_mem_nhds hε)
  have h2 := hu.eventually (lt_mem_nhds (show c - ε < c by linarith))
  obtain ⟨i, hi, hFirstAtI, h2i⟩ := (hS.and (h1.and h2)).exists
  exact ⟨S i, hi.1, hFirstAtI, h2i.trans_le hi.2⟩

theorem bddAbove_degree_sub_mul_val (a : ℝ) : BddAbove ((fun S => d S - a * val S) '' P) := by
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨C + |a| * mass2 L, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  show d S - a * val S ≤ _
  nlinarith [hC S hS, neg_le_abs a, abs_nonneg a, CompleteValuedLattice.val_nonneg S, CompleteValuedLattice.val_le_total S]

private theorem energy_image_nonempty (a : ℝ) : ((fun S => d S - a * val S) '' (P : Set L)).Nonempty :=
  ⟨_, ⊥, hd.bot_mem, rfl⟩

theorem degree_sub_mul_val_le_envelope (a : ℝ) {S : L} (hS : S ∈ P) : d S - a * val S ≤ degreeEnvelope P d a :=
  le_csSup (hd.bddAbove_degree_sub_mul_val a) ⟨S, hS, rfl⟩

private theorem degreeEnvelope_le_of_isMaximizer {a : ℝ} {S : L} (hS : IsMaximizer P d a S) :
    degreeEnvelope P d a ≤ d S - a * val S :=
  csSup_le (energy_image_nonempty hd a) (by rintro _ ⟨U, hU, rfl⟩; exact hS.2 U hU)

theorem exists_approx_energy (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ P, degreeEnvelope P d a - ε < d S - a * val S := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ :=
    exists_lt_of_lt_csSup (energy_image_nonempty hd a) (show degreeEnvelope P d a - ε < degreeEnvelope P d a by linarith)
  exact ⟨S, hS, h⟩

theorem degreeEnvelope_antitone : Antitone (degreeEnvelope P d) := fun a b hab ↦
  csSup_le (energy_image_nonempty hd b) <| by
    rintro _ ⟨S, hS, rfl⟩
    show d S - b * val S ≤ _
    linarith [hd.degree_sub_mul_val_le_envelope a hS, mul_le_mul_of_nonneg_right hab (CompleteValuedLattice.val_nonneg S)]

theorem near_maximizer_val_close_of_deriv {a r : ℝ} (h : HasDerivAt (degreeEnvelope P d) (-r) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, degreeEnvelope P d a - ε < d S - a * val S → |val S - r| ≤ η := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (h.def (half_pos hη))
  have ht : 0 < δ / 2 := half_pos hδ
  have e1 := hball (y := δ / 2) (by rw [Real.dist_0_eq_abs, abs_of_pos ht]; linarith)
  have e2 := hball (y := -(δ / 2)) (by rw [Real.dist_0_eq_abs, abs_neg, abs_of_pos ht]; linarith)
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_neg, abs_of_pos ht] at e1 e2
  refine ⟨η / 2 * (δ / 2), by positivity, fun S hS hSn => abs_le.2 ⟨?_, ?_⟩⟩ <;>
    nlinarith [hd.degree_sub_mul_val_le_envelope (a + δ / 2) hS, hd.degree_sub_mul_val_le_envelope (a + -(δ / 2)) hS, (abs_le.1 e1).2,
      (abs_le.1 e2).2]

theorem eval_discrepancy_le_compl_rank {a : ℝ} (h : DifferentiableAt ℝ (degreeEnvelope P d) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, ∀ T ∈ P, degreeEnvelope P d a - ε < d S - a * val S →
      degreeEnvelope P d a - ε < d T - a * val T → dist2 S T < η := by
  obtain ⟨ε, hε, hSlopeControl⟩ := hd.near_maximizer_val_close_of_deriv (a := a) (r := -deriv (degreeEnvelope P d) a)
    (by simpa using h.hasDerivAt) (η := η / 3) (by positivity)
  refine ⟨ε / 2, half_pos hε, fun S hS T hT hSn hTNear => ?_⟩
  have hu := P.sup_mem hS hT
  have hi := P.inf_mem hS hT
  have hm : a * val (S ⊔ T) + a * val (S ⊓ T) = a * val S + a * val T := by
    rw [← mul_add, ← mul_add, ValuedLattice.val_sup_add_val_inf2]
  have hUBounds := abs_le.1 (hSlopeControl _ hu (by linarith [hd.degree_sub_mul_val_le_envelope a hi, hd.sup S hS T hT]))
  have hIBounds := abs_le.1 (hSlopeControl _ hi (by linarith [hd.degree_sub_mul_val_le_envelope a hu, hd.sup S hS T hT]))
  show val (S ⊔ T) - val (S ⊓ T) < η
  linarith [hUBounds.1, hUBounds.2, hIBounds.1, hIBounds.2]

theorem exists_maximizer_of_differentiableAt {a : ℝ} (h : DifferentiableAt ℝ (degreeEnvelope P d) a) : ∃ S, IsMaximizer P d a S := by
  have hex : ∀ n : ℕ, ∃ S ∈ P, degreeEnvelope P d a - 1 / ((n : ℝ) + 1) < d S - a * val S :=
    fun n => hd.exists_approx_energy a (by positivity)
  choose S hSP hSn using hex
  have hc : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, dist2 (S m) (S n) < ε := by
    intro η hη
    obtain ⟨ε, hε, hEpsControl⟩ := hd.eval_discrepancy_le_compl_rank h hη
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, fun m hm n hn => hEpsControl _ (hSP m) _ (hSP n) ?_ ?_⟩
    · linarith [hSn m, Nat.one_div_le_one_div (α := ℝ) hm]
    · linarith [hSn n, Nat.one_div_le_one_div (α := ℝ) hn]
  obtain ⟨T, hT⟩ := ValuedLattice.exists_limit_of_cauchy S hc
  have hValEq14 : Tendsto (fun n => val (S n)) atTop (𝓝 (val T)) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ValuedLattice.abs_val_sub_le_valDist (S n) T) hT)
  obtain ⟨hLimitMem2, hLimitDegreeBound⟩ := hd.mem_and_le_degree_of_tendsto (.of_forall fun n => ⟨hSP n, by linarith [hSn n]⟩) hT
    (((tendsto_const_nhds (x := degreeEnvelope P d a)).sub tendsto_one_div_add_atTop_nhds_zero_nat).add
      (hValEq14.const_mul a))
  exact ⟨T, hLimitMem2, fun U hU => by linarith [hd.degree_sub_mul_val_le_envelope a hU]⟩

theorem dense_exists_maximizer : Dense {a | ∃ S, IsMaximizer P d a S} := by
  have hmono : Monotone fun a => -degreeEnvelope P d a := fun a b hab => neg_le_neg (hd.degreeEnvelope_antitone hab)
  refine Dense.mono ?_ (Measure.dense_of_ae (μ := volume) hmono.ae_differentiableAt)
  exact fun a ha => hd.exists_maximizer_of_differentiableAt (by simpa using ha.neg)

theorem isMaximizer_iInf_left_of_dense {G : Set ℝ} (hG : Dense G) {m : ℝ → L} (hm : ∀ b ∈ G, IsMaximizer P d b (m b))
    (a : ℝ) : IsMaximizer P d a (⨅ b ∈ G ∩ Iio a, m b) := by
  have hBelowNonempty : Nonempty {b // b ∈ G ∩ Iio a} := by
    obtain ⟨b, hb, hb'⟩ := hG.exists_between (show a - 1 < a by linarith)
    exact ⟨⟨b, hb, hb'.2⟩⟩
  have hanti : Antitone fun i : {b // b ∈ G ∩ Iio a} => m i.1 := by
    intro i j hij
    rcases hij.lt_or_eq with hlt | rfl
    exacts [IsMaximizer.le hd.sup (show (i : ℝ) < j from hlt) (hm _ i.2.1) (hm _ j.2.1), le_rfl]
  rw [iInf_subtype']
  have hcoe : Tendsto (fun i : {b // b ∈ G ∩ Iio a} => (i : ℝ)) atTop (𝓝 a) := by
    refine tendsto_order.2
      ⟨fun x hx => ?_, fun x hx => Eventually.of_forall fun i => i.2.2.trans hx⟩
    obtain ⟨b, hb, hb'⟩ := hG.exists_between hx
    exact (eventually_ge_atTop (⟨b, hb, hb'.2⟩ : {b // b ∈ G ∩ Iio a})).mono
      fun i hi => hb'.1.trans_le (Subtype.coe_le_coe.2 hi)
  have hValEq14 := CompleteValuedLattice.tendsto_val_iInf hanti
  have hInfTendstoZero : Tendsto (fun i : {b // b ∈ G ∩ Iio a} =>
      dist2 (m i.1) (⨅ j : {b // b ∈ G ∩ Iio a}, m j.1)) atTop (𝓝 0) :=
    (sub_self (val (⨅ j : {b // b ∈ G ∩ Iio a}, m j.1)) ▸ hValEq14.sub_const _).congr
    fun i => by rw [ValuedLattice.valDist_comm, ValuedLattice.valDist_of_le (iInf_le _ i)]
  obtain ⟨hLimitMem2, hLimitDegreeBound⟩ := hd.mem_and_le_degree_of_tendsto (.of_forall fun i => ⟨(hm _ i.2.1).1, by
    linarith [degreeEnvelope_le_of_isMaximizer hd (hm _ i.2.1), hd.degreeEnvelope_antitone (le_of_lt i.2.2)]⟩) hInfTendstoZero
    ((tendsto_const_nhds (x := degreeEnvelope P d a)).add (hcoe.mul hValEq14))
  exact ⟨hLimitMem2, fun U hU => by linarith [hd.degree_sub_mul_val_le_envelope a hU]⟩

theorem exists_maximizing_filtration : ∃ s : ℝ → L, Antitone s ∧ (∀ a, s a = ⨅ b ∈ Iio a, s b) ∧
    ⨆ a, s a = ⊤ ∧ ⨅ a, s a = ⊥ ∧ ∀ a, IsMaximizer P d a (s a) := by
  have hG := hd.dense_exists_maximizer
  have hex : ∀ b ∈ {a | ∃ S, IsMaximizer P d a S}, ∃ S, IsMaximizer P d b S := fun b hb => hb
  choose! m hm using hex
  obtain ⟨s, hs⟩ : ∃ s : ℝ → L, ∀ a, s a = ⨅ b ∈ {a | ∃ S, IsMaximizer P d a S} ∩ Iio a, m b :=
    ⟨_, fun _ => rfl⟩
  have hmax : ∀ a, IsMaximizer P d a (s a) := fun a => by rw [hs]; exact hd.isMaximizer_iInf_left_of_dense hG hm a
  have hanti : Antitone s := by
    intro a a' h
    rw [hs, hs]
    exact le_iInf₂ fun b hb => iInf₂_le b ⟨hb.1, hb.2.trans_le h⟩
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨s, hanti, fun a => le_antisymm (le_iInf₂ fun b hb => hanti (le_of_lt hb)) ?_, ?_, ?_,
    hmax⟩
  · conv_rhs => rw [hs a]
    refine le_iInf₂ fun c hc => ?_
    obtain ⟨b, hcb, hba⟩ := exists_between hc.2
    calc ⨅ b ∈ Iio a, s b ≤ s b := iInf₂_le b hba
      _ ≤ m c := by rw [hs b]; exact iInf₂_le c ⟨hc.1, hcb⟩
  · apply CompleteValuedLattice.eq_top_of_total_le
    show val (⊤ : L) ≤ _
    refine sub_nonpos.1 (nonpos_of_forall_nat_mul_le2 (C := C - d ⊤) fun n => ?_)
    have h4 := mul_le_mul_of_nonneg_left (ValuedLattice.val_mono (le_iSup s (-(n : ℝ)))) n.cast_nonneg
    linarith [(hmax (-n)).2 ⊤ hd.top_mem, hC _ (hmax (-n)).1]
  · apply CompleteValuedLattice.eq_bot_of_val_nonpos
    refine nonpos_of_forall_nat_mul_le2 (C := C) fun n => ?_
    have h1 := (hmax n).2 ⊥ hd.bot_mem
    rw [hd.bot, CompleteValuedLattice.val_bot] at h1
    have h4 := mul_le_mul_of_nonneg_left (ValuedLattice.val_mono (iInf_le s (n : ℝ))) n.cast_nonneg
    linarith [hC _ (hmax n).1]

end DegreeConditions
end FiltrationCost
end AuxiliaryTheory
