/- Reading edition
Defines compatible monotone filtration families with threshold bounds and uses decreasing
sequences to obtain a family on all real numbers with right-continuous self-pairings.
-/

module

public import P.PrimeCoordinates.F.FiltrationPairingAndLimitLaws

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}

structure ControlData (X P₀ : EquivariantFiltrationPair a) (lo : ℝ) (D : Set ℝ) where
  E : ℝ → EquivariantFiltrationPair a
  Q : ℝ → EquivariantFiltrationPair a
  hCompatX : Compatible3 P₀ X
  base : ∀ t ∈ D, Compatible3 (E t) X
  compatBase : ∀ t ∈ D, Compatible3 (E t) P₀
  compat : ∀ s ∈ D, ∀ t ∈ D, Compatible3 (E s) (E t)
  mono : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → Le (E s) (E t)
  trace_zero_on_real_span : ∀ s ∈ D, ∀ t ∈ D, s ≤ t → pairing4 (E s) (E t) = pairing4 (E s) (E s)
  bot : ∀ t ∈ D, t < lo → pairing4 (E t) (E t) = 0
  top : ∀ t ∈ D, p * lo ≤ t → Eqv (E t) P₀
  sum : ∀ t ∈ D, IsCompatibleSum P₀ (((p : ℝ≥0) - 1) • E t) (Q t)
  lower : ∀ t ∈ D, Le ((min t (p * lo)).toNNReal • X) (Q t)
  upper : ∀ t ∈ D, lo ≤ t → Le (Q t) ((p * t).toNNReal • X)

namespace ControlData
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {X P₀ : EquivariantFiltrationPair a} {lo : ℝ} {D : Set ℝ} (R : ControlData X P₀ lo D)

theorem pairing_self_mono {s t} (hs : s ∈ D) (ht : t ∈ D) (h : s ≤ t) :
    pairing4 (R.E s) (R.E s) ≤ pairing4 (R.E t) (R.E t) := by
  obtain ⟨W, hW⟩ := R.mono s hs t ht h
  have hc := R.compat s hs t ht
  have hCompatWEt : Compatible3 W (R.E t) := hW.compatible_right_of_sum hc (compatible_refl _)
  linarith [hW.pairing4 hc hCompatWEt, hCompatWEt.compat_pairing_nonneg, R.trace_zero_on_real_span s hs t ht h]
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem compatible_sum_of_compatible {t} (ht : t ∈ D) {W} (h₀ : Compatible3 P₀ W) (h : Compatible3 (R.E t) W) :
    Compatible3 (R.Q t) W :=
  (R.sum t ht).realizations_compatible h₀ (compatible_smul_left h _)
theorem exists_compatible_refinement {u : ℕ → ℝ} (hu' : Antitone u) (hD : ∀ k, u k ∈ D) :
    ∃ Y, HasTaggedMatrixLimit (fun k => R.E (u k)) Y ∧ ∀ W, (∀ k, Compatible3 (R.E (u k)) W) → Compatible3 Y W := by
  have hu : CauchySeq fun k => pairing4 (R.E (u k)) (R.E (u k)) := (tendsto_atTop_ciInf (fun _ _ h =>
    R.pairing_self_mono (hD _) (hD _) (hu' h)) ⟨0, by rintro _ ⟨k, rfl⟩; exact pairing_self_nonneg _⟩).cauchySeq
  have hd : ∀ m n, dist ((R.E (u m)).f 0) ((R.E (u n)).f 0) ^ 2 ≤
      dist (pairing4 (R.E (u m)) (R.E (u m))) (pairing4 (R.E (u n)) (R.E (u n))) := fun m n => by
    rw [dist_sq_eq_pairing_expansion, Real.dist_eq]
    rcases le_total (u m) (u n) with h | h
    · rw [R.trace_zero_on_real_span _ (hD m) _ (hD n) h]
      exact le_abs.2 (Or.inr (by linarith))
    · rw [pairing_comm2 (R.E (u m)) (R.E (u n)), R.trace_zero_on_real_span _ (hD n) _ (hD m) h]
      exact le_abs.2 (Or.inl (by linarith))
  have hC : CauchySeq fun k => (R.E (u k)).f 0 := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu (ε ^ 2) (by positivity)
    exact ⟨N, fun m hm n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ((hd m n).trans_lt (hN m hm n hn))⟩
  obtain ⟨Y, h₁, h₂, h₃⟩ := exists_limit_of_cauchy _ (fun m n => R.compat _ (hD m) _ (hD n)) hC
  exact ⟨Y, ⟨h₁, h₂⟩, h₃⟩

include R in
theorem exists_right_continuous_of_dense (hD : Dense D) : ∃ R' : ControlData X P₀ lo univ,
    ∀ t, ContinuousWithinAt (fun t => pairing4 (R'.E t) (R'.E t)) (Ici t) t := by
  choose σ hσ hSigmaDNe hSigma12 using fun t => hD.exists_seq_strictAnti_tendsto t
  choose E' hRenamed hc using fun t => R.exists_compatible_refinement (hσ t).antitone fun k => (hSigmaDNe t k).2
  have ev : ∀ t s, t < s → ∀ᶠ k in atTop, σ t k < s := fun t s h =>
    (hSigma12 t).eventually (gt_mem_nhds h)
  have hK : ∀ t, ∀ s ∈ D, t < s → pairing4 (E' t) (E' t) ≤ pairing4 (R.E s) (R.E s) := fun t s hs h =>
    le_of_tendsto (hRenamed t).pairing_self ((ev t s h).mono fun k hk => R.pairing_self_mono (hSigmaDNe t k).2 hs hk.le)
  have hmono : Monotone fun t => pairing4 (E' t) (E' t) := fun t t' h =>
    ge_of_tendsto (hRenamed t').pairing_self (Eventually.of_forall fun k =>
      hK t _ (hSigmaDNe t' k).2 (h.trans_lt (hSigmaDNe t' k).1))
  have hCompatExtension : ∀ t W, (∀ s ∈ D, Compatible3 (R.E s) W) → Compatible3 (E' t) W := fun t W h =>
    hc t W fun k => h _ (hSigmaDNe t k).2
  have hCompatSelectedE : ∀ t t' m n, Compatible3 (R.E (σ t m)) (R.E (σ t' n)) := fun t t' m n =>
    R.compat _ (hSigmaDNe t m).2 _ (hSigmaDNe t' n).2
  have hPairingEqSelfOfLt : ∀ s t, s < t → pairing4 (E' s) (E' t) = pairing4 (E' s) (E' s) := fun s t h => by
    have h₁ : ∀ r ∈ D, r < t → pairing4 (E' t) (R.E r) = pairing4 (R.E r) (R.E r) := fun r hr hRLtT =>
      tendsto_nhds_unique ((hRenamed t).pairing4 _) (tendsto_const_nhds.congr fun k =>
        (R.trace_zero_on_real_span r hr _ (hSigmaDNe t k).2 (hRLtT.trans (hSigmaDNe t k).1).le).symm.trans (pairing_comm2 _ _))
    exact tendsto_nhds_unique ((hRenamed s).pairing4 (E' t)) ((hRenamed s).pairing_self.congr'
      ((ev s t h).mono fun k hk => (h₁ _ (hSigmaDNe s k).2 hk).symm.trans (pairing_comm2 _ _)))
  have hCompatQX : ∀ s ∈ D, Compatible3 (R.Q s) X := fun s hs => R.compatible_sum_of_compatible hs R.hCompatX (R.base s hs)
  have hCompatSelectedQ : ∀ t m n, Compatible3 (R.Q (σ t m)) (R.Q (σ t n)) := fun t m n =>
    R.compatible_sum_of_compatible (hSigmaDNe t m).2 (R.compatible_sum_of_compatible (hSigmaDNe t n).2 (compatible_refl P₀) (R.compatBase _ (hSigmaDNe t n).2)).symm
      (R.compatible_sum_of_compatible (hSigmaDNe t n).2 (R.compatBase _ (hSigmaDNe t m).2).symm (hCompatSelectedE t t n m)).symm
  have hCompatScaledE : ∀ t, Compatible3 P₀ (((p : ℝ≥0) - 1) • E' t) := fun t =>
    compatible_smul_right (hCompatExtension t P₀ R.compatBase).symm _
  have hQ : ∀ t, HasTaggedMatrixLimit (fun k => R.Q (σ t k)) (P₀.box _ (hCompatScaledE t)) := fun t =>
    limit_of_sum_certificates (fun k => R.sum _ (hSigmaDNe t k).2) (is_sum_box _) (ultraproduct_const P₀)
      (ultraproduct_smul tendsto_const_nhds (hRenamed t))
  refine ⟨⟨E', fun t => P₀.box _ (hCompatScaledE t), R.hCompatX, fun t _ => hCompatExtension t X R.base,
    fun t _ => hCompatExtension t P₀ R.compatBase, fun s _ t _ => hCompatExtension s _ fun r hr =>
      (hCompatExtension t _ fun r' hr' => R.compat r' hr' r hr).symm, fun s _ t _ h => ?_,
    fun s _ t _ h => h.eq_or_lt.elim (fun e => by rw [e]) (hPairingEqSelfOfLt s t), fun t _ h => ?_,
    fun t _ h => ?_, fun t _ => is_sum_box _, fun t _ => ?_, fun t _ h => ?_⟩, fun t => ?_⟩
  · rcases h.eq_or_lt with rfl | h
    · exact Le.refl2 _
    exact le_of_limits ((ev s t h).mono fun k hk =>
      R.mono _ (hSigmaDNe s k).2 _ (hSigmaDNe t k).2 (hk.trans (hSigmaDNe t k).1).le)
      (hCompatSelectedE s s) (hCompatSelectedE s t) (hCompatSelectedE t t) (hRenamed s) (hRenamed t)
  · exact tendsto_nhds_unique (hRenamed t).pairing_self (tendsto_const_nhds.congr'
      ((ev t lo h).mono fun k hk => (R.bot _ (hSigmaDNe t k).2 hk).symm))
  · have e := fun k => R.top _ (hSigmaDNe t k).2 (h.trans (hSigmaDNe t k).1.le)
    exact ⟨tendsto_nhds_unique (hRenamed t).1 (tendsto_const_nhds.congr fun k => (e k).1.symm),
      tendsto_nhds_unique (hRenamed t).2 (tendsto_const_nhds.congr fun k => (e k).2.symm)⟩
  · exact le_of_limits (Eventually.of_forall fun k => R.lower _ (hSigmaDNe t k).2)
      (fun _ _ => (compatible_refl X).smul _ _)
      (fun _ n => compatible_smul_left (hCompatQX _ (hSigmaDNe t n).2).symm _) (hCompatSelectedQ t)
      (ultraproduct_smul ((continuous_real_toNNReal.tendsto _).comp ((hSigma12 t).min tendsto_const_nhds))
        (ultraproduct_const X)) (hQ t)
  · exact le_of_limits (Eventually.of_forall fun k => R.upper _ (hSigmaDNe t k).2 (h.trans (hSigmaDNe t k).1.le))
      (hCompatSelectedQ t) (fun m _ => compatible_smul_right (hCompatQX _ (hSigmaDNe t m).2) _)
      (fun _ _ => (compatible_refl X).smul _ _) (hQ t)
      (ultraproduct_smul ((continuous_real_toNNReal.tendsto _).comp ((hSigma12 t).const_mul _)) (ultraproduct_const X))
  refine tendsto_order.2 ⟨fun b hb => eventually_nhdsWithin_of_forall fun t' ht' =>
    hb.trans_le (hmono ht'), fun b hb => ?_⟩
  obtain ⟨k, hk⟩ := ((hRenamed t).pairing_self.eventually (gt_mem_nhds hb)).exists
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (hSigmaDNe t k).1)] with t' ht'
  exact (hK t' _ (hSigmaDNe t k).2 ht').trans_lt hk
end ControlData

end AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
