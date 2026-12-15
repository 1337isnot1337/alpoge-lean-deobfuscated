/- Reading edition
Constructs filtration integrals from compatible monotone families by extending Hilbert
space realizations through limits and proves addition and scaling laws up to equivalence.
-/

module

public import P.PrimeCoordinates.F.FiltrationPairingAndLimitLaws
public import P.Auxiliary.N.NonnegativeL2FunctionsAndLocalization

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators InnerProductSpace
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair NonnegativeLp
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
section Rep
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ι → EquivariantFiltrationPair a) (e : ι → H)
inductive DegreeCompatible : EquivariantFiltrationPair a → H → Prop
  | gen (i) : DegreeCompatible (E i) (e i)
  | sum {A B C f g} : IsCompatibleSum A B C → DegreeCompatible A f → DegreeCompatible B g → DegreeCompatible C (f + g)
  | diff {A B C f g} : IsCompatibleSum A B C → DegreeCompatible A f → DegreeCompatible C g → DegreeCompatible B (g - f)
  | smul {A f} (c : ℝ≥0) : DegreeCompatible A f → DegreeCompatible (c • A) ((c : ℝ) • f)
  | lim {A : ℕ → EquivariantFiltrationPair a} {f : ℕ → H} {B g} : (∀ k, DegreeCompatible (A k) (f k)) → HasTaggedMatrixLimit A B →
      (∀ W, (∀ k, Compatible3 (A k) W) → Compatible3 B W) → Tendsto f atTop (𝓝 g) → DegreeCompatible B g
variable {E e} {A B W : EquivariantFiltrationPair a} {f g w : H}
theorem DegreeCompatible.realizations_compatible (h : DegreeCompatible E e A f) (hW : ∀ i, Compatible3 (E i) W) : Compatible3 A W := by
  induction h with
  | gen i => exact hW i
  | sum hs _ _ h₁ h₂ => exact hs.realizations_compatible h₁ h₂
  | diff hs _ _ h₁ h₂ => exact hs.compatible_right_of_sum h₁ h₂
  | smul c _ h₁ => exact compatible_smul_left h₁ c
  | lim _ _ hB _ h₁ => exact hB W h₁
theorem DegreeCompatible.pairing_eq_inner_of_generators (h : DegreeCompatible E e A f) (hW : ∀ i, Compatible3 (E i) W)
    (hw : ∀ i, pairing4 (E i) W = ⟪e i, w⟫_ℝ) : pairing4 A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs hA hB h₁ h₂ => rw [hs.pairing4 (hA.realizations_compatible hW) (hB.realizations_compatible hW), h₁, h₂, inner_add_left]
  | diff hs hA hC h₁ h₂ =>
    rw [inner_sub_left, ← h₁, ← h₂,
      hs.pairing4 (hA.realizations_compatible hW) (hs.compatible_right_of_sum (hA.realizations_compatible hW) (hC.realizations_compatible hW))]
    ring
  | smul c _ h₁ => rw [pairing_smul_left, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.pairing4 W) ((hf.inner tendsto_const_nhds).congr fun k => (h₁ k).symm)
variable (hc : ∀ i j, Compatible3 (E i) (E j)) (he : ∀ i j, pairing4 (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem DegreeCompatible.pair2 (h : DegreeCompatible E e A f) (h' : DegreeCompatible E e B g) : Compatible3 A B ∧ pairing4 A B = ⟪f, g⟫_ℝ := by
  have hB : ∀ i, Compatible3 (E i) B := fun i => (h'.realizations_compatible fun j => hc j i).symm
  refine ⟨h.realizations_compatible hB, h.pairing_eq_inner_of_generators hB fun i => ?_⟩
  rw [pairing_comm2, h'.pairing_eq_inner_of_generators (fun j => hc j i) (fun j => he j i), real_inner_comm]
theorem DegreeCompatible.dist_eq2 (h : DegreeCompatible E e A f) (h' : DegreeCompatible E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_pairing_expansion, (h.pair2 hc he h).2, (h'.pair2 hc he h').2,
    (h.pair2 hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring
theorem is_closed_realizable_vectors : IsClosed {f | ∃ A, DegreeCompatible E e A f} := by
  refine isClosed_of_closure_subset fun g hg => ?_
  obtain ⟨f, hf, hfg⟩ := mem_closure_iff_seq_limit.1 hg
  choose A hA using hf
  obtain ⟨Y, h₁, h₂, h₃⟩ := exists_limit_of_cauchy A (fun m k => ((hA m).pair2 hc he (hA k)).1) (by
    simpa only [Metric.cauchySeq_iff, fun m k => (hA m).dist_eq2 hc he (hA k)] using hfg.cauchySeq)
  exact ⟨Y, .lim hA (And.intro h₁ h₂) h₃ hfg⟩
end Rep
variable {n : Measure ℝ}
structure Integral (a : GroupAction2 (finitaryGL p) M) (n : Measure ℝ) where
  I : (ℝ → ℝ) → EquivariantFiltrationPair a
  compat : ∀ {φ ψ}, IsAdmissibleExtension n φ → IsAdmissibleExtension n ψ → Compatible3 (I φ) (I ψ)
  pairing2 : ∀ {φ ψ}, IsAdmissibleExtension n φ → IsAdmissibleExtension n ψ → pairing4 (I φ) (I ψ) = ∫ x, φ x * ψ x ∂n
theorem inner_to_lp_eq_integral_mul {φ ψ : ℝ → ℝ} (hφ : MemLp φ 2 n) (hψ : MemLp ψ 2 n) :
    ⟪hφ.toLp φ, hψ.toLp ψ⟫_ℝ = ∫ x, φ x * ψ x ∂n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply', conj_trivial]
theorem exists_integral_of_compatible_monotone [IsFiniteMeasure n] (E : ℝ → EquivariantFiltrationPair a) (hc : ∀ s t, Compatible3 (E s) (E t))
    (hle : ∀ s t, s ≤ t → Le (E s) (E t)) (hip : ∀ s t, s ≤ t → pairing4 (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, Compatible3 (E t) W) → ∀ φ, IsAdmissibleExtension n φ → Compatible3 (J.I φ) W := by
  have he : ∀ s t, pairing4 (E s) (E t) =
      ⟪indicator2 n (measurableSet_Iic (a := s)), indicator2 n (measurableSet_Iic (a := t))⟫_ℝ := fun s t => by
      rw [indicator2, indicator2, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Iic_inter_Iic]
      rcases le_total s t with h | h
      · rw [hip s t h, inf_of_le_left h]
      · rw [pairing_comm2, hip t s h, inf_of_le_right h]
  have hrep : ∀ φ (hφ : IsAdmissibleExtension n φ),
      ∃ A, DegreeCompatible E (fun t => indicator2 n (measurableSet_Iic (a := t))) A (hφ.1.toLp φ) :=
    fun φ hφ => closed_cone_of_Ioc_indicators (C := {v | ∃ A, DegreeCompatible E _ A v}) (is_closed_realizable_vectors hc he)
      (fun _ ⟨A, hA⟩ _ ⟨B, hB⟩ => ⟨_, .sum (is_sum_box (hA.pair2 hc he hB).1) hA hB⟩)
      (fun c _ ⟨A, hA⟩ => ⟨_, .smul c hA⟩) (fun s t h => by
        obtain ⟨Y, hY⟩ := hle s t h
        refine ⟨Y, ?_⟩
        convert DegreeCompatible.diff hY (.gen s) (.gen t) using 1
        rw [indicator2, indicator2, indicator2, indicatorConstLp, indicatorConstLp, indicatorConstLp, ← MemLp.toLp_sub]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => by
          rw [← Iic_sdiff_Iic, indicator_sdiff (Iic_subset_Iic.2 h)]))
      (by filter_upwards [hφ.1.coeFn_toLp, hφ.2] with x h₁ h₂; rw [h₁]; exact h₂)
  have : Nonempty (EquivariantFiltrationPair a) := ⟨E 0⟩
  choose! I hI using hrep
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).pair2 hc he (hI _ hψ)).1, fun hφ hψ => ?_⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).realizations_compatible hW⟩
  · rw [((hI _ hφ).pair2 hc he (hI _ hψ)).2, inner_to_lp_eq_integral_mul]
  have hA : DegreeCompatible E _ (I ((Iic t).indicator 1)) (indicator2 n (measurableSet_Iic (a := t))) :=
    hI _ ⟨memLp_indicator_const 2 measurableSet_Iic 1 (.inr (measure_ne_top n _)),
      .of_forall (indicator_nonneg fun _ _ => zero_le_one)⟩
  have hp := hA.pair2 hc he (.gen t)
  exact eqv_of_pairing_expansion_nonpos hp.1 (by rw [hp.2, (hA.pair2 hc he hA).2, he]; linarith)
namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem sum_certificate_of_ae_add (hφ : IsAdmissibleExtension n φ) (hψ : IsAdmissibleExtension n ψ) (hχ : IsAdmissibleExtension n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    IsCompatibleSum (J.I φ) (J.I ψ) (J.I χ) := by
  have k : ∀ {ρ}, IsAdmissibleExtension n ρ →
      ∫ x, χ x * ρ x ∂n = ∫ x, φ x * ρ x ∂n + ∫ x, ψ x * ρ x ∂n := fun hρ => by
    rw [← integral_add (hφ.integrable_mul_comp hρ) (hψ.integrable_mul_comp hρ)]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx, add_mul])
  exact sum_certificate_of_pairings (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ)
    (by simp only [J.pairing2, *, k hφ]) (by simp only [J.pairing2, *, k hψ]) (by simp only [J.pairing2, *, k hχ])
theorem eqv_smul (c : ℝ≥0) (hφ : IsAdmissibleExtension n φ) (hψ : IsAdmissibleExtension n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have k : ∀ {ρ}, IsAdmissibleExtension n ρ → ∫ x, ψ x * ρ x ∂n = c * ∫ x, φ x * ρ x ∂n := fun _ => by
    rw [← integral_const_mul]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx, mul_assoc])
  refine eqv_of_pairing_expansion_nonpos (compatible_smul_right (J.compat hψ hφ) c) ?_
  rw [pairing_smul_left, pairing_smul_right, pairing_smul_right, J.pairing2 hψ hψ, J.pairing2 hφ hφ, J.pairing2 hψ hφ, k hψ,
    k hφ, ← J.pairing2 hφ hψ, pairing_comm2, J.pairing2 hψ hφ, k hφ]
  linarith
theorem torsion_eq_iff_mod_eq (hφ : IsAdmissibleExtension n φ) (hψ : IsAdmissibleExtension n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [EquivariantFiltrationPair.one_smul3] using J.eqv_smul 1 hφ hψ (h.mono fun x hx => by simp [hx])
end Integral

end AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
