/- Reading edition
Extends compatible filtration pairs through Hilbert space limits and constructs an
integral realizing products of admissible functions as pairings and almost everywhere sums
as certified sums.
-/

module

public import P.PrimeCoordinates.P.PairingSumCertificateLemmas
public import P.Auxiliary.N.NonnegativeLpLocalBounds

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
  | sum {A B C f g} : IsCompatibleDecomposition A B C → DegreeCompatible A f → DegreeCompatible B g → DegreeCompatible C (f + g)
  | diff {A B C f g} : IsCompatibleDecomposition A B C → DegreeCompatible A f → DegreeCompatible C g → DegreeCompatible B (g - f)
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
  | lim _ _ hc _ h₁ => exact hc W h₁
theorem DegreeCompatible.pairing_eq_inner_of_generators (h : DegreeCompatible E e A f) (hW : ∀ i, Compatible3 (E i) W) (hw : ∀ i, pairing4 (E i) W = ⟪e i, w⟫_ℝ) :
    pairing4 A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs r₁ r₂ h₁ h₂ => rw [hs.pairing4 (r₁.realizations_compatible hW) (r₂.realizations_compatible hW), h₁, h₂, inner_add_left]
  | diff hs r₁ r₂ h₁ h₂ =>
    have := hs.pairing4 (r₁.realizations_compatible hW) (hs.compatible_right_of_sum (r₁.realizations_compatible hW) (r₂.realizations_compatible hW))
    rw [inner_sub_left]
    linarith
  | smul c _ h₁ => rw [pairing_smul_left, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.pairing4 W) (by simpa only [h₁] using hf.inner tendsto_const_nhds)
variable (hc : ∀ i j, Compatible3 (E i) (E j)) (he : ∀ i j, pairing4 (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem DegreeCompatible.pair2 (h : DegreeCompatible E e A f) (h' : DegreeCompatible E e B g) : Compatible3 A B ∧ pairing4 A B = ⟪f, g⟫_ℝ := by
  have h₁ : ∀ i, Compatible3 (E i) B := fun i => (h'.realizations_compatible fun j => hc j i).symm
  refine ⟨h.realizations_compatible h₁, h.pairing_eq_inner_of_generators h₁ fun i => ?_⟩
  rw [pairing_comm2, h'.pairing_eq_inner_of_generators (fun j => hc j i) fun j => he j i, real_inner_comm]
theorem DegreeCompatible.dist_eq2 (h : DegreeCompatible E e A f) (h' : DegreeCompatible E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_pairing_expansion, (h.pair2 hc he h).2, (h'.pair2 hc he h').2,
    (h.pair2 hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring
theorem is_closed_realizable_vectors : IsClosed {f | ∃ A, DegreeCompatible E e A f} := by
  refine IsSeqClosed.isClosed fun f g hf hg => ?_
  choose A hA using hf
  have hCauchyAtZero : CauchySeq fun k => (A k).f 0 := by
    have := hg.cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [(hA _).dist_eq2 hc he (hA _)] using this
  obtain ⟨B, h₁, h₂, h₃⟩ := exists_limit_of_cauchy A (fun m k => ((hA m).pair2 hc he (hA k)).1) hCauchyAtZero
  exact ⟨B, .lim hA ⟨h₁, h₂⟩ h₃ hg⟩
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
  simp [h₁, h₂, mul_comm]

theorem exists_representation [IsFiniteMeasure n] (E : ℝ → EquivariantFiltrationPair a) (hc : ∀ s t, Compatible3 (E s) (E t))
    (hle : ∀ s t, s ≤ t → Le (E s) (E t)) (hip : ∀ s t, s ≤ t → pairing4 (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, Compatible3 (E t) W) → ∀ φ, IsAdmissibleExtension n φ → Compatible3 (J.I φ) W := by
  let e : ℝ → Lp ℝ 2 n := fun t => indicator2 n (measurableSet_Iic (a := t))
  have hInnerOfLe : ∀ s t, s ≤ t → ⟪e s, e t⟫_ℝ = n.real (Iic s) := fun s t hst => by
    simp only [e, indicator2]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_eq_left.2 (Iic_subset_Iic.2 hst)]
  have he : ∀ s t, pairing4 (E s) (E t) = ⟪e s, e t⟫_ℝ := fun s t => by
    rcases le_total s t with h | h
    · rw [hip s t h, hInnerOfLe s t h]
    · rw [pairing_comm2, hip t s h, real_inner_comm, hInnerOfLe t s h]
  have hex : ∀ f : Lp ℝ 2 n, 0 ≤ᵐ[n] f → ∃ A, DegreeCompatible E e A f := fun f hf => by
    refine closed_cone_of_Ioc_indicators (is_closed_realizable_vectors hc he) ?_ ?_ ?_ hf
    · rintro f ⟨A, hA⟩ g ⟨B, hB⟩
      exact ⟨_, .sum (is_sum_box (hA.pair2 hc he hB).1) hA hB⟩
    · rintro c f ⟨A, hA⟩
      exact ⟨_, hA.smul c⟩
    · intro s t hst
      obtain ⟨V, hV⟩ := hle s t hst
      refine ⟨V, ?_⟩
      convert DegreeCompatible.diff hV (.gen s) (.gen t) using 1
      rw [eq_sub_iff_add_eq, add_comm]
      simp only [e, indicator2]
      rw [← indicatorConstLp_disjoint_union _ _ _ _ (Iic_disjoint_Ioc le_rfl)]
      congr 1
      exact Iic_union_Ioc_eq_Iic hst
  have hex' : ∀ φ, ∃ A, ∀ h : IsAdmissibleExtension n φ, DegreeCompatible E e A (h.1.toLp φ) := fun φ => by
    by_cases h : IsAdmissibleExtension n φ
    · obtain ⟨A, hA⟩ := hex (h.1.toLp φ) (by filter_upwards [h.1.coeFn_toLp, h.2] with x h₁ h₂ using h₁ ▸ h₂)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨E 0, fun h' => absurd h' h⟩
  choose I hI using hex'
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).pair2 hc he (hI _ hψ)).1,
    fun hφ hψ => ((hI _ hφ).pair2 hc he (hI _ hψ)).2.trans (inner_to_lp_eq_integral_mul _ _)⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).realizations_compatible hW⟩
  have hφ : IsAdmissibleExtension n ((Iic t).indicator 1) := (IsAdmissibleExtension.const zero_le_one).indicator3 measurableSet_Iic
  have r₁ : DegreeCompatible E e (I _) (e t) := hI _ hφ
  have r₂ : DegreeCompatible E e (E t) (e t) := .gen t
  refine eqv_of_pairing_expansion_nonpos (r₁.pair2 hc he r₂).1 ?_
  rw [(r₁.pair2 hc he r₁).2, (r₂.pair2 hc he r₂).2, (r₁.pair2 hc he r₂).2]
  linarith

namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem sum_certificate_of_ae_add (hφ : IsAdmissibleExtension n φ) (hψ : IsAdmissibleExtension n ψ) (hχ : IsAdmissibleExtension n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    IsCompatibleDecomposition (J.I φ) (J.I ψ) (J.I χ) := by
  have key : ∀ {ω}, IsAdmissibleExtension n ω → pairing4 (J.I χ) (J.I ω) = pairing4 (J.I φ) (J.I ω) + pairing4 (J.I ψ) (J.I ω) := fun hω => by
    rw [J.pairing2 hχ hω, J.pairing2 hφ hω, J.pairing2 hψ hω, ← integral_add (hφ.integrable_mul_comp hω) (hψ.integrable_mul_comp hω)]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, add_mul]
  exact sum_certificate_of_pairings (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ) (key hφ) (key hψ) (key hχ)
theorem eqv_smul (c : ℝ≥0) (hφ : IsAdmissibleExtension n φ) (hψ : IsAdmissibleExtension n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have key : ∀ {ω}, IsAdmissibleExtension n ω → pairing4 (J.I ψ) (J.I ω) = c * pairing4 (J.I φ) (J.I ω) := fun hω => by
    rw [J.pairing2 hψ hω, J.pairing2 hφ hω, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, mul_assoc]
  refine eqv_of_pairing_expansion_nonpos (compatible_smul_right (J.compat hψ hφ) c) ?_
  rw [pairing_smul_left, pairing_smul_right, pairing_smul_right, key hψ, pairing_comm2 (J.I φ) (J.I ψ), key hφ]
  linarith
theorem torsion_eq_iff_mod_eq (hφ : IsAdmissibleExtension n φ) (hψ : IsAdmissibleExtension n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [EquivariantFiltrationPair.one_smul3] using J.eqv_smul 1 hφ hψ (h.mono fun x hx => by simpa using hx)
end Integral

end AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
