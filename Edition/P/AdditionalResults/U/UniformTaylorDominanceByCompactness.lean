/- Reading edition
P.M28201 · One pair (μ, κ) that works for every linear combination

Write aₗ(f, ζ) for the l-th Taylor coefficient of f at ζ. P.M11339 calls f Taylor-dominated at
ζ with data (μ, κ, ρ) when κ ≥ 1, f is holomorphic on |t − ζ| < 2ρ, and some l ≤ μ has
aₗ ≠ 0 and |f(t)| ≤ κ|aₗ|ρˡ for |t − ζ| ≤ ρ. Let g₁, …, g_N be holomorphic on a connected
open set Ω, let K be compact, and let 0 < ρ ≤ 1 with the disc of radius 2ρ about each point of
K inside Ω. Then one pair (μ, κ) serves every combination f_v = ∑ vⱼgⱼ that is not zero on Ω,
at every ζ in K (source lines 239–284).

Lower bound. If f_v is not zero on Ω, the identity theorem gives a nonzero Taylor coefficient
at each ζ (lines 60–81). The pairs (ζ, v) for which one of a₀, …, a_μ is nonzero form an open
set, and these sets grow with μ. Hence a single μ covers a compact set of pairs (lines 83–109).
There |a₀| + … + |a_μ| has a positive minimum, so some l ≤ μ has |aₗ| ≥ δ, where δ is that
minimum divided by μ + 1 (lines 115–130).

Choice of v. If the gⱼ are dependent, f_v can vanish on the unit sphere. The proof therefore
takes a complement C of the space {v : f_v = 0} and uses the unit sphere of C
(lines 161–180 and 242–258). Every f_v agrees on Ω with f_c for some c in C, and scaling
removes the condition |c| = 1.

Upper bound. |f_c| ≤ B|c| on the discs of radius ρ (lines 132–159). This gives
κ = 1 + 1/δ + B/(δρ^μ) (line 185). The condition ρ ≤ 1 is used as ρ^μ ≤ ρˡ (line 214).
Lines 286–307 treat independent gⱼ and add |v| ≤ κ|aₗ|.

P.M25400 uses the result with ρ = 1/8 on the unit disc.
-/

import Mathlib
import P.AdditionalResults.T.TaylorDominanceStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.UniformDominance

open Metric Filter Topology
open scoped Pointwise

noncomputable section

def jetCombination {N : ℕ} (g : Fin N → ℂ → ℂ) (l : ℕ) (p : ℂ × (Fin N → ℂ)) : ℂ :=
  ∑ j, p.2 j * taylorCoeff l (g j) p.1

def jetNorm {N : ℕ} (g : Fin N → ℂ → ℂ) (μ : ℕ) (p : ℂ × (Fin N → ℂ)) : ℝ :=
  ∑ l ∈ Finset.range (μ + 1), ‖jetCombination g l p‖

theorem differentiableOn_lin_comb {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (v : Fin N → ℂ) :
    DifferentiableOn ℂ (fun u => ∑ j, v j * g j u) Ω :=
  DifferentiableOn.fun_sum (fun j _ => (hg j).const_mul (v j))

theorem taylorCoeff_lin_comb {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (hOpen12 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) (v : Fin N → ℂ) {ζ : ℂ} (hζ : ζ ∈ Ω) :
    taylorCoeff l (fun u => ∑ j, v j * g j u) ζ = ∑ j, v j * taylorCoeff l (g j) ζ := by
  have hc : ∀ j, ContDiffAt ℂ l (g j) ζ := fun j =>
    ((hg j).contDiffOn hOpen12).contDiffAt (hOpen12.mem_nhds hζ)
  unfold taylorCoeff
  rw [iteratedDeriv_fun_sum (fun j _ => contDiffAt_const.mul (hc j))]
  simp only [iteratedDeriv_const_mul (v _) (hc _), smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

theorem continuousOn_taylorCoeff {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (hOpen12 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) (j : Fin N) :
    ContinuousOn (fun ζ => taylorCoeff l (g j) ζ) Ω := by
  have h := ((hg j).analyticOnNhd hOpen12).iterated_deriv l
  simp only [taylorCoeff, iteratedDeriv_eq_iterate, smul_eq_mul]
  exact continuousOn_const.mul h.continuousOn

theorem continuousOn_jetCombination {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (hOpen12 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (l : ℕ) :
    ContinuousOn (jetCombination g l) (Ω ×ˢ Set.univ) := by
  unfold jetCombination
  apply continuousOn_finsetSum
  intro j _
  refine ((continuous_apply j).comp continuous_snd).continuousOn.mul ?_
  exact (continuousOn_taylorCoeff g Ω hOpen12 hg l j).comp continuousOn_fst (fun p hp => hp.1)

theorem continuousOn_jetNormSum {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω : Set ℂ) (hOpen12 : IsOpen Ω)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (μ : ℕ) :
    ContinuousOn (jetNorm g μ) (Ω ×ˢ Set.univ) := by
  unfold jetNorm
  apply continuousOn_finsetSum
  intro l _
  exact (continuousOn_jetCombination g Ω hOpen12 hg l).norm

theorem exists_taylorCoeff_ne_zero {f : ℂ → ℂ} {Ω : Set ℂ} (hOpen12 : IsOpen Ω) (hc : IsConnected Ω)
    (hf : DifferentiableOn ℂ f Ω) (hNonzero : ∃ u ∈ Ω, f u ≠ 0) {ζ : ℂ} {r : ℝ}
    (hb : ball ζ r ⊆ Ω) (hr : 0 < r) : ∃ l, taylorCoeff l f ζ ≠ 0 := by
  by_contra h
  push_neg at h
  have hd : ∀ n, iteratedDeriv n f ζ = 0 := by
    intro n
    have h1 := h n
    unfold taylorCoeff at h1
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 (inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)))
    · exact h2
  have hz : ∀ z ∈ ball ζ r, f z = 0 := by
    intro z hz
    rw [← Complex.taylorSeries_eq_on_ball' hz (hf.mono hb)]
    simp [hd]
  have hEventuallyEq9 : f =ᶠ[𝓝 ζ] 0 := by
    filter_upwards [ball_mem_nhds ζ hr] with z hz' using hz z hz'
  have h0 := (hf.analyticOnNhd hOpen12).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    hc.isPreconnected (hb (mem_ball_self hr)) hEventuallyEq9
  obtain ⟨u, hu, hfu⟩ := hNonzero
  exact hfu (h0 hu)

theorem exists_uniform_derivative_lower_bound {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ) (hOpen12 : IsOpen Ω)
    (hc : IsConnected Ω) (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) (S : Set (Fin N → ℂ)) (hS : IsCompact S)
    (hSn : ∀ v ∈ S, ∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0) :
    ∃ (μ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ ζ ∈ K, ∀ v ∈ S, ∃ l ≤ μ, δ ≤ ‖jetCombination g l (ζ, v)‖ := by
  have hKSubset : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  let O : ℕ → Set (ℂ × (Fin N → ℂ)) := fun μ => (Ω ×ˢ Set.univ) ∩ jetNorm g μ ⁻¹' Set.Ioi 0
  have hO : ∀ μ, IsOpen (O μ) := fun μ =>
    (continuousOn_jetNormSum g Ω hOpen12 hg μ).isOpen_inter_preimage (hOpen12.prod isOpen_univ) isOpen_Ioi
  have hmono : Monotone O := by
    intro a b hab p hp
    refine ⟨hp.1, ?_⟩
    have h1 : jetNorm g a p ≤ jetNorm g b p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
        (fun _ _ _ => norm_nonneg _)
    exact lt_of_lt_of_le hp.2 h1
  have hcov : K ×ˢ S ⊆ ⋃ μ, O μ := by
    rintro ⟨ζ, v⟩ ⟨hζ, hWitness⟩
    obtain ⟨l, hl⟩ := exists_taylorCoeff_ne_zero hOpen12 hc (differentiableOn_lin_comb g Ω hg v) (hSn v hWitness) (hb ζ hζ)
      (by linarith)
    rw [taylorCoeff_lin_comb g Ω hOpen12 hg l v (hKSubset hζ)] at hl
    refine Set.mem_iUnion.2 ⟨l, ⟨hKSubset hζ, trivial⟩, ?_⟩
    show 0 < jetNorm g l (ζ, v)
    have h2 : 0 < ‖jetCombination g l (ζ, v)‖ := norm_pos_iff.2 hl
    exact lt_of_lt_of_le h2 (Finset.single_le_sum (f := fun l' => ‖jetCombination g l' (ζ, v)‖)
      (fun _ _ => norm_nonneg _) (Finset.self_mem_range_succ l))
  obtain ⟨μ, hμ⟩ := (hK.prod hS).elim_directed_cover O hO hcov hmono.directed_le
  rcases (K ×ˢ S).eq_empty_or_nonempty with he | hNonzero
  · refine ⟨μ, 1, one_pos, fun ζ hζ v hWitness => ?_⟩
    have h3 : (ζ, v) ∈ K ×ˢ S := Set.mk_mem_prod hζ hWitness
    rw [he] at h3
    exact absurd h3 (Set.notMem_empty _)
  obtain ⟨p0, hp0, hMinOn⟩ := (hK.prod hS).exists_isMinOn hNonzero
    ((continuousOn_jetNormSum g Ω hOpen12 hg μ).mono (Set.prod_mono hKSubset (Set.subset_univ _)))
  have hpos : 0 < jetNorm g μ p0 := (hμ hp0).2
  refine ⟨μ, jetNorm g μ p0 / (μ + 1), by positivity, fun ζ hζ v hWitness => ?_⟩
  by_contra hcon
  push_neg at hcon
  have h1 : jetNorm g μ (ζ, v) < jetNorm g μ p0 := by
    calc jetNorm g μ (ζ, v) = ∑ l ∈ Finset.range (μ + 1), ‖jetCombination g l (ζ, v)‖ := rfl
      _ < ∑ _l ∈ Finset.range (μ + 1), jetNorm g μ p0 / (μ + 1) :=
          Finset.sum_lt_sum_of_nonempty ⟨0, by simp⟩
            (fun l hl => hcon l (by simp at hl; omega))
      _ = jetNorm g μ p0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          field_simp
  exact absurd (isMinOn_iff.1 hMinOn _ (Set.mk_mem_prod hζ hWitness)) (not_le.2 h1)

theorem exists_lin_comb_bound {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ)
    (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ζ ∈ K, ∀ t ∈ closedBall ζ ρ, ∀ v : Fin N → ℂ,
      ‖∑ j, v j * g j t‖ ≤ ‖v‖ * B := by
  have hK' : IsCompact (K + closedBall (0 : ℂ) ρ) := hK.add (isCompact_closedBall 0 ρ)
  have hThickenSub : K + closedBall (0 : ℂ) ρ ⊆ Ω := by
    rintro _ ⟨ζ, hζ, w, hw, rfl⟩
    apply hb ζ hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    rw [mem_closedBall, dist_zero_right] at hw
    linarith
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn (f := fun x => ∑ j, ‖g j x‖)
    (continuousOn_finsetSum _ (fun j _ => ((hg j).continuousOn.mono hThickenSub).norm))
  refine ⟨max C 0, le_max_right _ _, fun ζ hζ t ht v => ?_⟩
  have htMem : t ∈ K + closedBall (0 : ℂ) ρ := by
    refine ⟨ζ, hζ, t - ζ, ?_, by ring⟩
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact ht
  have h1 := hC t htMem
  rw [Real.norm_eq_abs] at h1
  calc ‖∑ j, v j * g j t‖ ≤ ∑ j, ‖v j * g j t‖ := norm_sum_le _ _
    _ = ∑ j, ‖v j‖ * ‖g j t‖ := by simp only [norm_mul]
    _ ≤ ∑ j, ‖v‖ * ‖g j t‖ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (norm_le_pi_norm v j) (norm_nonneg _))
    _ = ‖v‖ * ∑ j, ‖g j t‖ := by rw [Finset.mul_sum]
    _ ≤ ‖v‖ * max C 0 := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (h1.trans (le_max_left _ _))) (norm_nonneg _)

theorem combine4 {N : ℕ} (g : Fin N → ℂ → ℂ) (Ω K : Set ℂ) (ρ : ℝ) (hOpen12 : IsOpen Ω)
    (hc : IsConnected Ω) (hg : ∀ j, DifferentiableOn ℂ (g j) Ω) (hK : IsCompact K) (hρ : 0 < ρ)
    (hRhoLe14 : ρ ≤ 1) (hb : ∀ ζ ∈ K, ball ζ (2 * ρ) ⊆ Ω) (C : Submodule ℂ (Fin N → ℂ))
    (hC : ∀ c ∈ C, c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0) :
    ∃ (μ : ℕ) (κ : ℝ), 1 ≤ κ ∧ ∀ c ∈ C, c ≠ 0 → ∀ ζ ∈ K, ∃ l ≤ μ,
      taylorCoeff l (fun u => ∑ j, c j * g j u) ζ ≠ 0 ∧
      (∀ t ∈ closedBall ζ ρ,
        ‖∑ j, c j * g j t‖ ≤ κ * ‖taylorCoeff l (fun u => ∑ j, c j * g j u) ζ‖ * ρ ^ l) ∧
      ‖c‖ ≤ κ * ‖taylorCoeff l (fun u => ∑ j, c j * g j u) ζ‖ := by
  have hKSubset : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  have hS : IsCompact (sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ))) :=
    (isCompact_sphere 0 1).inter_right C.closed_of_finiteDimensional
  have hSn : ∀ v ∈ sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ)),
      ∃ u ∈ Ω, ∑ j, v j * g j u ≠ 0 := by
    rintro v ⟨hv1, hvSecond⟩
    refine hC v hvSecond ?_
    intro h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hv1
    exact zero_ne_one hv1
  obtain ⟨μ, δ, hδ, hμ⟩ := exists_uniform_derivative_lower_bound g Ω K ρ hOpen12 hc hg hK hρ hb _ hS hSn
  obtain ⟨B, hB0, hB⟩ := exists_lin_comb_bound g Ω K ρ hg hK hρ hb
  have hRhoPowPos : 0 < ρ ^ μ := pow_pos hρ μ
  have hInvDeltaNonneg : 0 ≤ 1 / δ := by positivity
  have hRatioNonneg : 0 ≤ B / (δ * ρ ^ μ) := by positivity
  refine ⟨μ, 1 + 1 / δ + B / (δ * ρ ^ μ), by linarith, ?_⟩
  intro c hcMem6 hc0 ζ hζ
  have hNormPos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hNormNeZero : ((‖c‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hNormPos.ne'
  obtain ⟨c', hc'⟩ : ∃ c' : Fin N → ℂ, c' = ((‖c‖ : ℝ) : ℂ)⁻¹ • c := ⟨_, rfl⟩
  have hUnitMem : c' ∈ sphere (0 : Fin N → ℂ) 1 ∩ (C : Set (Fin N → ℂ)) := by
    refine ⟨?_, hc' ▸ C.smul_mem _ hcMem6⟩
    rw [mem_sphere_zero_iff_norm, hc', norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hNormPos]
    field_simp
  have hcEqSmul : c = ((‖c‖ : ℝ) : ℂ) • c' := by rw [hc', smul_inv_smul₀ hNormNeZero]
  obtain ⟨l, hlLe2, hl⟩ := hμ ζ hζ c' hUnitMem
  have hAdjointScale : taylorCoeff l (fun u => ∑ j, c j * g j u) ζ =
      ((‖c‖ : ℝ) : ℂ) * ∑ j, c' j * taylorCoeff l (g j) ζ := by
    rw [taylorCoeff_lin_comb g Ω hOpen12 hg l c (hKSubset hζ)]
    conv_lhs => rw [hcEqSmul]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hnorm : ‖taylorCoeff l (fun u => ∑ j, c j * g j u) ζ‖ = ‖c‖ * ‖jetCombination g l (ζ, c')‖ := by
    rw [hAdjointScale, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNormPos]
    rfl
  have ha : 0 < ‖jetCombination g l (ζ, c')‖ := lt_of_lt_of_le hδ hl
  refine ⟨l, hlLe2, ?_, ?_, ?_⟩
  · intro h0
    rw [h0, norm_zero] at hnorm
    have : 0 < ‖c‖ * ‖jetCombination g l (ζ, c')‖ := mul_pos hNormPos ha
    linarith
  · intro t ht
    have h1 := hB ζ hζ t ht c
    rw [hnorm]
    have hRhoPowLe : ρ ^ μ ≤ ρ ^ l := pow_le_pow_of_le_one hρ.le hRhoLe14 hlLe2
    have hRatioLe : B / (δ * ρ ^ μ) ≤ 1 + 1 / δ + B / (δ * ρ ^ μ) := by linarith
    have h2 : B / (δ * ρ ^ μ) * (‖c‖ * δ) * ρ ^ μ = ‖c‖ * B := by
      field_simp
    calc ‖∑ j, c j * g j t‖ ≤ ‖c‖ * B := h1
      _ = B / (δ * ρ ^ μ) * (‖c‖ * δ) * ρ ^ μ := h2.symm
      _ ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * (‖c‖ * ‖jetCombination g l (ζ, c')‖) * ρ ^ l := by
          apply mul_le_mul _ hRhoPowLe hRhoPowPos.le (by positivity)
          exact mul_le_mul hRatioLe (mul_le_mul_of_nonneg_left hl hNormPos.le) (by positivity)
            (by linarith)
  · rw [hnorm]
    have h3 : 1 ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * ‖jetCombination g l (ζ, c')‖ := by
      calc (1 : ℝ) = 1 / δ * δ := by field_simp
        _ ≤ (1 + 1 / δ + B / (δ * ρ ^ μ)) * ‖jetCombination g l (ζ, c')‖ :=
            mul_le_mul (by linarith) hl hδ.le (by linarith)
    nlinarith

end

end ModularUnlikelyIntersections.A.UniformDominance

namespace ModularUnlikelyIntersections.A

open Metric Filter Topology

theorem uniform_bound_on_compact : UniformTaylorDominance := by
  intro N g Ω K ρ hOpen12 hc hg hK hρ hRhoLe14 hb
  have hKSubset : K ⊆ Ω := fun ζ hζ => hb ζ hζ (mem_ball_self (by linarith))
  let T : (Fin N → ℂ) →ₗ[ℂ] (Ω → ℂ) :=
    { toFun := fun v u => ∑ j, v j * g j u
      map_add' := fun v w => by
        funext u
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        funext u
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
  obtain ⟨C, hCompl⟩ := Submodule.exists_isCompl (LinearMap.ker T)
  have hC : ∀ c ∈ C, c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0 := by
    intro c hcMem6 hc0
    by_contra h
    push_neg at h
    have hcKer : c ∈ LinearMap.ker T := LinearMap.mem_ker.2 (funext fun u => h u.1 u.2)
    have h5 : c ∈ LinearMap.ker T ⊓ C := ⟨hcKer, hcMem6⟩
    rw [hCompl.inf_eq_bot, Submodule.mem_bot] at h5
    exact hc0 h5
  obtain ⟨μ, κ, hκ, hCombine10⟩ := UniformDominance.combine4 g Ω K ρ hOpen12 hc hg hK hρ hRhoLe14 hb C hC
  refine ⟨μ, κ, fun v hWitness ζ hζ => ?_⟩
  obtain ⟨w, hw, c, hcMem6, hwc⟩ : ∃ w ∈ LinearMap.ker T, ∃ c ∈ C, w + c = v :=
    Submodule.mem_sup.1 (by rw [hCompl.sup_eq_top]; exact Submodule.mem_top)
  have hfw : ∀ u ∈ Ω, ∑ j, w j * g j u = 0 := fun u hu =>
    congrFun (LinearMap.mem_ker.1 hw) ⟨u, hu⟩
  have heq : ∀ u ∈ Ω, ∑ j, v j * g j u = ∑ j, c j * g j u := by
    intro u hu
    rw [← hwc]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hfw u hu, zero_add]
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨u, hu, hNonzero⟩ := hWitness
    apply hNonzero
    rw [heq u hu]
    simp
  obtain ⟨l, hlLe2, hNonzero, hDerivBound5, -⟩ := hCombine10 c hcMem6 hc0 ζ hζ
  have hEventuallyEq9 : (fun u => ∑ j, v j * g j u) =ᶠ[𝓝 ζ] (fun u => ∑ j, c j * g j u) := by
    filter_upwards [hOpen12.mem_nhds (hKSubset hζ)] with u hu using heq u hu
  have hAdjointEq : taylorCoeff l (fun u => ∑ j, v j * g j u) ζ = taylorCoeff l (fun u => ∑ j, c j * g j u) ζ := by
    unfold taylorCoeff
    rw [hEventuallyEq9.iteratedDeriv_eq l]
  refine ⟨hκ, (UniformDominance.differentiableOn_lin_comb g Ω hg v).mono (hb ζ hζ), l, hlLe2, hAdjointEq ▸ hNonzero, fun t ht => ?_⟩
  show ‖∑ j, v j * g j t‖ ≤ _
  rw [hAdjointEq, heq t (hb ζ hζ (closedBall_subset_ball (by linarith) ht))]
  exact hDerivBound5 t ht

theorem uniform_bound_of_linear_independence : MultiplicityBound := by
  intro N g Ω K ρ hOpen12 hc hg hK hρ hRhoLe14 hb hli
  have hC : ∀ c ∈ (⊤ : Submodule ℂ (Fin N → ℂ)), c ≠ 0 → ∃ u ∈ Ω, ∑ j, c j * g j u ≠ 0 := by
    intro c _ hc0
    by_contra h
    push_neg at h
    apply hc0
    have hCoeffZero := Fintype.linearIndependent_iff.1 hli c (by
      funext u
      rw [Finset.sum_apply]
      simpa using h u u.2)
    funext j
    exact hCoeffZero j
  obtain ⟨μ, κ, hκ, hCombine10⟩ := UniformDominance.combine4 g Ω K ρ hOpen12 hc hg hK hρ hRhoLe14 hb ⊤ hC
  refine ⟨μ, κ, fun v ζ hζ => ?_⟩
  by_cases hWitness : v = 0
  · refine ⟨fun h => absurd hWitness h, 0, Nat.zero_le _, ?_⟩
    rw [hWitness, norm_zero]
    exact mul_nonneg (by linarith) (norm_nonneg _)
  · obtain ⟨l, hlLe2, hNonzero, hDerivBound5, hn⟩ := hCombine10 v Submodule.mem_top hWitness ζ hζ
    exact ⟨fun _ => ⟨hκ, (UniformDominance.differentiableOn_lin_comb g Ω hg v).mono (hb ζ hζ), l, hlLe2, hNonzero, hDerivBound5⟩,
      l, hlLe2, hn⟩

end ModularUnlikelyIntersections.A
