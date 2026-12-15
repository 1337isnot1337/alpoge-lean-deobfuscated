/- Reading edition
Proves presentations are unique, interpolate continuously and affinely in the shift
coefficients, and transport under rescaling, so that bad parameters are finite and the
rescaled limit step holds.
-/

import P.GeometricBounds.P.PresentationStepStatements
import P.GeometricBounds.E.EquivariantShiftedPlanePresentations
import P.GeometricBounds.C.ContinuousPlanePresentationDeformations

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
open Genus2 (SaturatedFiltration IsMonicPole)
open LaurentBasics (shift IsPlaneModel2)

variable {g n k d : ℕ}

private theorem presentation_unique (hUniform25 : UniformPresentationFamily) {M : PointedFiltration ℂ g n} (hM : M.IsStandard) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u v : MarkedPlanePresentation k d n}
    (hu : IsShiftPresentation M a a' u) (hWitness : IsShiftPresentation M a a' v) : u = v := by
  obtain ⟨w, θ, τ, -, -, -, h⟩ := hUniform25 g n k d Unit ⊤ M.order_nonpos_and_gap_encard_eq (fun _ => M) (fun _ => a) (fun _ => a') hk hg hd
    (fun _ => ⟨hM, rfl⟩) (fun _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  rw [((h ()).1 u).1 hu, ((h ()).1 v).1 hWitness]

private theorem exists_continuous_interpolated_presentation (hUniform25 : UniformPresentationFamily) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    {O : Set ℂ} (hO : IsOpen O) (hNonzero : O.Nonempty) {G : Finset ℕ} {M : ℂ → PointedFiltration ℂ g n}
    (hM : ∀ s ∈ O, (M s).IsStandard ∧ (M s).order_nonpos_and_gap_encard_eq = G) (hc : ∀ q, ContinuousOn (fun s => (M s).coordinate9 q) O)
    {α : ℂ → Fin k → ℂ} {α' : ℂ → Fin (k + 1) → ℂ} (hα : ∀ j, ContinuousOn (fun s => α s j) O)
    (hα' : ∀ j, ContinuousOn (fun s => α' s j) O) (a : Fin k → ℂ) :
    ∃ v : ℂ × ℂ → MarkedPlanePresentation k d n, ∀ s ∈ O, ∀ l, ContinuousAt v (s, l) ∧
      IsShiftPresentation (M s) ((1 - l) • α s + l • a) ((1 - l) • α' s) (v (s, l)) := by
  classical
  obtain ⟨s₀, hs₀⟩ := hNonzero
  let S : Subalgebra ℂ (ℂ × ℂ → ℂ) :=
    { carrier := {F | ContinuousOn F (O ×ˢ univ)}
      mul_mem' := fun h₁ h₂ => ContinuousOn.mul h₁ h₂
      add_mem' := fun h₁ h₂ => ContinuousOn.add h₁ h₂
      algebraMap_mem' := fun _ => continuousOn_const }
  have hfst : ∀ {F : ℂ → ℂ}, ContinuousOn F O → ContinuousOn (fun p : ℂ × ℂ => F p.1) (O ×ˢ univ) := fun h =>
    h.comp continuousOn_fst fun _ hp => hp.1
  have hsnd : ContinuousOn (fun p : ℂ × ℂ => 1 - p.2) (O ×ˢ univ) := continuousOn_const.sub continuousOn_snd
  let M₁ : ℂ × ℂ → PointedFiltration ℂ g n := fun p => if p.1 ∈ O then M p.1 else M s₀
  obtain ⟨v, θ, τ, h₁, h₂, h₃, h₄⟩ := hUniform25 g n k d (ℂ × ℂ) S G M₁ (fun p => (1 - p.2) • α p.1 + p.2 • a)
    (fun p => (1 - p.2) • α' p.1) hk hg hd
    (fun p => by
      by_cases hp : p.1 ∈ O
      · simpa [M₁, hp] using hM p.1 hp
      · simpa [M₁, hp] using hM s₀ hs₀)
    (fun q => ContinuousOn.congr (hfst (hc q)) fun p hp => by simp [M₁, hp.1])
    (fun j => (hsnd.mul (hfst (hα j))).add (continuousOn_snd.mul continuousOn_const))
    fun j => hsnd.mul (hfst (hα' j))
  refine ⟨v, fun s hs l => ⟨?_, ?_⟩⟩
  · have hn : O ×ˢ (univ : Set ℂ) ∈ 𝓝 (s, l) := (hO.prod isOpen_univ).mem_nhds ⟨hs, trivial⟩
    have hC : ∀ {F : ℂ × ℂ → ℂ}, F ∈ S → ContinuousAt F (s, l) := fun hF => ContinuousOn.continuousAt hF hn
    exact ((continuousAt_pi.2 fun i => hC (h₁ i)).prodMk (continuousAt_pi.2 fun i => hC (h₂ i))).prodMk
      (continuousAt_pi.2 fun i => (hC (h₃ i).1).prodMk (hC (h₃ i).2))
  · have h := ((h₄ (s, l)).1 (v (s, l))).2 rfl
    simpa [M₁, hs] using h

private theorem finite_bad_parameters (hUniform25 : UniformPresentationFamily) {M : PointedFiltration ℂ g n} (hM : M.IsStandard) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {α a : Fin k → ℂ} {α' : Fin (k + 1) → ℂ} {v : ℂ → MarkedPlanePresentation k d n}
    (hWitness : ∀ l, IsShiftPresentation M ((1 - l) • α + l • a) ((1 - l) • α') (v l)) (h0 : (v 0).Good) :
    {l | ¬(v l).Good}.Finite := by
  let P : ℂ[X] →ₐ[ℂ] ℂ → ℂ := AlgHom.pi fun l => Polynomial.aeval l
  have hconst : ∀ c : ℂ, (fun _ => c) ∈ P.range := fun c => P.range.algebraMap_mem c
  have hX : (fun l : ℂ => l) ∈ P.range := (AlgHom.mem_range _).2 ⟨X, funext fun l => by simp [P]⟩
  obtain ⟨w, θ, τ, -, -, -, h⟩ := hUniform25 g n k d ℂ P.range M.order_nonpos_and_gap_encard_eq (fun _ => M) (fun l => (1 - l) • α + l • a)
    (fun l => (1 - l) • α') hk hg hd (fun _ => ⟨hM, rfl⟩) (fun q => hconst _)
    (fun j => add_mem (mul_mem (sub_mem (hconst 1) hX) (hconst (α j))) (mul_mem hX (hconst (a j))))
    fun j => mul_mem (sub_mem (hconst 1) hX) (hconst (α' j))
  have hw : ∀ l, v l = w l := fun l => ((h l).1 (v l)).1 (hWitness l)
  obtain ⟨q, hq⟩ := (AlgHom.mem_range _).1 θ.2
  have hθ : ∀ l, θ.1 l = q.eval l := fun l => by rw [← hq]; simp [P]
  have hqPos2 : q ≠ 0 := fun h₀ => (h 0).2.1.2 (hw 0 ▸ h0) (by rw [hθ, h₀, eval_zero])
  refine (finite_setOfPred_isRoot hqPos2).subset fun l hl => ?_
  by_contra hr
  exact hl (hw l ▸ (h l).2.1.1 (by rwa [hθ]))

private theorem value_affine_combination (p : ℕ → ℂ) (l : ℂ) (y y' : ℂ⸨X⸩) :
    nonpositiveCoeffPairing p ((1 - l) • y + l • y') = (1 - l) * nonpositiveCoeffPairing p y + l * nonpositiveCoeffPairing p y' := by
  have hfin : ∀ z : ℂ⸨X⸩, (Function.support fun j : ℕ => z.coeff (-(j : ℤ)) * p j).Finite := fun z => by
    refine (Set.finite_Iic (-z.order).toNat).subset fun j hj => ?_
    by_contra h
    apply hj
    simp only [Set.mem_Iic, not_le] at h
    show z.coeff (-(j : ℤ)) * p j = 0
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), zero_mul]
  simp only [nonpositiveCoeffPairing, HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, add_mul, mul_assoc]
  rw [finsum_add_distrib ((hfin y).subset (Function.support_mul_subset_right _ _))
    ((hfin y').subset (Function.support_mul_subset_right _ _)), mul_finsum, mul_finsum]

private theorem shift_affine_combination (C : SaturatedFiltration ℂ g) (k : ℕ) (l : ℂ) (b b₁ : Fin k → ℂ) :
    shift C k ((1 - l) • b + l • b₁) = (1 - l) • shift C k b + l • shift C k b₁ := by
  simp only [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, smul_add,
    Finset.smul_sum]
  module

private theorem points_affine_combination {M : PointedFiltration ℂ g n} (l : ℂ) {b b₁ : Fin k → ℂ} {b' : Fin (k + 1) → ℂ}
    {v v₀ v₁ : MarkedPlanePresentation k d n} (hWitness : IsShiftPresentation M ((1 - l) • b + l • b₁) ((1 - l) • b') v) (h₀ : IsShiftPresentation M b b' v₀)
    (h₁ : IsShiftPresentation M b₁ 0 v₁) (i : Fin n) : v.2 i = (1 - l) • v₀.2 i + l • v₁.2 i := by
  have h' : (1 - l) • b' = (1 - l) • b' + l • (0 : Fin (k + 1) → ℂ) := by simp
  rw [hWitness.2 i, h₀.2 i, h₁.2 i, h', shift_affine_combination, shift_affine_combination, value_affine_combination, value_affine_combination]
  simp

private theorem continuousAt_scale {κ : ℂ × ℂ → ℂ} {v : ℂ × ℂ → MarkedPlanePresentation k d n} {x : ℂ × ℂ}
    (hκ : ContinuousAt κ x) (hWitness : ContinuousAt v x) : ContinuousAt (fun x => MarkedPlanePresentation.scale_transfer_props (κ x) (v x)) x :=
  (LaurentBasics.continuousAt_scaled_presentation hκ hWitness.fst).prodMk (continuousAt_pi.2 fun i =>
    ((hκ.pow k).mul (continuousAt_pi.1 hWitness.snd i).fst).prodMk ((hκ.pow (k + 1)).mul (continuousAt_pi.1 hWitness.snd i).snd))

private theorem presentation_of_basis_change (cl : LaurentBasics.StandardFiltrationSpan) (tr : ScalingCompatibility) (hk : 0 < k) (hg : 2 * g ≤ k)
    {M M' : PointedFiltration ℂ g n} (hM : M.IsStandard) (hM' : M'.IsStandard) {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (h : M.EquivariantBasisChanges M' μ Φ)
    {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u : MarkedPlanePresentation k d n}
    (hu : IsShiftPresentation M' (LaurentBasics.scaledNegCoeffs Φ μ k (shift M.toSaturatedFiltration k a))
      (LaurentBasics.scaledNegCoeffs Φ μ (k + 1) (shift M.toSaturatedFiltration (k + 1) a')) u) :
    IsShiftPresentation M a a' (u.scale_transfer_props ((μ : ℂ)⁻¹)) := by
  obtain ⟨φ, hφ, hPhiAux5⟩ := cl.exists_shift_weighted_dist_le hM.1 hg a
  obtain ⟨f, hf, hfm⟩ := cl.exists_shift_weighted_dist_le hM.1 (hg.trans k.le_succ) a'
  obtain ⟨φ', hφ', hMapEq35⟩ := LaurentBasics.exists_shift_of_basis_change cl hM'.1 h.1 hPhiAux5
  obtain ⟨f', hf', hEq6⟩ := LaurentBasics.exists_shift_of_basis_change cl hM'.1 h.1 hfm
  have key := ((tr k d n μ⁻¹ u hk).2.2 g M M' Φ a a' (LaurentBasics.scaledNegCoeffs Φ μ k (shift M.toSaturatedFiltration k a))
    (LaurentBasics.scaledNegCoeffs Φ μ (k + 1) (shift M.toSaturatedFiltration (k + 1) a')) hg hM hM' (by rwa [inv_inv])).2
  rw [Units.val_inv_eq_inv_val] at key
  refine key ?_ ?_ hu
  · rw [← hφ, ← hφ']
    have e := congrArg Subtype.val hMapEq35
    simp only [LaurentBasics.ringEquivOfBasisChange, AlgEquiv.trans_apply] at e
    convert e using 1
    · rfl
    · rw [Algebra.smul_def]
      simp only [SubalgebraClass.coe_algebraMap, Subalgebra.coe_mul]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]
  · rw [← hf, ← hf']
    have e := congrArg Subtype.val hEq6
    simp only [LaurentBasics.ringEquivOfBasisChange, AlgEquiv.trans_apply] at e
    convert e using 1
    · rfl
    · rw [Algebra.smul_def]
      simp only [SubalgebraClass.coe_algebraMap, Subalgebra.coe_mul]
      rw [LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul]

theorem rescaled_limit_step_holds : RescaledLimitStep := by
  intro E hUniform25 tr ce g n k d N e M M' a a' y hg hMulBound24 hd hM hb hMeromorphic hy
  obtain ⟨hN, r, hr, hdiff, hC', Φ, hΦ, hiso⟩ := hM
  have cl := E.coordinateData3
  have exists_gl_conj_of_reindex := E.coordinates3
  have nm := E.coordinateRelations
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hO : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hEventuallyBall : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  have hMuEq4 : ∀ m : ℤ, ContinuousOn (fun s : ℂ => s ^ m) (ball 0 r \ {0}) := fun m =>
    continuousOn_id.zpow₀ m fun s hs => Or.inl hs.2
  have hI : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∃ μ : ℂˣ, (μ : ℂ) = s ^ e ∧ (M (s ^ N)).EquivariantBasisChanges (M' s) μ (Φ s) := fun s hs =>
    ⟨_, Units.val_zpow_eq_zpow_val _ e, hiso (Units.mk0 s hs.2) (mem_ball_zero_iff.1 hs.1)⟩
  have hDisjoint17 : ∀ s ∈ ball (0 : ℂ) r \ {0}, (M' s).IsAdmissible4 := fun s hs => by
    obtain ⟨μ, -, h⟩ := hI s hs
    have hy5 := hy (s ^ N)
    refine ((tr k d n μ⁻¹ (y (s ^ N)) hk).2.2 g _ _ (Φ s) a a' a a' hg' hy5.1 (hC' s hs.1).2
      (by rwa [inv_inv])).1.1 ⟨(LaurentBasics.IsShiftedPlanePresentation.matched_iff_integrally_closed cl exists_gl_conj_of_reindex nm hy5.1.1 hk hg' hy5.2.1.1).1 hy5.2.2.1.1.1,
        fun i j hij => hy5.2.2.2 ?_⟩
    show ((y (s ^ N)).2 i).2 = ((y (s ^ N)).2 j).2
    rw [hy5.2.1.2 i, hy5.2.1.2 j, hij]
  let z : Fin n → ℂ → ℂ := fun i s => (s ^ e) ^ k * ((y (s ^ N)).2 i).1
  let w : Fin n → ℂ → ℂ := fun i s => (s ^ e) ^ (k + 1) * ((y (s ^ N)).2 i).2
  have hZBound : ∀ i, MeromorphicAt (z i) 0 ∧ MeromorphicAt (w i) 0 := fun i => by
    have hp : AnalyticAt ℂ (fun s : ℂ => s ^ N) 0 := analyticAt_id.pow N
    have h0 : (fun s : ℂ => s ^ N) 0 = 0 := zero_pow hN.ne'
    have hs : MeromorphicAt (fun s : ℂ => s ^ e) 0 := analyticAt_id.meromorphicAt.zpow e
    have h₁ : MeromorphicAt (fun s => ((y s).2 i).1) ((fun s : ℂ => s ^ N) 0) := by rw [h0]; exact (hMeromorphic i).1
    have h₂ : MeromorphicAt (fun s => ((y s).2 i).2) ((fun s : ℂ => s ^ N) 0) := by rw [h0]; exact (hMeromorphic i).2
    exact ⟨(hs.pow k).mul (h₁.comp_analyticAt (g := fun s : ℂ => s ^ N) (x := 0) hp),
      (hs.pow (k + 1)).mul (h₂.comp_analyticAt (g := fun s : ℂ => s ^ N) (x := 0) hp)⟩
  have hCompare : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (M' s).IsAdmissible4 ∧ Function.Injective fun i => w i s := by
    filter_upwards [hEventuallyBall] with s hs
    exact ⟨hDisjoint17 s hs, fun i j hij => (hy (s ^ N)).2.2.2
      (mul_left_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ hs.2)) hij)⟩
  obtain ⟨a₁, u, hu, hgen, hcusp, hnorm, hInvariant3⟩ := ce g n k d M' r z w hg hr hMulBound24 hd hdiff hC' hb hZBound hCompare
  obtain ⟨v, hWitness⟩ := exists_continuous_interpolated_presentation hUniform25 hk hg' hd hO hEventuallyBall.exists (M := M') (G := (M' 0).order_nonpos_and_gap_encard_eq)
    (fun s hs => ⟨(hC' s hs.1).2, (hC' s hs.1).1⟩) (fun q => (hdiff q).continuousOn.mono sdiff_subset)
    (LaurentBasics.continuousOn_scaled_shift_coeff (C := fun s => (M (s ^ N)).toSaturatedFiltration) hΦ (hMuEq4 e) a)
    (LaurentBasics.continuousOn_scaled_shift_coeff (C := fun s => (M (s ^ N)).toSaturatedFiltration) hΦ (hMuEq4 e) a') a₁
  refine ⟨u, ⟨hN, hu, hgen, hcusp, fun p => (v p).scale_transfer_props (p.1 ^ (-e)), ?_⟩, hnorm⟩
  filter_upwards [hEventuallyBall, hInvariant3] with s hs hcs
  obtain ⟨hDot, hGood, hDetAux4⟩ := hcs
  obtain ⟨μ, hμ, hIs⟩ := hI s hs
  have hy5 := hy (s ^ N)
  have hCs2 := (hC' s hs.1).2
  have hκ : (s ^ (-e) : ℂ) = (μ : ℂ)⁻¹ := by rw [zpow_neg, hμ]
  have hκ' : (s ^ (-e) : ℂ) = ((μ⁻¹ : ℂˣ) : ℂ) := by rw [Units.val_inv_eq_inv_val, hκ]
  have hEvalEq := fun l => (hWitness s hs l).2
  have h₀ := hEvalEq 0
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h₀
  have h₁ := hEvalEq 1
  simp only [sub_self, zero_smul, one_smul, zero_add] at h₁
  have hv1 : v (s, 1) = u s := presentation_unique hUniform25 hCs2 hk hg' hd h₁ hDot
  have hHNonneg : (v (s, 0)).scale_transfer_props (s ^ (-e)) = y (s ^ N) := by
    rw [hκ]
    refine presentation_unique hUniform25 hy5.1 hk hg' hd (presentation_of_basis_change cl tr hk hg' hy5.1 hCs2 hIs ?_) hy5.2.1
    rw [hμ]
    exact h₀
  have hFourK : ∀ l, (((v (s, l)).scale_transfer_props (s ^ (-e))).MatchedGenerated ↔ (v (s, l)).MatchedGenerated) ∧
      (((v (s, l)).scale_transfer_props (s ^ (-e))).Good ↔ (v (s, l)).Good) := fun l => by
    rw [hκ']
    exact ⟨(tr k d n μ⁻¹ (v (s, l)) hk).1, (tr k d n μ⁻¹ (v (s, l)) hk).2.1⟩
  have hp0 : ∀ i, (v (s, 0)).2 i = (z i s, w i s) := fun i => by
    have h := congrArg (fun x : MarkedPlanePresentation k d n => x.2 i) hHNonneg
    simp only [MarkedPlanePresentation.scale_transfer_props] at h
    have hs' : (s ^ e) * s ^ (-e) = 1 := by rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero _ hs.2)]
    simp only [z, w, ← h, ← mul_assoc, ← mul_pow, hs', one_pow, one_mul]
  have hLabelBound : ∀ l i, (v (s, l)).2 i = (1 - l) • (z i s, w i s) + l • (u s).2 i := fun l i => by
    rw [← hp0, ← hv1]
    exact points_affine_combination l (hEvalEq l) h₀ h₁ i
  have hinj : ∀ l, Function.Injective (v (s, l)).2 := fun l i j hij => by
    by_contra hNonzero
    apply hDetAux4 i j hNonzero
    rw [hLabelBound l i, hLabelBound l j] at hij
    have e₁ := congrArg Prod.fst hij
    have e₂ := congrArg Prod.snd hij
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂
    linear_combination (((u s).2 i).2 - ((u s).2 j).2 - (w i s - w j s)) * e₁ +
      (z i s - z j s - (((u s).2 i).1 - ((u s).2 j).1)) * e₂
  have hGrowth20 : (v (s, 0)).Good := (hFourK 0).2.1 (hHNonneg ▸ hy5.2.2.1)
  refine ⟨fun l => ⟨continuousAt_scale (κ := fun p => p.1 ^ (-e))
      (((hMuEq4 (-e)).continuousAt (hO.mem_nhds hs)).comp_of_eq continuousAt_fst rfl) (hWitness s hs l).1,
    (hFourK l).1.2 ⟨(LaurentBasics.IsShiftedPlanePresentation.matched_iff_integrally_closed cl exists_gl_conj_of_reindex nm hCs2.1 hk hg' (hEvalEq l).1).2 (hDisjoint17 s hs).1, hinj l⟩⟩,
    ?_, hHNonneg, by rw [← hv1], hGood⟩
  exact (finite_bad_parameters hUniform25 hCs2 hk hg' hd (v := fun l => v (s, l)) hEvalEq hGrowth20).subset fun l hl h =>
    hl ((hFourK l).2.2 h)

end ArithmeticCore.MilnorWood2.StepBounds.AuxiliaryEstimates6
