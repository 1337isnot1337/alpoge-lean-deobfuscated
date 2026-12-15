/- Reading edition
Combines the determinant asymptotics at cusps and infinity with a divisor count for a
meromorphic determinant to show twice the total basis weight equals Σ(2νᵢ + eᵢ − 1).
-/

import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

namespace ArithmeticCore.MilnorWood2.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

namespace weight_sum_formula_holds

theorem differentiableAt_det {κ : Type} [Fintype κ] [DecidableEq κ] {M : ℂ → Matrix κ κ ℂ} {t : ℂ}
    (h : ∀ a b, DifferentiableAt ℂ (fun u => M u a b) t) :
    DifferentiableAt ℂ (fun u => (M u).det) t := by
  simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.fun_finsetProd fun i _ => h _ _

theorem tendsto_zpow_punctured_zero {n : ℤ} (hn : 0 < n) :
    Tendsto (fun u : ℂ => u ^ n) (𝓝[≠] 0) (𝓝 0) := by
  lift n to ℕ using hn.le
  have hn' : n ≠ 0 := by exact_mod_cast hn.ne'
  simp only [zpow_natCast]
  have h := (continuous_pow n : Continuous fun u : ℂ => u ^ n).tendsto 0
  rw [zero_pow hn'] at h
  exact h.mono_left nhdsWithin_le_nhds

theorem tendsto_translate_div_zpow {f : ℂ → ℂ} {z c : ℂ} {N : ℤ}
    (h : Tendsto (fun u => f (z + u) / u ^ N) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun t => f t / (t - z) ^ N) (𝓝[≠] z) (𝓝 c) := by
  have h1 : Tendsto (fun t : ℂ => t - z) (𝓝[≠] z) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    ·       exact ((continuous_sub_right z).tendsto' z 0 (sub_self z)).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun t ht => sub_ne_zero.2 ht
  refine (h.comp h1).congr fun t => ?_
  simp only [Function.comp_apply, add_sub_cancel]

theorem prod_zpow_eq_zpow_sum3 {ι : Type} {Z : Finset ι} (N : ι → ℤ) {u : ℂ} (hu : u ≠ 0) :
    ∏ z ∈ Z, u ^ N z = u ^ ∑ z ∈ Z, N z := by
  classical
  induction Z using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hu]

theorem degree_eq_sum_local_orders (D : ℂ → ℂ) (Z : Finset ℂ) (N : ℂ → ℤ) (W M : ℤ)
    (hD : ∀ t ∉ Z, DifferentiableAt ℂ D t ∧ D t ≠ 0)
    (hz : ∀ z ∈ Z, ∃ c ≠ 0, Tendsto (fun u => D (z + u) / u ^ N z) (𝓝[≠] 0) (𝓝 c))
    (hinf : ∃ c ≠ 0, Tendsto (fun u : ℂ => u ^ W * D u⁻¹ / u ^ M) (𝓝[≠] 0) (𝓝 c)) :
    W = M + ∑ z ∈ Z, N z := by
  classical
  choose! c hc0 hct using hz
  obtain ⟨hInf, hInfAux, hInfLimit⟩ := hinf
  set P : ℂ → ℂ := fun t => ∏ z ∈ Z, (t - z) ^ N z with hPEq
  set Q : ℂ → ℂ → ℂ := fun z t => ∏ z' ∈ Z.erase z, (t - z') ^ N z' with hQDef
  set G : ℂ → ℂ := fun t => if t ∈ Z then c t / Q t t else D t / P t with hGDef8
  have hPQ : ∀ z ∈ Z, ∀ t, P t = (t - z) ^ N z * Q z t := fun z hz t =>
    (Finset.mul_prod_erase Z (fun z' => (t - z') ^ N z') hz).symm
  have hP0 : ∀ t ∉ Z, P t ≠ 0 := fun t ht =>
    Finset.prod_ne_zero_iff.2 fun z hz => zpow_ne_zero _ (sub_ne_zero.2 fun h => ht (h ▸ hz))
  have hQNeZero : ∀ z, Q z z ≠ 0 := fun z =>
    Finset.prod_ne_zero_iff.2 fun z' hz' =>
      zpow_ne_zero _ (sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hz' h.symm)
  have hPDiff : ∀ t ∉ Z, DifferentiableAt ℂ P t := fun t ht =>
    DifferentiableAt.fun_finsetProd fun z hz =>
      (differentiableAt_id.sub_const z).zpow
        (Or.inl (by simp only [id, sub_ne_zero]; rintro rfl; exact ht hz))
  have hQCont : ∀ z, ContinuousAt (Q z) z := fun z =>
    (DifferentiableAt.fun_finsetProd fun z' hz' => (differentiableAt_id.sub_const z').zpow
      (Or.inl (by
        simp only [id, sub_ne_zero]; rintro rfl
        exact Finset.ne_of_mem_erase hz' rfl))).continuousAt
  have hEventuallyQuotient : ∀ t ∉ Z, G =ᶠ[𝓝 t] fun t => D t / P t := fun t ht => by
    filter_upwards [Z.finite_toSet.isClosed.isOpen_compl.mem_nhds ht] with t' ht'
    have ht'' : t' ∉ Z := ht'
    simp only [hGDef8, ht'', ↓reduceIte]
  have hGDiff3 : ∀ t ∉ Z, DifferentiableAt ℂ G t := fun t ht =>
    ((hD t ht).1.div (hPDiff t ht) (hP0 t ht)).congr_of_eventuallyEq (hEventuallyQuotient t ht)
  have hGDiff : Differentiable ℂ G := by
    intro z
    by_cases hz : z ∈ Z
    swap
    · exact hGDiff3 z hz
    set s : Set ℂ := (↑(Z.erase z) : Set ℂ)ᶜ
    have hs : s ∈ 𝓝 z :=
      (Z.erase z).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    have hNotMemZ : ∀ t ∈ s, t ≠ z → t ∉ Z := fun t hTMem hTNe htNotMem3 =>
      hTMem (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hTNe, htNotMem3⟩))
    have h1 : DifferentiableOn ℂ G (s \ {z}) := fun t ht =>
      (hGDiff3 t (hNotMemZ t ht.1 ht.2)).differentiableWithinAt
    have h2 : ContinuousAt G z := by
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have hGEq : G z = c z / Q z z := by simp only [hGDef8, hz, ↓reduceIte]
      rw [hGEq]
      have hlim := (tendsto_translate_div_zpow (hct z hz)).div
        ((hQCont z).tendsto.mono_left nhdsWithin_le_nhds) (hQNeZero z)
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hs] with t ht hTMem
      have htNotMem3 : t ∉ Z := hNotMemZ t hTMem ht
      simp only [Pi.div_apply, hGDef8, htNotMem3, ↓reduceIte, hPQ z hz t, div_div]
    exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).1
      ⟨h1, h2⟩).differentiableAt hs
  have hGNeZero : ∀ t, G t ≠ 0 := by
    intro t
    by_cases ht : t ∈ Z
    · simp only [hGDef8, ht, ↓reduceIte]; exact div_ne_zero (hc0 t ht) (hQNeZero t)
    · simp only [hGDef8, ht, ↓reduceIte]; exact div_ne_zero (hD t ht).2 (hP0 t ht)
  set S : ℤ := ∑ z ∈ Z, N z
  set K : ℤ := M + S - W
  set R : ℂ → ℂ := fun u => ∏ z ∈ Z, (1 - z * u) ^ N z with hRDef
  have hRTendsto : Tendsto R (𝓝[≠] 0) (𝓝 1) := by
    have : ContinuousAt R 0 := (DifferentiableAt.fun_finsetProd fun z _ =>
      ((differentiableAt_const _).sub (differentiableAt_id.const_mul z)).zpow
        (Or.inl (by simp))).continuousAt
    have h := this.tendsto
    simp only [hRDef, mul_zero, sub_zero, one_zpow, Finset.prod_const_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hComplCobdd : (↑Z : Set ℂ)ᶜ ∈ Bornology.cobounded ℂ :=
    Bornology.isBounded_def.1 (Set.Finite.isBounded Z.finite_toSet)
  have hEventually68 : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ ({0}ᶜ : Set ℂ) ∧ u⁻¹ ∈ (↑Z : Set ℂ)ᶜ :=
    eventually_mem_nhdsWithin.and (Filter.tendsto_inv₀_nhdsNE_zero.eventually hComplCobdd)
  have hTendsto : Tendsto (fun u => G u⁻¹ / u ^ K) (𝓝[≠] 0) (𝓝 hInf) := by
    have h := hInfLimit.div hRTendsto one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [hEventually68] with u hu
    have hu0 : u ≠ 0 := hu.1
    have hInvNotMem : u⁻¹ ∉ Z := hu.2
    simp only [Pi.div_apply]
    have hPInv : P u⁻¹ = (u ^ S)⁻¹ * R u := by
      simp only [hPEq, hRDef, S]
      rw [← prod_zpow_eq_zpow_sum3 N hu0, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun z _ => ?_
      rw [← inv_zpow, ← mul_zpow]
      congr 1
      field_simp
    simp only [hGDef8, hInvNotMem, ↓reduceIte, hPInv, K]
    rw [zpow_sub₀ hu0, zpow_add₀ hu0]
    rcases eq_or_ne (R u) 0 with hR | hR
    · simp [hR]
    · have h1 := zpow_ne_zero W hu0
      have h2 := zpow_ne_zero M hu0
      have h3 := zpow_ne_zero S hu0
      field_simp
  have hInvTendsto : Tendsto (fun t : ℂ => t⁻¹) (Filter.cocompact ℂ) (𝓝[≠] 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact Filter.tendsto_inv₀_cobounded'
  have hK : K = 0 := by
    rcases lt_trichotomy K 0 with hK | hK | hK
    · exfalso
      have h1 : Tendsto (fun u => (G u⁻¹)⁻¹) (𝓝[≠] 0) (𝓝 0) := by
        have h := (hTendsto.inv₀ hInfAux).mul (tendsto_zpow_punctured_zero (neg_pos.2 hK))
        rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : u ≠ 0 := hu
        rw [inv_div, zpow_neg]
        have := zpow_ne_zero K hu0
        field_simp
      have h2 : Tendsto (fun t => (G t)⁻¹) (Filter.cocompact ℂ) (𝓝 0) := by
        refine (h1.comp hInvTendsto).congr fun t => ?_
        simp only [Function.comp_apply, inv_inv]
      exact inv_ne_zero (hGNeZero 0) ((hGDiff.inv hGNeZero).apply_eq_of_tendsto_cocompact 0 h2)
    · exact hK
    · exfalso
      have h1 : Tendsto (fun u => G u⁻¹) (𝓝[≠] 0) (𝓝 0) := by
        have h := hTendsto.mul (tendsto_zpow_punctured_zero hK)
        rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        have hu0 : u ≠ 0 := hu
        have := zpow_ne_zero K hu0
        field_simp
      have h2 : Tendsto G (Filter.cocompact ℂ) (𝓝 0) := by
        refine (h1.comp hInvTendsto).congr fun t => ?_
        simp only [Function.comp_apply, inv_inv]
      exact hGNeZero 0 (hGDiff.apply_eq_of_tendsto_cocompact 0 h2)
  simp only [K] at hK
  omega

end weight_sum_formula_holds

namespace weight_sum_formula_holds

theorem mem_fiber_iff2 {X : Type} {C : BranchedDomain X 1} {t : ℂ} {x : X} :
    x ∈ C.stableLead (fun _ => t) ↔ x ∈ C.Ω ∧ C.p x 0 = t := by
  simp only [BranchedDomain.stableLead, mem_inter_iff, mem_preimage, mem_singleton_iff]
  refine and_congr_right fun _ => ⟨fun h => by rw [h], fun h => funext fun i => ?_⟩
  rw [Subsingleton.elim i 0, h]

theorem mem_puncturedRootDisc_of_pow_eq {e : ℕ} {r : ℝ} {s u : ℂ} (he : 0 < e) (hu : u ≠ 0) (hNormLt13 : ‖u‖ < r)
    (hs : s ^ e = u) : s ∈ puncturedRootDisc e r := by
  refine ⟨fun h => hu (by rw [← hs, h, zero_pow he.ne']), ?_⟩
  rw [← norm_pow, hs]
  exact hNormLt13

theorem finsum_fiber_eq_sum_roots {X : Type} {C : BranchedDomain X 1} {k : ℕ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X}
    (Selected : Fin k → Prop) [DecidablePred Selected] (t u : ℂ) (hfin : (C.stableLead (fun _ => t)).Finite)
    (hA : ∀ i, Selected i → ∀ s, s ^ e i = u → σ i s ∈ C.stableLead (fun _ => t))
    (hB : ∀ x ∈ C.stableLead (fun _ => t), ∃ i s, Selected i ∧ s ^ e i = u ∧ σ i s = x)
    (hC : ∀ i j s s', Selected i → Selected j → s ^ e i = u → s' ^ e j = u → σ i s = σ j s' →
      i = j ∧ s = s')
    (g : X → ℂ) :
    ∑ᶠ x ∈ C.stableLead (fun _ => t), g x =
      ∑ i : {i // Selected i}, ∑ᶠ s ∈ {s : ℂ | s ^ e i.1 = u}, g (σ i.1 s) := by
  have hT : C.stableLead (fun _ => t) = ⋃ i : {i // Selected i}, σ i.1 '' {s | s ^ e i.1 = u} := by
    ext x
    simp only [mem_iUnion, mem_image]
    constructor
    · intro hx
      obtain ⟨i, s, hi, hs, rfl⟩ := hB x hx
      exact ⟨⟨i, hi⟩, s, hs, rfl⟩
    · rintro ⟨i, s, hs, rfl⟩
      exact hA _ i.2 _ hs
  rw [hT, finsum_mem_iUnion, finsum_eq_sum_of_fintype]
  · refine Finset.sum_congr rfl fun i _ => finsum_mem_image fun s hs s' hs' h => ?_
    exact (hC _ _ _ _ i.2 i.2 hs hs' h).2
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    rintro x ⟨s, hs, rfl⟩ ⟨s', hs', h⟩
    exact hij (Subtype.ext (hC _ _ _ _ i.2 j.2 hs hs' h.symm).1)
  · intro i
    refine hfin.subset ?_
    rintro x ⟨s, hs, rfl⟩
    exact hA _ i.2 _ hs

theorem finite_cusp_fiber_param {X : Type} [TopologicalSpace X] {C : BranchedDomain X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ}
    {σ : Fin k → ℂ → X} {r : ℝ} (hE : C.HasCuspCharts β e σ r) {z u : ℂ}
    (hz : MvPolynomial.eval (fun _ => z) C.Δ = 0) (hu : u ≠ 0) (hNormLt13 : ‖u‖ < r) :
    (∀ i, β i = some z → ∀ s, s ^ e i = u → σ i s ∈ C.stableLead (fun _ => z + u)) ∧
    (∀ x ∈ C.stableLead (fun _ => z + u), ∃ i s, β i = some z ∧ s ^ e i = u ∧ σ i s = x) ∧
    (∀ i j s s', β i = some z → β j = some z → s ^ e i = u → s' ^ e j = u → σ i s = σ j s' →
      i = j ∧ s = s') := by
  obtain ⟨hr, hroots, hLocalParam, huniq⟩ := hE
  have hA : ∀ i, β i = some z → ∀ s, s ^ e i = u → σ i s ∈ C.stableLead (fun _ => z + u) := by
    intro i hi s hs
    have hsMem25 := mem_puncturedRootDisc_of_pow_eq (hLocalParam i).1 hu hNormLt13 hs
    refine mem_fiber_iff2.2 ⟨((hLocalParam i).2.2.2 s hsMem25).1, ?_⟩
    rw [((hLocalParam i).2.2.2 s hsMem25).2, hi]
    simp only [puiseuxCoord, Option.elim, hs]
  have hNearRoot : ∀ x, C.p x 0 = z + u →
      ∃ b, MvPolynomial.eval (fun _ => b) C.Δ = 0 ∧ ‖C.p x 0 - b‖ < r :=
    fun x hxp => ⟨z, hz, by rw [hxp, add_sub_cancel_left]; exact hNormLt13⟩
  refine ⟨hA, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxMem30, hxp⟩ := mem_fiber_iff2.1 hx
    obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := huniq x hxMem30 (Or.inr (hNearRoot x hxp))
    have hp := ((hLocalParam i).2.2.2 s hs).2
    rw [hσ, hxp] at hp
    have hPowNormLt : ‖s ^ e i‖ < r := by rw [norm_pow]; exact hs.2
    have hs0 : s ^ e i ≠ 0 := pow_ne_zero _ hs.1
    rcases hb : β i with _ | b
    · exfalso
      simp only [hb, puiseuxCoord, Option.elim] at hp
      have h1 : r⁻¹ < ‖z + u‖ := by
        rw [hp, norm_inv]
        exact (inv_lt_inv₀ hr (norm_pos_iff.2 hs0)).2 hPowNormLt
      have h2 : ‖z + u‖ < r⁻¹ :=
        lt_of_le_of_lt (norm_add_le _ _) (by linarith [(hroots z hz).1])
      linarith
    · simp only [hb, puiseuxCoord, Option.elim] at hp
      have hPoleData2 := (hLocalParam i).2.1 b hb
      by_cases hbz : b = z
      · subst hbz
        exact ⟨i, s, hb, add_left_cancel hp.symm, hσ⟩
      · exfalso
        have h1 := (hroots z hz).2 b hPoleData2 hbz
        have h2 : ‖b - z‖ < 2 * r := by
          have : b - z = u - s ^ e i := by linear_combination -hp
          rw [this]
          linarith [norm_sub_le u (s ^ e i)]
        linarith
  · intro i j s s' hi hj hs hs' h
    obtain ⟨hxMem30, hxp⟩ := mem_fiber_iff2.1 (hA i hi s hs)
    obtain ⟨p, -, hUnique13⟩ := huniq _ hxMem30 (Or.inr (hNearRoot _ hxp))
    have h1 := hUnique13 (i, s) ⟨mem_puncturedRootDisc_of_pow_eq (hLocalParam i).1 hu hNormLt13 hs, rfl⟩
    have h2 := hUnique13 (j, s') ⟨mem_puncturedRootDisc_of_pow_eq (hLocalParam j).1 hu hNormLt13 hs', h.symm⟩
    have := h1.trans h2.symm
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem infinite_cusp_fiber_param {X : Type} [TopologicalSpace X] {C : BranchedDomain X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ}
    {σ : Fin k → ℂ → X} {r : ℝ} (hE : C.HasCuspCharts β e σ r) {u : ℂ} (hu : u ≠ 0) (hNormLt13 : ‖u‖ < r) :
    (∀ i, β i = none → ∀ s, s ^ e i = u → σ i s ∈ C.stableLead (fun _ => u⁻¹)) ∧
    (∀ x ∈ C.stableLead (fun _ => u⁻¹), ∃ i s, β i = none ∧ s ^ e i = u ∧ σ i s = x) ∧
    (∀ i j s s', β i = none → β j = none → s ^ e i = u → s' ^ e j = u → σ i s = σ j s' →
      i = j ∧ s = s') := by
  obtain ⟨hr, hroots, hLocalParam, huniq⟩ := hE
  have hA : ∀ i, β i = none → ∀ s, s ^ e i = u → σ i s ∈ C.stableLead (fun _ => u⁻¹) := by
    intro i hi s hs
    have hsMem25 := mem_puncturedRootDisc_of_pow_eq (hLocalParam i).1 hu hNormLt13 hs
    refine mem_fiber_iff2.2 ⟨((hLocalParam i).2.2.2 s hsMem25).1, ?_⟩
    rw [((hLocalParam i).2.2.2 s hsMem25).2, hi]
    simp only [puiseuxCoord, Option.elim, hs]
  have hInvGt : r⁻¹ < ‖u⁻¹‖ := by
    rw [norm_inv]
    exact (inv_lt_inv₀ hr (norm_pos_iff.2 hu)).2 hNormLt13
  refine ⟨hA, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxMem30, hxp⟩ := mem_fiber_iff2.1 hx
    obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := huniq x hxMem30 (Or.inl (by rw [hxp]; exact hInvGt))
    have hp := ((hLocalParam i).2.2.2 s hs).2
    rw [hσ, hxp] at hp
    have hPowNormLt : ‖s ^ e i‖ < r := by rw [norm_pow]; exact hs.2
    rcases hb : β i with _ | b
    · simp only [hb, puiseuxCoord, Option.elim] at hp
      exact ⟨i, s, hb, (inv_inj.1 hp).symm, hσ⟩
    · exfalso
      simp only [hb, puiseuxCoord, Option.elim] at hp
      have hPoleData2 := (hLocalParam i).2.1 b hb
      have h2 : ‖u⁻¹‖ < r⁻¹ := by
        rw [hp]
        exact lt_of_le_of_lt (norm_add_le _ _) (by linarith [(hroots b hPoleData2).1])
      linarith
  · intro i j s s' hi hj hs hs' h
    obtain ⟨hxMem30, hxp⟩ := mem_fiber_iff2.1 (hA i hi s hs)
    obtain ⟨p, -, hUnique13⟩ := huniq _ hxMem30 (Or.inl (by rw [hxp]; exact hInvGt))
    have h1 := hUnique13 (i, s) ⟨mem_puncturedRootDisc_of_pow_eq (hLocalParam i).1 hu hNormLt13 hs, rfl⟩
    have h2 := hUnique13 (j, s') ⟨mem_puncturedRootDisc_of_pow_eq (hLocalParam j).1 hu hNormLt13 hs', h.symm⟩
    have := h1.trans h2.symm
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem gram_det_differentiable_ne_zero {X : Type} [TopologicalSpace X] {C : BranchedDomain X 1} (hs : C.IsFiniteCover)
    (hL : BranchedDomainBasicProperties) (b : Fin C.indexWeight → X → ℂ)
    (hb : ∀ a, C.IsRegularAlong (b a))
    (hind : ∀ c : Fin C.indexWeight → ℂ, ∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 →
      (∀ x ∈ C.stableLead ξ, ∑ a, c a * b a x = 0) → c = 0)
    {t : ℂ} (ht : MvPolynomial.eval (fun _ => t) C.Δ ≠ 0) :
    DifferentiableAt ℂ
      (fun t => (Matrix.of fun a a' => ∑ᶠ x ∈ C.stableLead (fun _ => t), b a x * b a' x).det) t ∧
    (Matrix.of fun a a' => ∑ᶠ x ∈ C.stableLead (fun _ => t), b a x * b a' x).det ≠ 0 := by
  obtain ⟨-, -, hLocalSections2, -, -, -, -, -⟩ := hL 1 X C hs
  have hopen : IsOpen {ξ : ComplexVec 1 | MvPolynomial.eval ξ C.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval C.Δ) continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (fun _ => t) ht
  obtain ⟨σ, hσ, hbij⟩ := hLocalSections2 (ball (fun _ => t) ε) isOpen_ball (convex_ball _ _) hball
  have hsum : ∀ ξ ∈ ball (fun _ : Fin 1 => t) ε, ∀ g : X → ℂ,
      ∑ᶠ x ∈ C.stableLead ξ, g x = ∑ j, g (σ j ξ) := by
    intro ξ hξ g
    rw [← finsum_mem_eq_of_bijOn (fun j => σ j ξ) (hbij ξ hξ) (fun j _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have hBallMem : ∀ u : ℂ, u ∈ ball t ε → (fun _ : Fin 1 => u) ∈ ball (fun _ : Fin 1 => t) ε := by
    intro u hu
    rw [mem_ball, dist_pi_const]
    exact hu
  have hEventually68 : ∀ᶠ u in 𝓝 t,
      (Matrix.of fun a a' => ∑ᶠ x ∈ C.stableLead (fun _ => u), b a x * b a' x).det =
      (Matrix.of fun a a' => ∑ j, b a (σ j (fun _ => u)) * b a' (σ j (fun _ => u))).det := by
    filter_upwards [Metric.ball_mem_nhds t hε] with u hu
    congr 1
    ext a a'
    simp only [Matrix.of_apply]
    exact hsum _ (hBallMem u hu) _
  have hConstDiff : DifferentiableAt ℂ (fun u : ℂ => (fun _ : Fin 1 => u)) t :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have hcomp : ∀ a j, DifferentiableAt ℂ (fun u : ℂ => b a (σ j (fun _ => u))) t := by
    intro a j
    have h1 : DifferentiableAt ℂ (b a ∘ σ j) (fun _ => t) :=
      ((hb a) _ _ (hσ j)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hε))
    exact h1.comp (f := fun u : ℂ => (fun _ : Fin 1 => u)) t hConstDiff
  refine ⟨?_, ?_⟩
  · refine DifferentiableAt.congr_of_eventuallyEq ?_ hEventually68
    refine differentiableAt_det fun a a' => ?_
    simp only [Matrix.of_apply]
    exact DifferentiableAt.fun_sum fun j _ => (hcomp a j).fun_mul (hcomp a' j)
  · rw [hEventually68.self_of_nhds]
    set B : Matrix (Fin C.indexWeight) (Fin C.indexWeight) ℂ := Matrix.of fun a j => b a (σ j (fun _ => t))
    have hM : (Matrix.of fun a a' => ∑ j, b a (σ j (fun _ => t)) * b a' (σ j (fun _ => t))) =
        B * B.transpose := by
      ext a a'
      simp [B, Matrix.mul_apply]
    rw [hM, Matrix.det_mul, Matrix.det_transpose]
    refine mul_self_ne_zero.2 fun hB => ?_
    obtain ⟨v, hVNeZero, hVecMul⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hB
    refine hVNeZero (hind v _ ht fun x hx => ?_)
    obtain ⟨j, -, rfl⟩ := (hbij _ (mem_ball_self hε)).surjOn hx
    have := congrFun hVecMul j
    simpa [Matrix.vecMul, dotProduct, B] using this

end weight_sum_formula_holds

namespace weight_sum_formula_holds

theorem isOpen_puncturedRootDisc (e : ℕ) (r : ℝ) : IsOpen (puncturedRootDisc e r) :=
  isOpen_ne.inter (isOpen_lt (continuous_norm.pow e) continuous_const)

theorem eventually_mem_puncturedRootDisc2 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ puncturedRootDisc e r := by
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r :=
    (continuous_norm.pow e).continuousAt.eventually_lt continuousAt_const
      (by simp [zero_pow he.ne', hr])
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with s hs hs'
  exact ⟨hs, hs'⟩

theorem orderBound_zpow_mul {f : ℂ → ℂ} {n ν : ℤ} (h : orderBoundAtZero f (ν - n)) :
    orderBoundAtZero (fun s => s ^ n * f s) ν := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin] with s hs hs0
  have hNormNeZero : ‖s‖ ≠ 0 := norm_ne_zero_iff.2 hs0
  have hpos : 0 < ‖s‖ ^ n := zpow_pos (norm_pos_iff.2 hs0) n
  rw [norm_mul, norm_zpow]
  calc ‖s‖ ^ n * ‖f s‖ ≤ ‖s‖ ^ n * (c * ‖s‖ ^ (ν - n)) := mul_le_mul_of_nonneg_left hs hpos.le
    _ = c * ‖s‖ ^ ν := by
      rw [zpow_sub₀ hNormNeZero]
      field_simp

theorem finsum_const_mul {α : Type} {s : Set α} (hs : s.Finite) (c : ℂ) (f : α → ℂ) :
    ∑ᶠ x ∈ s, c * f x = c * ∑ᶠ x ∈ s, f x := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs, finsum_mem_eq_finite_toFinset_sum _ hs,
    Finset.mul_sum]

theorem sum_split_by_branch {k : ℕ} (β : Fin k → Option ℂ) (f : Fin k → ℤ) :
    ∑ i, f i = ∑ i : {i // β i = none}, f i.1 +
      ∑ z ∈ Finset.univ.biUnion (fun i => (β i).toFinset), ∑ i : {i // β i = some z}, f i.1 := by
  have h1 : ∑ i : {i // β i = none}, f i.1 = ∑ i, if β i = none then f i else 0 :=
    (Finset.sum_subtype (Finset.univ.filter fun i => β i = none) (by simp) f).symm.trans
      (Finset.sum_filter _ _)
  have h2 : ∀ z, ∑ i : {i // β i = some z}, f i.1 = ∑ i, if β i = some z then f i else 0 :=
    fun z => (Finset.sum_subtype (Finset.univ.filter fun i => β i = some z) (by simp) f).symm.trans
      (Finset.sum_filter _ _)
  rw [h1, Finset.sum_congr rfl (fun z _ => h2 z), Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hb : β i with _ | z0
  · simp
  · have : z0 ∈ Finset.univ.biUnion (fun i => (β i).toFinset) :=
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp [hb]⟩
    simp [this]

theorem two_mul_sum_weights_eq {X : Type} [TopologicalSpace X] {C : BranchedDomain X 1} {k : ℕ} {β : Fin k → Option ℂ}
    {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ} {ν : Fin k → ℤ} (hL : BoxEstimates)
    (hExistsScalar : RootSumDeterminantAsymptotic) (hs : C.IsFiniteCover) (hE : C.HasCuspCharts β e σ r)
    (b : Fin C.indexWeight → X → ℂ) (w : Fin C.indexWeight → ℤ)
    (hImageMem20 : ∀ a, b a ∈ cuspOrderSections C β e σ ν (w a))
    (hind : ∀ c : Fin C.indexWeight → ℂ,
      (∀ ξ, MvPolynomial.eval ξ C.Δ ≠ 0 → (∀ x ∈ C.stableLead ξ, ∑ a, c a * b a x = 0) → c = 0) ∧
      (∀ z : ℂ, MvPolynomial.eval (fun _ => z) C.Δ = 0 →
        (∀ i, β i = some z → orderBoundAtZero (∑ a, c a • (b a ∘ σ i)) (ν i + e i)) → c = 0) ∧
      ((∀ i, β i = none → orderBoundAtZero (∑ a, c a • fun s => s ^ (w a * e i) * b a (σ i s))
        (ν i + e i)) → c = 0)) :
    2 * ∑ a, w a = ∑ i, (2 * ν i + e i - 1) := by
  classical
  have hESpec := hE
  obtain ⟨hr, hroots, hLocalParam, huniq⟩ := hESpec
  have hLocalSections2 := hL.hAddition3 1 X C hs
  have hRestriction11 := hL.restrictAux X C k β e σ r hs hE
  have hHolomorphic : ∀ a, C.IsRegularAlong (b a) := fun a => (hImageMem20 a).1
  have hRestrictionAux4 := hRestriction11.2.2.2.2.2.1
  rcases Nat.eq_zero_or_pos C.indexWeight with h0 | hpos
  · have hk : ∀ i : Fin k, False := by
      intro i
      have hm : 0 < min r 1 := lt_min hr one_pos
      set s : ℂ := ((min r 1 / 2 : ℝ) : ℂ) with hsDef
      have hsn : ‖s‖ = min r 1 / 2 := by
        rw [hsDef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have hsMem25 : s ∈ puncturedRootDisc (e i) r := by
        refine ⟨fun h => by rw [h, norm_zero] at hsn; linarith, ?_⟩
        have h1 : ‖s‖ ^ e i ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _)
          (by rw [hsn]; linarith [min_le_right r 1]) (hLocalParam i).1.ne'
        linarith [min_le_left r 1]
      have hx := (hLocalParam i).2.2.2 s hsMem25
      have hcard := hLocalSections2.2.1 _ (hs.2.1 _ hx.1)
      have hmem : σ i s ∈ C.stableLead (C.p (σ i s)) := ⟨hx.1, rfl⟩
      have := (Set.ncard_pos (hs.2.2.2 _)).2 ⟨_, hmem⟩
      omega
    have : IsEmpty (Fin k) := ⟨fun i => hk i⟩
    have : IsEmpty (Fin C.indexWeight) := by rw [h0]; infer_instance
    simp
  set Z : Finset ℂ := Finset.univ.biUnion (fun i => (β i).toFinset) with hZDef
  have hMemZ : ∀ z, z ∈ Z ↔ ∃ i, β i = some z := by simp [hZDef]
  have hRootsMem3 : ∀ t : ℂ, MvPolynomial.eval (fun _ => t) C.Δ = 0 → t ∈ Z := by
    intro t ht
    have h := hRestrictionAux4 (some t) (fun c hc => by cases hc; exact ht)
    obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne hpos.ne')
    exact (hMemZ t).2 ⟨i, (Finset.mem_filter.1 hi).2⟩
  set D : ℂ → ℂ := fun t =>
    (Matrix.of fun a a' => ∑ᶠ x ∈ C.stableLead (fun _ => t), b a x * b a' x).det with hDDef
  set N : ℂ → ℤ := fun z => ∑ i : {i // β i = some z}, (2 * ν i.1 + e i.1 - 1) with hNSpec
  set M : ℤ := ∑ i : {i // β i = none}, (2 * ν i.1 + e i.1 - 1) with hMDef
  have hD : ∀ t ∉ Z, DifferentiableAt ℂ D t ∧ D t ≠ 0 := fun t ht =>
    gram_det_differentiable_ne_zero hs hL.hAddition3 b hHolomorphic (fun c ξ => (hind c).1 ξ) (fun h => ht (hRootsMem3 t h))
  have hEventually : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∈ ({0}ᶜ : Set ℂ) ∧ u ∈ ball (0 : ℂ) r :=
    eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds (ball_mem_nhds 0 hr))
  have hz : ∀ z ∈ Z, ∃ c ≠ 0, Tendsto (fun u => D (z + u) / u ^ N z) (𝓝[≠] 0) (𝓝 c) := by
    intro z hZMem
    obtain ⟨i0, hBeta⟩ := (hMemZ z).1 hZMem
    have hEvalZero : MvPolynomial.eval (fun _ => z) C.Δ = 0 := (hLocalParam i0).2.1 z hBeta
    have hcard : Fintype.card (Fin C.indexWeight) = ∑ i : {i // β i = some z}, e i.1 := by
      rw [Fintype.card_fin, ← hRestrictionAux4 (some z) (fun c hc => by cases hc; exact hEvalZero)]
      exact Finset.sum_subtype _ (by simp) e
    have hF : ∀ (a : Fin C.indexWeight) (i : {i // β i = some z}), orderBoundAtZero (b a ∘ σ i.1) (ν i.1) ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (b a ∘ σ i.1) s := by
      intro a i
      refine ⟨?_, ?_⟩
      · have h := (hImageMem20 a).2.2 i.1
        simpa [i.2, Option.elim] using h
      · filter_upwards [eventually_mem_puncturedRootDisc2 (hLocalParam i.1).1 hr] with s hs'
        exact (hRestriction11.1 (b a) i.1 (hHolomorphic a)).differentiableAt ((isOpen_puncturedRootDisc _ _).mem_nhds hs')
    obtain ⟨c, hc0, hc⟩ := hExistsScalar {i // β i = some z} (Fin C.indexWeight) (fun i => e i.1) (fun i => ν i.1)
      (fun a i => b a ∘ σ i.1) (fun i => (hLocalParam i.1).1) hcard hF
      (fun c hc => (hind c).2.1 z hEvalZero fun i hi => hc ⟨i, hi⟩)
    refine ⟨c, hc0, hc.congr' ?_⟩
    filter_upwards [hEventually] with u hu
    have hu0 : u ≠ 0 := hu.1
    have hNormLt13 : ‖u‖ < r := by simpa using hu.2
    obtain ⟨hA, hB, hC⟩ := finite_cusp_fiber_param hE hEvalZero hu0 hNormLt13
    simp only [hDDef, hNSpec]
    congr 2
    ext a a'
    simp only [Matrix.of_apply]
    rw [finsum_fiber_eq_sum_roots (fun i => β i = some z) (z + u) u (hs.2.2.2 _) hA hB hC]
    rfl
  have hinf : ∃ c ≠ 0, Tendsto (fun u : ℂ => u ^ (2 * ∑ a, w a) * D u⁻¹ / u ^ M) (𝓝[≠] 0)
      (𝓝 c) := by
    have hcard : Fintype.card (Fin C.indexWeight) = ∑ i : {i // β i = none}, e i.1 := by
      rw [Fintype.card_fin, ← hRestrictionAux4 none (fun c hc => by cases hc)]
      exact Finset.sum_subtype _ (by simp) e
    have hF : ∀ (a : Fin C.indexWeight) (i : {i // β i = none}),
        orderBoundAtZero (fun s => s ^ (w a * e i.1) * b a (σ i.1 s)) (ν i.1) ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ),
          DifferentiableAt ℂ (fun s => s ^ (w a * e i.1) * b a (σ i.1 s)) s := by
      intro a i
      refine ⟨?_, ?_⟩
      · have h := (hImageMem20 a).2.2 i.1
        simp only [i.2, Option.elim] at h
        exact orderBound_zpow_mul (f := b a ∘ σ i.1) h
      · filter_upwards [eventually_mem_puncturedRootDisc2 (hLocalParam i.1).1 hr] with s hs'
        have h1 := (hRestriction11.1 (b a) i.1 (hHolomorphic a)).differentiableAt ((isOpen_puncturedRootDisc _ _).mem_nhds hs')
        exact (differentiableAt_id.zpow (Or.inl hs'.1)).fun_mul h1
    obtain ⟨c, hc0, hc⟩ := hExistsScalar {i // β i = none} (Fin C.indexWeight) (fun i => e i.1) (fun i => ν i.1)
      (fun a i s => s ^ (w a * e i.1) * b a (σ i.1 s)) (fun i => (hLocalParam i.1).1) hcard hF
      (fun c hc => (hind c).2.2 fun i hi => hc ⟨i, hi⟩)
    refine ⟨c, hc0, hc.congr' ?_⟩
    filter_upwards [hEventually] with u hu
    have hu0 : u ≠ 0 := hu.1
    have hNormLt13 : ‖u‖ < r := by simpa using hu.2
    obtain ⟨hA, hB, hC⟩ := infinite_cusp_fiber_param hE hu0 hNormLt13
    have hSumEq : ∀ a a', (∑ i : {i // β i = none}, ∑ᶠ s ∈ {s : ℂ | s ^ e i.1 = u},
        s ^ (w a * e i.1) * b a (σ i.1 s) * (s ^ (w a' * e i.1) * b a' (σ i.1 s))) =
        u ^ w a * (u ^ w a' * ∑ᶠ x ∈ C.stableLead (fun _ => u⁻¹), b a x * b a' x) := by
      intro a a'
      rw [← finsum_const_mul (hs.2.2.2 _), ← finsum_const_mul (hs.2.2.2 _),
        finsum_fiber_eq_sum_roots (fun i => β i = none) u⁻¹ u
        (hs.2.2.2 _) hA hB hC]
      refine Finset.sum_congr rfl fun i _ => finsum_mem_congr rfl fun s hs' => ?_
      have hs'' : s ^ e i.1 = u := hs'
      have hPowEq : ∀ n : ℤ, s ^ (n * (e i.1 : ℤ)) = u ^ n := fun n => by
        rw [mul_comm, zpow_mul, zpow_natCast, hs'']
      rw [hPowEq, hPowEq]
      ring
    have hMatEq : (Matrix.of fun a a' => ∑ i : {i // β i = none}, ∑ᶠ s ∈ {s : ℂ | s ^ e i.1 = u},
        s ^ (w a * e i.1) * b a (σ i.1 s) * (s ^ (w a' * e i.1) * b a' (σ i.1 s))) =
        Matrix.diagonal (fun a => u ^ w a) *
          (Matrix.of fun a a' => ∑ᶠ x ∈ C.stableLead (fun _ => u⁻¹), b a x * b a' x) *
          Matrix.diagonal (fun a => u ^ w a) := by
      ext a a'
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply, hSumEq]
      ring
    simp only [Set.mem_ofPred_eq] at hMatEq
    rw [hMatEq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, prod_zpow_eq_zpow_sum3 _ hu0, two_mul,
      zpow_add₀ hu0]
    simp only [hDDef]
    ring
  have hBound := degree_eq_sum_local_orders D Z N (2 * ∑ a, w a) M hD hz hinf
  rw [sum_split_by_branch β, hBound]

end weight_sum_formula_holds


theorem weight_sum_formula_holds : WeightSumImplication := by
  intro hL hExistsScalar hCB X _ C k β e σ r ν hs hE
  obtain ⟨b, w, hImageMem20, hdim, hind⟩ := hCB X C k β e σ r ν hs hE
  have key := weight_sum_formula_holds.two_mul_sum_weights_eq hL hExistsScalar hs hE b w hImageMem20 hind
  filter_upwards [hdim] with m hm
  rw [hm, ← key]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith

end ArithmeticCore.MilnorWood2.Count2
