/- Reading edition
Assigns prime sets and weights to finite or infinite rank-distance places, then combines
boundary-degree defect bounds with Busemann slope limits to show weighted slope sums are
bounded by degree defects.
-/

module
public import P.Auxiliary.S.SquarefreeSinglePrimeReduction
import P.Auxiliary.A.AdjustedDegreeDefectEstimates

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory
open MetricCone

theorem DegreeTheory.boxDegreeDefect_le_sub_local_sums {A : ArithmeticModel} (d : DegreeTheory A) {ι : Type} [Fintype ι] {s : ι → Finset Nat.Primes}
    (hs : Pairwise fun a a' => Disjoint (s a) (s a')) (n : ι → ∀ ℓ, A.X ℓ) (hn : ∀ a ℓ, (A.pl ℓ).volume3 (n a ℓ) = 0)
    {y z : A.M.F} {ρ : ℕ} (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : LocalModels.IsIntegerStep y ρ) (hz : LocalModels.IsIntegerStep z ρ) :
    d.boxDegreeDefect y z ≤ d.D y + d.D z - d.D (y ⊞₂ z) - ∑ a,
      (∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) + ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) -
        ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ)) := by
  classical
  have my := grid_bounded_one_iff_integer_step.2 hy
  have hZAux := grid_bounded_one_iff_integer_step.2 hz
  have exists_local_plane_with_different : ∀ a, ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b y (n a ℓ) +
      ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b z (n a ℓ) - ∑ ℓ ∈ s a, Real.log ℓ * (A.pl ℓ).b (y ⊞₂ z) (n a ℓ) ≤
      ∑ ℓ ∈ s a, Real.log ℓ * A.mapVector ℓ y z := fun a => by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    have hb := d.local_b_add_sub_defect_le one_pos compatibility_of_successive_data hFixedPair my hZAux ℓ (n a ℓ) (hn a ℓ)
    have hl : 0 ≤ Real.log (ℓ : ℕ) := Real.log_natCast_nonneg _
    nlinarith
  have hDisjoint7 : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint s := fun a _ a' _ h => hs h
  have tot := (d.summable_log_mul_map_vector one_pos compatibility_of_successive_data hFixedPair my hZAux).sum_le_tsum (Finset.univ.biUnion s) fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticModel.map_vector_nonneg ℓ y z)
  rw [Finset.sum_biUnion hDisjoint7] at tot
  have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => exists_local_plane_with_different a
  simp only [DegreeTheory.boxDegreeDefect]
  linarith

namespace EffectiveMixedShimuraModelForm

def Place2.primeDivisors : Place2 → ℕ → Finset Nat.Primes
  | .fin u, i => FinitePlace2.supportFunction (u i)
  | .inf _, _ => ∅
def Place2.finiteWeight : Place2 → ℝ
  | .fin _ => 1
  | .inf _ => 0

theorem Place2.IsCoprime2.disjoint_primeDivisors {R : GrowthScale} : ∀ {𝔭 𝔮 : Place2}, 𝔭.IsCoprime2 R 𝔮 →
    ∀ᶠ i in (R.U : Filter ℕ), Disjoint (𝔭.primeDivisors i) (𝔮.primeDivisors i)
  | .fin _, .fin _, hd => hd.mono fun i hi => by
      simp only [Place2.primeDivisors]
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      exact Finset.disjoint_left.1 (Nat.Coprime.disjoint_primeFactors hi) (FinitePlace2.mem_primeSupport_iff.1 h1)
        (FinitePlace2.mem_primeSupport_iff.1 h2)
  | .fin _, .inf _, _ => .of_forall fun _ => by simp [Place2.primeDivisors]
  | .inf _, _, _ => .of_forall fun _ => by simp [Place2.primeDivisors]

namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)

theorem exists_zero_volume_local_limit : ∀ {𝔭 : Place2}, 𝔭.withinBounds R → ∀ p : (S.stageFactor 𝔭).B, ∃ n : S.LocalSequence,
    (∀ i ℓ, (S.A.pl ℓ).volume3 (n i ℓ) = 0) ∧ ∀ (x : S.X) y, S.DegreeCompatible y x.1 → Tendsto (fun i =>
      (∑ ℓ ∈ 𝔭.primeDivisors i, Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (𝔭.finiteWeight * (𝔭.depth R * (S.stageFactor 𝔭).busemannSlope x p)))
  | .fin u, h, p => by
    obtain ⟨n, hn, rfl⟩ := (S.finite_stage_factor_spec h).surj p
    refine ⟨n, hn.1, fun x y hy => ?_⟩
    simpa [Place2.finiteWeight, Place2.primeDivisors] using S.tendsto_div_lam_sq_J h ((S.finite_stage_factor_spec h).hTendsto15 x y n hy hn)
  | .inf _, _, _ => ⟨fun _ ℓ => (S.A.pl ℓ).nu2 0, fun _ ℓ => ((S.A.pl ℓ).center_properties 0 0).2.1,
      fun _ _ _ => by simp [Place2.finiteWeight, Place2.primeDivisors]⟩

variable {S} {x z : S.X} {y y' : ℕ → S.A.M.F} {c : ℕ} {E : ℕ → ℝ} {e : ℝ}

theorem defect_bound_limit_nonneg (hy : S.DegreeCompatible y x.1) (hy' : S.DegreeCompatible y' z.1) (hc : 1 ≤ c)
    (int : ∀ i, LocalModels.IsIntegerStep (y i) (c * S.lam i)) (boundedBy_dual : ∀ i, LocalModels.IsIntegerStep (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.boxDegreeDefect (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) : 0 ≤ e := by
  have low : ∀ᶠ i in (R.U : Filter ℕ),
      -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹) ≤ E i / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [hE, S.eventually_one_le_lam_and_J] with i hi ⟨hl, hIndexJ⟩
    have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
    have hr : (1 : ℝ) ≤ ((c * S.lam i : ℕ) : ℝ) := by push_cast; nlinarith
    have box := S.hA.box (y i) (y' i) 1 _ one_pos hr (hy.1.fin i) (hy'.1.fin i)
      (grid_bounded_one_iff_integer_step.2 (int i)) (grid_bounded_one_iff_integer_step.2 (boundedBy_dual i))
    push_cast at box hr
    rw [div_one] at box
    have hLogBound28 : Real.log (2 * (c * S.lam i)) ≤ 2 * (c * S.lam i) :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have c0 := S.hA.nonneg
    have bound : -(2 * S.c₀ * (c * S.lam i) ^ 2) ≤ E i := by
      nlinarith [mul_le_mul_of_nonneg_left hLogBound28
        (mul_nonneg c0 (by linarith : (0 : ℝ) ≤ c * S.lam i))]
    have pos : 0 < (S.lam i : ℝ) ^ 2 * R.J i := mul_pos (pow_pos (by linarith) 2) (by linarith)
    rw [le_div_iff₀ pos]
    have : -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹) * ((S.lam i : ℝ) ^ 2 * R.J i) =
        -(2 * S.c₀ * (c * S.lam i) ^ 2) := by field_simp
    linarith
  have zero : Tendsto (fun i => -(2 * S.c₀ * (c : ℝ) ^ 2 * (R.J i)⁻¹)) (R.U : Filter ℕ) (𝓝 0) := by
    simpa using (((R.hIndexJ.mono_left R.hU).inv_tendsto_atTop).const_mul (2 * S.c₀ * (c : ℝ) ^ 2)).neg
  exact le_of_tendsto_of_tendsto zero he low

theorem infinite_defect_le_limit {𝔭 : Place2} (h : 𝔭.withinBounds R) {u} (hu : 𝔭 = .inf u) (p : (S.stageFactor 𝔭).B)
    (hy : S.DegreeCompatible y x.1) (hy' : S.DegreeCompatible y' z.1)
    (int : ∀ i, LocalModels.IsIntegerStep (y i) (c * S.lam i)) (boundedBy_dual : ∀ i, LocalModels.IsIntegerStep (y' i) (c * S.lam i))
    (hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.boxDegreeDefect (y i) (y' i) ≤ E i)
    (he : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ) (𝓝 e)) :
    𝔭.depth R * ((S.stageFactor 𝔭).busemannSlope x p + (S.stageFactor 𝔭).busemannSlope z p - (S.stageFactor 𝔭).busemannSlope (x ⊞ z) p) ≤ e := by
  subst hu
  have hDepthPos : 0 < (Place2.inf u).depth R := h.2.2 u rfl
  have lim := S.tendsto_div_lam_sq_log h hDepthPos he
  have hInfPlaceDifference : (S.stageFactor (.inf u)).busemannSlope x p + (S.stageFactor (.inf u)).busemannSlope z p -
      (S.stageFactor (.inf u)).busemannSlope (x ⊞ z) p ≤ e / (Place2.inf u).depth R := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have ev := lim.eventually (gt_mem_nhds (lt_add_of_pos_right (e / (Place2.inf u).depth R) hε))
    have hb := (S.infinite_stage_factor_spec h).col x z y y' c (e / (Place2.inf u).depth R + ε) hy hy' ?_ p
    · linarith
    filter_upwards [hE, ev, h.eventually_log_pos, S.eventually_one_le_lam_and_J] with i hi homogeneousEvaluation hLogBound28 hs
    refine ⟨int i, boundedBy_dual i, hi.trans ?_⟩
    have pos : 0 < (S.lam i : ℝ) ^ 2 * Real.log ((Place2.inf u).u i) :=
      mul_pos (pow_pos (by linarith [hs.1]) 2) hLogBound28
    exact ((div_lt_iff₀ pos).1 homogeneousEvaluation).le
  calc _ ≤ (Place2.inf u).depth R * (e / (Place2.inf u).depth R) := mul_le_mul_of_nonneg_left hInfPlaceDifference hDepthPos.le
    _ = e := by field_simp

theorem sum_le_add_finite_weighted_sum {ι : Type} [Fintype ι] {𝔭 : ι → Place2} (hd : Pairwise fun a a' => (𝔭 a).IsCoprime2 R (𝔭 a'))
    (f : ι → ℝ) {e : ℝ} (h₀ : 0 ≤ e) (h₁ : ∀ a u, 𝔭 a = .inf u → f a ≤ e) :
    ∑ a, f a ≤ e + ∑ a, (𝔭 a).finiteWeight * f a := by
  classical
  by_cases hex : ∃ a₀ u₀, 𝔭 a₀ = .inf u₀
  ·
    obtain ⟨a₀, u₀, h₀'⟩ := hex
    have pt : ∀ a, f a ≤ (𝔭 a).finiteWeight * f a + if a = a₀ then e else 0 := fun a => by
      split_ifs with ha
      · rw [ha, h₀']
        simp only [Place2.finiteWeight, zero_mul, zero_add]
        exact h₁ a₀ u₀ h₀'
      · have hd' : (𝔭 a).IsCoprime2 R (𝔭 a₀) := hd ha
        rw [h₀'] at hd'
        cases hp : 𝔭 a with
        | fin u => simp [Place2.finiteWeight]
        | inf u =>
          rw [hp] at hd'
          exact (hd' : False).elim
    calc ∑ a, f a ≤ ∑ a, ((𝔭 a).finiteWeight * f a + if a = a₀ then e else 0) :=
          Finset.sum_le_sum fun a _ => pt a
      _ = e + ∑ a, (𝔭 a).finiteWeight * f a := by simp [Finset.sum_add_distrib, add_comm]
  ·
    push Not at hex
    have one : ∀ a, (𝔭 a).finiteWeight = 1 := fun a => by
      cases hp : 𝔭 a with
      | fin u => rfl
      | inf u => exact (hex a u hp).elim
    simp only [one, one_mul]
    linarith

variable {ι : Type} [Fintype ι] {𝔭 : ι → Place2} (h : ∀ a, (𝔭 a).withinBounds R)
  (hd : Pairwise fun a a' => (𝔭 a).IsCoprime2 R (𝔭 a')) (p : ∀ a, (S.stageFactor (𝔭 a)).B)
include h hd

theorem sum_weighted_defects_le_of_bounded {a₀ : ℝ≥0} (hx : x ∈ S.boundedStepPoints a₀) (hz : z ∈ S.boundedStepPoints a₀) :
    ∑ a, (𝔭 a).depth R * ((S.stageFactor _).busemannSlope x (p a) + (S.stageFactor _).busemannSlope z (p a) - (S.stageFactor _).busemannSlope (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  classical
  obtain ⟨c, hc, hc1⟩ : ∃ c : ℕ, a₀ ≤ c ∧ 1 ≤ c :=
    ⟨⌈a₀⌉₊ + 1, (Nat.le_ceil a₀).trans (by exact_mod_cast Nat.le_succ _), Nat.le_add_left _ _⟩
  obtain ⟨y, hy, hYStep, hYSpec⟩ := S.exists_rep_integer_step hx hc
  obtain ⟨y', hy', hYPrimeStep, rightMap⟩ := S.exists_rep_integer_step hz hc
  have hb : S.DegreeCompatible (fun i => y i ⊞₂ y' i) (x ⊞ z).1 := (FinitePlace2.DegreeCompatible.box hy hy').1
  choose n hnNonneg eval_mem3 using fun a => S.exists_zero_volume_local_limit (h a) (p a)
  let G : ι → (ℕ → S.A.M.F) → ℕ → ℝ := fun a w i =>
    ∑ ℓ ∈ (𝔭 a).primeDivisors i, Real.log ℓ * (S.A.pl ℓ).b (w i) (n a i ℓ)
  let E : ℕ → ℝ := fun i => S.d.D (y i) + S.d.D (y' i) - S.d.D (y i ⊞₂ y' i) -
    ∑ a, (G a y i + G a y' i - G a (fun j => y j ⊞₂ y' j) i)
  have hE : ∀ᶠ i in (R.U : Filter ℕ), S.d.boxDegreeDefect (y i) (y' i) ≤ E i := by
    have hDisjoint7 : ∀ᶠ i in (R.U : Filter ℕ), ∀ a a', a ≠ a' →
        Disjoint ((𝔭 a).primeDivisors i) ((𝔭 a').primeDivisors i) := by
      simp only [Filter.eventually_all]
      intro a a' hPair
      exact (hd hPair).disjoint_primeDivisors
    filter_upwards [hDisjoint7] with i hi
    exact S.d.boxDegreeDefect_le_sub_local_sums hi (fun a => n a i) (fun a => hnNonneg a i) (hy.1.fin i) (hy'.1.fin i)
      (hYSpec i) (rightMap i)
  let f : ι → ℝ := fun a => (𝔭 a).depth R *
    ((S.stageFactor _).busemannSlope x (p a) + (S.stageFactor _).busemannSlope z (p a) - (S.stageFactor _).busemannSlope (x ⊞ z) (p a))
  have lim : Tendsto (fun i => E i / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.ht y + S.ht y' - S.ht (fun i => y i ⊞₂ y' i) - ∑ a, (𝔭 a).finiteWeight * f a)) := by
    have t1 := (FinitePlace2.IsAdmissibleExtension.tendsto_height_and_nonneg hy.1).1
    have t2 := (FinitePlace2.IsAdmissibleExtension.tendsto_height_and_nonneg hy'.1).1
    have hBoxRep := (FinitePlace2.IsAdmissibleExtension.tendsto_height_and_nonneg hb.1).1
    have hSumTendsto := tendsto_finsetSum (M := ℝ) Finset.univ fun a (_ : a ∈ Finset.univ) =>
      ((eval_mem3 a x y hy).add (eval_mem3 a z y' hy')).sub (eval_mem3 a (x ⊞ z) _ hb)
    convert ((t1.add t2).sub hBoxRep).sub hSumTendsto using 2
    · simp only [E, G, sub_div, add_div, Finset.sum_div]
    · congr 1
      exact Finset.sum_congr rfl fun a _ => by simp only [f]; ring
  have e0 := defect_bound_limit_nonneg hy hy' hc1 hYSpec rightMap hE lim
  have real := fun a u (hu : 𝔭 a = .inf u) =>
    infinite_defect_le_limit (h a) hu (p a) hy hy' hYSpec rightMap hE lim
  have tot := sum_le_add_finite_weighted_sum hd f e0 real
  have least := S.D_le_ht hb
  rw [hYStep, hYPrimeStep] at tot
  have key : ∑ a, f a ≤ S.D x + S.D z - S.D (x ⊞ z) := by linarith
  exact key

theorem sum_weighted_defects_le (x z : S.X) :
    ∑ a, (𝔭 a).depth R * ((S.stageFactor _).busemannSlope x (p a) + (S.stageFactor _).busemannSlope z (p a) - (S.stageFactor _).busemannSlope (x ⊞ z) (p a)) ≤
      S.D x + S.D z - S.D (x ⊞ z) := by
  have hTruncateXTendsto := S.tendsto_truncate2 x
  have hTruncateZTendsto := S.tendsto_truncate2 z
  have hTruncateAddTendsto : Tendsto (fun t => S.truncate2 t x ⊞ S.truncate2 t z) atTop (𝓝 (x ⊞ z)) :=
    (GramCone.continuous_box.tendsto (x, z)).comp (f := fun t : ℝ≥0 => (S.truncate2 t x, S.truncate2 t z))
      (hTruncateXTendsto.prodMk_nhds hTruncateZTendsto)
  have lim : Tendsto (fun t => ∑ a, (𝔭 a).depth R * ((S.stageFactor _).busemannSlope (S.truncate2 t x) (p a) +
      (S.stageFactor _).busemannSlope (S.truncate2 t z) (p a) - (S.stageFactor _).busemannSlope (S.truncate2 t x ⊞ S.truncate2 t z) (p a))) atTop
      (𝓝 (∑ a, (𝔭 a).depth R * ((S.stageFactor _).busemannSlope x (p a) + (S.stageFactor _).busemannSlope z (p a) -
        (S.stageFactor _).busemannSlope (x ⊞ z) (p a)))) :=
    tendsto_finsetSum _ fun a _ => ((((S.additionLawsExistIff (h a)).tendsto_pairing2 hTruncateXTendsto tendsto_const_nhds).add
      ((S.additionLawsExistIff (h a)).tendsto_pairing2 hTruncateZTendsto tendsto_const_nhds)).sub
      ((S.additionLawsExistIff (h a)).tendsto_pairing2 hTruncateAddTendsto tendsto_const_nhds)).const_mul _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hSumLowerApprox := S.lowerSemicontinuous_D (x ⊞ z) (S.D (x ⊞ z) - ε) (by linarith)
  refine le_of_tendsto lim ((hTruncateAddTendsto.eventually hSumLowerApprox).mono fun t ht => ?_)
  have hb := sum_weighted_defects_le_of_bounded h hd p (S.truncate_mem t x) (S.truncate_mem t z)
  have := S.D_truncate_le2 t x
  have := S.D_truncate_le2 t z
  linarith

end FinitePlace2
end EffectiveMixedShimuraModelForm
end AuxiliaryTheory
