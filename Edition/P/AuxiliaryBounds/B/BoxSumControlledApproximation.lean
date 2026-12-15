/- Reading edition
Distributes box sums over scaled families for mutually independent variables and assembles
controlled approximations of combined partition sums under invertible coefficient
matrices.
-/

module

public import P.AuxiliaryBounds.D.DigitFlatSubconeForResidueFamilies

public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
export _root_.AuxiliaryTheory.PrimeCoordinates.Locality (prob_eq_one)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Invariant2
export _root_.AuxiliaryTheory.PrimeCoordinates.Invariant2 (finitely_supported)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Invariant2
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InFixedPolar
export _root_.AuxiliaryTheory.PrimeCoordinates.InFixedPolar (gram_eq_zero_of_finite_support)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InFixedPolar
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Loc
export _root_.AuxiliaryTheory.PrimeCoordinates.Loc (stack)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Loc
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Uniform2
export _root_.AuxiliaryTheory.PrimeCoordinates.Uniform2 (exists_representative_of_blocks)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Uniform2
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (dist_finset_box_sum_le_sum_dist asymptoticDist asymptotic_dist_nonneg exists_digit_sum_mul_carry flat_subcone_two_generators polar_weighted_box)
export _root_.AuxiliaryTheory.PrimeCoordinates (shift_eq_of_le_partition smul_box_sum tendsto_dist_translates)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

section Products

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {σ : Type} [Fintype σ]
  {Γ : σ → Type} {Z : ∀ α, SampleDomain → Γ α} {x y V : σ → W.M.F}

theorem box_sum_add_smul_box_sum_of_indep (h : mutuallyIndep Z) (hx : ∀ α, InFixedPolar (x α) ∧ Invariant2 (Z α) (x α))
    (hV : ∀ α, InFixedPolar (V α) ∧ Invariant2 (Z α) (V α)) (hs : ∀ α, InFixedPolar (x α ⊞₂ V α)) (t : ℝ≥0) :
    coneSum Finset.univ x ⊞₂ t • coneSum Finset.univ V = coneSum Finset.univ fun α => x α ⊞₂ t • V α := by
  have hinv : ∀ α (q : W.M.F), GloballyFixed q → pairing2 (x α) q = 0 ∧ pairing2 (V α) q = 0 := fun α q hq =>
    ⟨InFixedPolar.gram_eq_zero_of_finite_support (hx α).1 (Invariant2.finitely_supported (hx α).2 (h.1 α)) hq,
      InFixedPolar.gram_eq_zero_of_finite_support (hV α).1 (Invariant2.finitely_supported (hV α).2 (h.1 α)) hq⟩
  have hind : Indep (fun ω α => Z α ω) (fun _ : SampleDomain => ()) := by
    refine ⟨Loc.stack h.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    simp [Locality.prob_eq_one (fun _ => trivial : ∀ _ : SampleDomain, True)]
  let C : σ → Set W.M.F := fun α => {y | ∃ a b : NNReal, y = a • x α ⊞₂ b • V α}
  have hC : ∀ α, ∀ y ∈ C α, InFixedPolar y ∧ Invariant2 (Z α) y := by
    rintro α y ⟨a, b, rfl⟩
    exact ⟨polar_weighted_box (hx α).1 (hV α).1 (hs α) (hinv α) a b,
      (stabilizer_fixed_closed_subcone _).1.box _ ((stabilizer_fixed_closed_subcone _).1.smul a _ (hx α).2) _ ((stabilizer_fixed_closed_subcone _).1.smul b _ (hV α).2)⟩
  rw [smul_box_sum]
  exact (indep_sum_with_extra_factor h hind (fun α => let hf := flat_subcone_two_generators (x α) (V α); ⟨hf.zero, hf.smul, hf.box⟩) hC
    (fun α => ⟨1, 0, by rw [one_smul, MetricCone.zero_smul', box_zero]⟩)
    (fun α => ⟨0, t, by rw [MetricCone.zero_smul', zero_box]⟩) (stabilizer_fixed_closed_subcone _).1.zero
    (stabilizer_fixed_closed_subcone _).1.zero).2.2.2

theorem controlled_approx_finset_box_sum (h : mutuallyIndep Z) (hx : ∀ α, InFixedPolar (x α) ∧ Invariant2 (Z α) (x α))
    (hy : ∀ α, InFixedPolar (y α) ∧ Invariant2 (Z α) (y α)) (hV : ∀ α, InFixedPolar (V α) ∧ Invariant2 (Z α) (V α))
    (hPolarX2 : ∀ α, InFixedPolar (x α ⊞₂ V α)) (hyValid : ∀ α, InFixedPolar (y α ⊞₂ V α)) (controlled_approx_of_same_point : ∀ α, ControlledApprox (V α) (x α) (y α)) :
    ControlledApprox (coneSum Finset.univ V) (coneSum Finset.univ x) (coneSum Finset.univ y) := by
  have hsum :
      Tendsto (fun t : NNReal => ∑ α, dist (x α ⊞₂ t • V α) (y α ⊞₂ t • V α)) atTop (𝓝 0) := by
    rw [← Finset.sum_eq_zero (s := Finset.univ) fun α _ => controlled_approx_of_same_point α]
    exact tendsto_finsetSum Finset.univ fun α _ => tendsto_dist_translates (V α) (x α) (y α)
  refine le_antisymm (le_of_tendsto_of_tendsto' (tendsto_dist_translates _ _ _) hsum fun t => ?_)
    (asymptotic_dist_nonneg _ _ _)
  rw [box_sum_add_smul_box_sum_of_indep h hx hV hPolarX2 t, box_sum_add_smul_box_sum_of_indep h hy hV hyValid t]
  exact dist_finset_box_sum_le_sum_dist _ _ _

theorem asymptotic_dist_add_indep_fixed_polar {Δ Θ : Type} {Y : SampleDomain → Δ} {Y' : SampleDomain → Θ} (h : Indep Y Y') {V Ξ x y : W.M.F}
    (hN : InFixedPolar V) (hV : Invariant2 Y V) (hOpposite6 : Invariant2 Y' Ξ) (hx : Invariant2 Y' x) (hy : Invariant2 Y' y) :
    asymptoticDist (V ⊞₂ Ξ) x y = asymptoticDist Ξ x y := by
  have hc := fun (t : ℝ≥0) {a b : W.M.F} (ha : Invariant2 Y' a) (hb : Invariant2 Y' b) =>
    dist_box_and_assoc_of_indep h (hN.smul t) ((stabilizer_fixed_closed_subcone Y).1.smul t _ hV) ha hb
  have key : ∀ t : ℝ≥0, ∀ z, Invariant2 Y' z → z ⊞₂ t • (V ⊞₂ Ξ) = t • V ⊞₂ (z ⊞₂ t • Ξ) :=
    fun t z hz => by
    rw [smul_box, box_comm z, ← (hc t ((stabilizer_fixed_closed_subcone Y').1.smul t _ hOpposite6) hz).2, box_comm (t • Ξ)]
  unfold asymptoticDist
  refine iInf_congr fun t => ?_
  rw [key t x hx, key t y hy]
  exact (hc t ((stabilizer_fixed_closed_subcone Y').1.box _ hx _ ((stabilizer_fixed_closed_subcone Y').1.smul t _ hOpposite6))
    ((stabilizer_fixed_closed_subcone Y').1.box _ hy _ ((stabilizer_fixed_closed_subcone Y').1.smul t _ hOpposite6))).1

end Products

private theorem double_box_sum_add_card_smul_of_flat {K : Type} [Field K] {M : FiniteRankModel K} {σ : Type} [Fintype σ]
    {𝒦 : Set M.F} (h : FlatSubcone 𝒦) (s : Finset ℕ) {a : σ → ℕ → M.F} {F : ℕ → M.F}
    (ha : ∀ α, ∀ i ∈ s, a α i ∈ 𝒦) (hF : ∀ i ∈ s, F i ∈ 𝒦) (ϱ : ℝ≥0) :
    ((coneSum Finset.univ fun α => coneSum s (a α)) ⊞₂ ((Fintype.card σ * ϱ : ℝ≥0) • coneSum s F)) =
      coneSum Finset.univ fun α => coneSum s fun i => a α i ⊞₂ ϱ • F i := by
  have hS := h.smul ϱ _ (h.finsetBoxSum_mem hF)
  simp only [h.finsetBoxSum_box (ha _) fun i hi => h.smul ϱ _ (hF i hi), ← smul_box_sum]
  rw [h.finsetBoxSum_box (fun α _ => h.finsetBoxSum_mem (ha α)) fun _ _ => hS, cone_sum_const, Finset.card_univ,
    mul_smul]

private theorem weighted_support_digit_eq_add_low_residues {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W}
    {σ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {E : σ → SampleDomain → ZMod (p ^ (n + 1))}
    (hE : Uniform2 fun ω α => E α ω) (a : σ → ZMod (p ^ (n + 1))) {i : ℕ} (hi : i < n + 1)
    {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) {ϱ : ℝ≥0} (hGammaLe10 : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ ≤ ϱ)
    (hu : Uniform2 (digitLinearCombination i a E)) :
    D.digitCone γ (slotCompression p i ∘ ratio_scalar_descends a E) ⊞₂ ϱ • partitionValue W (reduceCoords i E) =
      D.digitCone γ (digitLinearCombination i a E) ⊞₂ ϱ • partitionValue W (reduceCoords i E) := by
  obtain ⟨κ, hκ⟩ := exists_digit_sum_mul_carry hi a
  have e : slotCompression p i ∘ ratio_scalar_descends a E = fun ω => digitLinearCombination i a E ω + κ (reduceCoords i E ω) :=
    funext fun ω => hκ fun β => E β ω
  have hind : Indep (digitLinearCombination i a E) (reduceCoords i E) :=
    indep_of_complementary_coordinates (nondegenerate_digit_family hE) (fun b => (b.2 : ℕ) = i)
      (fun ω ω' h => Finset.sum_congr rfl fun β _ => congrArg (_ * ·) (h (β, ⟨i, hi⟩) rfl))
      (fun ω ω' h => funext fun β =>
        (prefix_eq_iff_slot_compression_eq hi.le _ _).2 fun k hk => h (β, ⟨k, by omega⟩) (by simp only; omega))
  rw [e]
  exact shift_eq_of_le_partition (D.eqv γ hγ) (WeightedSupportData.le_partition_element_bound D hγ hGammaLe10) hu hind κ

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} {σ : Type} [Fintype σ]
  [DecidableEq σ] {n : ℕ}

theorem prefix_partition_sum_polar_and_fixed {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) : InFixedPolar (prefixPartitionSum W n E) ∧ Invariant2 E (prefixPartitionSum W n E) := by
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := W)
  obtain ⟨I, hI⟩ := hE.1
  obtain ⟨B, hB, -⟩ := Uniform2.exists_representative_of_blocks hE (indep_of_disjoint_supports (Z' := fun _ : SampleDomain => ()) (I' := ∅) hI
    (fun _ _ _ => rfl) (Finset.disjoint_empty_right I))
  exact (prefix_sum_opposite_and_cancellation (D := D) hE hB).2.1

theorem asymptotic_dist_eq_subfamily {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) {τ : Type} [Fintype τ]
    (i : τ ↪ σ) {x y : W.M.F} (hx : Invariant2 (fun ω β => E (i β) ω) x)
    (hy : Invariant2 (fun ω β => E (i β) ω) y) :
    asymptoticDist (familyResidueSum W n E) x y = asymptoticDist (familyResidueSum W n (E ∘ i)) x y := by
  classical
  have hu := (nondegenerate_family_iff.1 hE).1
  obtain ⟨𝒦, hCone5, hm, hN⟩ := exists_flatSubcone_of_indep (W := W) (nondegenerate_family_iff.1 hE).2 fun α => prefix_partition_sum_polar_and_fixed (hu α)
  set s := Finset.univ.filter fun α => α ∉ Set.range i
  set V := coneSum s fun α => prefixPartitionSum W n (E α)
  have hV : V ∈ 𝒦 := hCone5.finsetBoxSum_mem fun α _ => hm α
  have hOpposite6 : familyResidueSum W n (E ∘ i) ∈ 𝒦 := hCone5.finsetBoxSum_mem fun β _ => hm (i β)
  have hsplit : familyResidueSum W n E = V ⊞₂ familyResidueSum W n (E ∘ i) := by
    have hu : Finset.univ = s ∪ Finset.univ.map i := by
      ext α; by_cases h : α ∈ Set.range i <;> simp_all [s]
    rw [familyResidueSum, familyResidueSum, hu, hCone5.cone_sum_union (Finset.disjoint_left.2 fun α (h1 : α ∈ s) h2 =>
      (Finset.mem_filter.1 h1).2 (by simpa using h2))
      fun α _ => hm α, hCone5.cone_sum_map i fun β _ => hm (i β)]
    rfl
  let Y := fun ω (α : {α // α ∉ Set.range i}) => E α ω
  rw [hsplit, asymptotic_dist_add_indep_fixed_polar (Y := Y) (indep_of_complementary_coordinates hE (fun α => α ∉ Set.range i)
      (fun ω ω' e => funext fun a => e a a.2) fun ω ω' e => funext fun β => e (i β) (by simp))
      (hN _ hV) ?_ ?_ hx hy]
  · exact (stabilizer_fixed_closed_subcone _).1.coneSum fun α hα =>
      Invariant2.mono (prefix_partition_sum_polar_and_fixed (hu α)).2 fun _ _ e => congrFun e ⟨α, (Finset.mem_filter.1 hα).2⟩
  · exact (stabilizer_fixed_closed_subcone _).1.coneSum fun β _ => Invariant2.mono (prefix_partition_sum_polar_and_fixed (hu (i β))).2 fun _ _ e => congrFun e β

theorem controlled_approx_matrix_digit_sums {E : σ → SampleDomain → ZMod (p ^ (n + 1))} (hE : Uniform2 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0}
    (hγ : ∀ α i, isAdmissibleWeight p (γ α i)) :
    ControlledApprox (familyResidueSum W (n + 1) E) (coneSum Finset.univ fun α => digitWeightedSum D (n + 1) (γ α) (ratio_scalar_descends (g α) E))
      (coneSum Finset.univ fun α => digitWeightedSum D (n + 1) (γ α) (digitwiseLinearCombination (g α) E)) := by
  choose ρ hρ using fun α i => let ⟨b, hb⟩ := (hγ α i).2
    (⟨b, fun μ hμ => hb ⟨μ, hμ, rfl⟩⟩ : ∃ ϱ : ℝ≥0, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ α i μ ≤ ϱ)
  set ϱ : ℝ≥0 := ∑ x ∈ Finset.univ ×ˢ Finset.range (n + 1), ρ x.1 x.2
  have hGammaLe10 : ∀ α, ∀ i ∈ Finset.range (n + 1), ∀ μ ∈ Set.Ico 1 (p : ℝ), γ α i μ ≤ ϱ :=
    fun α i hi μ hμ => (hρ α i μ hμ).trans
      (Finset.single_le_sum (f := fun x => ρ x.1 x.2) (a := (α, i)) (fun _ _ => zero_le)
        (Finset.mem_product.2 ⟨Finset.mem_univ α, hi⟩))
  have mk : ∀ L : σ → SampleDomain → ZMod (p ^ (n + 1)), SamePrefixFibres E L →
      ((coneSum Finset.univ fun α => coneSum (Finset.range (n + 1)) fun i =>
          D.digitCone (γ α i) (slotCompression p i ∘ L α)) ⊞₂
        ((Fintype.card σ * ϱ : ℝ≥0) • coneSum (Finset.range (n + 1)) fun i => partitionValue W (reduceCoords i E))) =
      coneSum Finset.univ fun α => coneSum (Finset.range (n + 1)) fun i =>
        D.digitCone (γ α i) (slotCompression p i ∘ L α) ⊞₂ ϱ • partitionValue W (reduceCoords i E) := fun L hL => by
    obtain ⟨𝒦, hCone5⟩ := exists_digit_support_flat D (SamePrefixFibres.exists_uniform_multiplier_of_lifts hL hE)
    exact double_box_sum_add_card_smul_of_flat hCone5.flat _ (F := fun i => partitionValue W (reduceCoords i E))
      (fun α i hi => hCone5.digitCone (hγ α i) α i (Finset.mem_range.1 hi)) (fun i hi => by
        rw [← hL.partition_element_low_residues_eq (Finset.mem_range.1 hi).le]; exact hCone5.low (Finset.mem_range.1 hi).le) ϱ
  have hu' := nondegenerate_digit_family (SamePrefixFibres.exists_uniform_multiplier_of_lifts (same_prefix_fibres_digitwise_matrix E hg) hE)
  refine controlled_approx_of_eq (t := (Fintype.card σ * ϱ : ℝ≥0)) ?_
  rw [family_residue_sum_eq_sum_low_residues hE]
  refine (mk _ (same_prefix_fibres_matrix E hg)).trans ((finsetBoxSum_congr fun α _ => finsetBoxSum_congr fun i hi => ?_).trans
    (mk _ (same_prefix_fibres_digitwise_matrix E hg)).symm)
  have hi' := Finset.mem_range.1 hi
  have hu : Uniform2 (digitLinearCombination i (g α) E) := by
    rw [← slot_compression_digitwise_linear_combination (g α) E hi']; exact (nondegenerate_family_iff.1 hu').1 (α, ⟨i, hi'⟩)
  rw [slot_compression_digitwise_linear_combination (g α) E hi']
  exact weighted_support_digit_eq_add_low_residues hE (g α) hi' (hγ α i) (hGammaLe10 α i hi) hu

theorem controlled_approx_digitwise_matrix_sum {E : σ → SampleDomain → ZMod (p ^ (n + 1))} (hE : Uniform2 fun ω α => E α ω)
    {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) {γ : σ → ℕ → ℝ → ℝ≥0}
    (hγ : ∀ α i, isAdmissibleWeight p (γ α i)) {x : σ → W.M.F} (hx : ∀ α, Invariant2 (ratio_scalar_descends (g α) E) (x α))
    (h : ∀ α, ControlledApprox (prefixPartitionSum W (n + 1) (ratio_scalar_descends (g α) E)) (x α) (digitWeightedSum D (n + 1) (γ α) (ratio_scalar_descends (g α) E)))
    (hp : 3 ≤ p) :
    ControlledApprox (familyResidueSum W (n + 1) E) (coneSum Finset.univ x)
      (coneSum Finset.univ fun α => digitWeightedSum D (n + 1) (γ α) (digitwiseLinearCombination (g α) E)) := by
  have hL : Uniform2 fun ω α => ratio_scalar_descends (g α) E ω := SamePrefixFibres.exists_uniform_multiplier_of_lifts (same_prefix_fibres_matrix E hg) hE
  have hSlotNondeg := (nondegenerate_family_iff.1 hL).1
  have slotCompressions := fun α => ControlledApprox.slotCompression (hSlotNondeg α) hp (hγ α) (h α)
  have zeroCompressions := fun α => ControlledApprox.slotCompression (D := D) (hSlotNondeg α) hp (hγ α) (controlled_approx_of_eq (t := 0) rfl)
  have hy : ∀ α, InFixedPolar (digitWeightedSum D (n + 1) (γ α) (ratio_scalar_descends (g α) E)) ∧
      Invariant2 (ratio_scalar_descends (g α) E) (digitWeightedSum D (n + 1) (γ α) (ratio_scalar_descends (g α) E)) := fun α => by
    obtain ⟨𝒦, hCone5⟩ := exists_digit_support_flat D (E := fun (_ : Unit) => ratio_scalar_descends (g α) E)
      (Locality.nondegenerate_comp_equiv (hSlotNondeg α) (Equiv.funUnique Unit _).symm)
    have hm := IsDigitSupportFlat.digitWeightedSum hCone5 (hγ α) ()
    exact ⟨hCone5.outputNode _ hm, Invariant2.mono (hCone5.fix _ hm) fun _ _ e => funext fun _ => e⟩
  have hA := controlled_approx_finset_box_sum (Z := fun α => ratio_scalar_descends (g α) E) (x := x)
    (y := fun α => digitWeightedSum D (n + 1) (γ α) (ratio_scalar_descends (g α) E))
    (V := fun α => prefixPartitionSum W (n + 1) (ratio_scalar_descends (g α) E)) (nondegenerate_family_iff.1 hL).2
    (fun α => ⟨by simpa only [zero_smul', box_zero] using (slotCompressions α).1 0, hx α⟩) hy
    (fun α => prefix_partition_sum_polar_and_fixed (hSlotNondeg α)) (fun α => by simpa only [one_smul] using (slotCompressions α).1 1)
    (fun α => by simpa only [one_smul] using (zeroCompressions α).1 1) h
  rw [show (coneSum Finset.univ fun α => prefixPartitionSum W (n + 1) (ratio_scalar_descends (g α) E)) = familyResidueSum W (n + 1) E from
    SamePrefixFibres.familyPrefixPartitionSum_flat (same_prefix_fibres_matrix E hg) hE] at hA
  exact hA.trans (controlled_approx_matrix_digit_sums hE hg hγ)

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
