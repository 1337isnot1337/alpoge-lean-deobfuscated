/- Reading edition
Splits a surjective additive map into kernel and quotient coordinates and uses their
independence to transport stabilizer projections through compatible quotient maps.
-/

module

public import P.PrimeCoordinates.I.IteratedGrowthFunctionLifts

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RowInterpolation
open MetricCone CompleteCATZeroSpace
variable {Γ Δ Θ : Type} [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

private theorem exists_splitting_of_ker_le_range (φ : Γ →+ Δ) (hφ : Function.Surjective φ) : ∃ (s : Δ → Γ) (ψ : Γ → φ.ker),
    (∀ x, s (φ x) + ψ x = x) ∧ (∀ x (k : φ.ker), ψ (x + k) = k + ψ x) ∧ Function.Bijective fun x => (ψ x, φ x) := by
  obtain ⟨s, hs⟩ := hφ.hasRightInverse
  have ker : ∀ k : φ.ker, φ k = 0 := fun k => k.2
  refine ⟨s, fun x => ⟨x - s (φ x), by simp [hs _]⟩, fun x => by simp, fun x k => Subtype.ext ?_,
    fun x y e => ?_, fun ⟨k, a⟩ => ⟨k + s a, ?_⟩⟩
  · simp only [map_add, ker, add_zero, AddSubgroup.coe_add]
    abel
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact sub_left_injective ((congrArg Subtype.val e₁).trans (congrArg (y - s ·) e₂.symm))
  · simp [ker, hs _]

variable [Fintype Γ] [Fintype Δ] [Fintype Θ] {E E' : SampleDomain → Γ}
omit [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ] in
private theorem indep_of_bijective_coordinates (hE : Uniform2 E) {ψ : Γ → Θ} {φ : Γ → Δ} (bij : Function.Bijective fun x => (ψ x, φ x))
    {Λ : Type} {Z : SampleDomain → Λ} (h : Indep Z E) : Uniform2 (ψ ∘ E) ∧ Indep (ψ ∘ E) (pair2 Z (φ ∘ E)) := by
  have parts : Uniform2 (pair2 (ψ ∘ E) (φ ∘ E)) := hE.comp (uniform_fibers_equiv (Equiv.ofBijective _ bij))
  exact ⟨parts.toPaired, ((h.mono (fun _ _ e => e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e).box_assoc2 parts.linear_independent_of_cover).2⟩

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense]
theorem stabilizerProj_quotient_shift {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {χ : Γ →+ Θ} (hχ : Function.Surjective χ) {μ : Γ →+ Γ}
    (maps : ∀ x, χ x = 0 → φ (μ x) = 0) (jet_block_map_eq_top : ∀ y, φ y = 0 → ∃ x, χ x = 0 ∧ μ x = y) (hE : Uniform2 (pair2 E E'))
    (c : ℝ≥0) {y : W.M.F} (hy : Invariant2 (χ ∘ E') y) : stabilizerProj E (c • partitionValue W (fun ω => E ω + μ (E' ω)) ⊞₂ y) =
      stabilizerProj (φ ∘ E) (c • partitionValue W (fun ω => φ (E ω + μ (E' ω))) ⊞₂ y) := by
  classical
  obtain ⟨s, ψ, -, add, bij⟩ := exists_splitting_of_ker_le_range φ hφ
  obtain ⟨s', ψ', sum, -, hKerSum⟩ := exists_splitting_of_ker_le_range χ hχ
  let μ' : χ.ker →+ φ.ker := (μ.comp χ.ker.subtype).codRestrict φ.ker fun x => maps x x.2
  have hMuSurj : Function.Surjective μ' := fun y =>
    let ⟨x, hx, e⟩ := jet_block_map_eq_top y y.2
    ⟨⟨x, hx⟩, Subtype.ext e⟩
  obtain ⟨u', hIndep13⟩ := indep_of_bijective_coordinates hE.snd hKerSum hE.linear_independent_of_cover
  have high : Indep (fun ω => ψ (E ω + μ (E' ω))) (pair2 E (χ ∘ E')) := by
    convert ((hIndep13.mono (fun _ _ e => congrArg μ' e) fun _ _ e => e).shearMatrix (u'.comp (uniform_fibers_surjective_add_hom μ' hMuSurj))
      fun a => Equiv.addRight (ψ (a.1 + μ (s' a.2)))).2 using 2 with ω
    conv_lhs => rw [← sum (E' ω), map_add, ← add_assoc]
    exact add _ (μ' (ψ' (E' ω)))
  have low : determinedBy (fun ω => φ (E ω + μ (E' ω))) (pair2 (χ ∘ E') (φ ∘ E)) := fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    have := maps (E' ω - E' ω') (by rw [map_sub]; exact sub_eq_zero.2 e₁)
    rw [map_sub, map_sub, sub_eq_zero] at this
    simp only [map_add, this]
    exact congrArg (· + _) e₂
  have hDetPair : determinedBy (pair2 (χ ∘ E') (φ ∘ E)) (pair2 E (χ ∘ E')) := fun _ _ e =>
    congrArg (fun a => (a.2, φ a.1)) e
  have split : partitionValue W (fun ω => E ω + μ (E' ω)) =
      partitionValue W (fun ω => ψ (E ω + μ (E' ω))) ⊞₂ partitionValue W fun ω => φ (E ω + μ (E' ω)) := by
    rw [← (partitionElement_pair_of_indep (high.mono (fun _ _ e => e) fun _ _ e => low _ _ (hDetPair _ _ e))).1]
    exact partitionElement_eq_of_refines (fun _ _ e => bij.1 e) fun _ _ e => congrArg (fun x => (ψ x, φ x)) e
  have ind := (indep_of_bijective_coordinates hE.toPaired bij (hE.linear_independent_of_cover.symm.mono (fun _ _ e => congrArg χ e) fun _ _ e => e)).2
  have hPartitionFixed := (stabilizer_fixed_closed_subcone _).1.smul c _ ((partitionElement_fixedByStabilizer (W := W) (ind.2.1.of_determined low)).mono low)
  have hPairMem2 : Invariant2 (pair2 (χ ∘ E') (φ ∘ E)) y := hy.mono fun _ _ e => congrArg Prod.fst e
  have fix := (stabilizer_fixed_closed_subcone _).1.box _ hPartitionFixed _ hPairMem2
  have outputNode := (polar_partitionElement (W := W) high.1).smul c
  have fix' := (stabilizer_fixed_closed_subcone _).1.smul c _ (partitionElement_fixedByStabilizer (W := W) high.1)
  have zero : InFixedPolar (0 : W.M.F) := fun u _ => (inner_zero_left2 u).le
  have drop := pair_proj_box_of_indep (Z := φ ∘ E) ind (fun _ _ e => congrArg Prod.snd e) zero (stabilizer_fixed_closed_subcone _).1.zero fix
  rw [zero_box, zero_box] at drop
  rw [split, smul_box, ← (dist_box_and_assoc_of_indep high outputNode fix' (Invariant2.mono hPartitionFixed hDetPair) (hPairMem2.mono hDetPair)).2,
    proj_box_eq_of_indep high (fun _ _ e => congrArg Prod.fst e) outputNode fix' (Invariant2.mono fix hDetPair), ← drop]
  exact stabilizer_proj_eq_of_mutual_dep (fun _ _ e => bij.1 e) (fun _ _ e => congrArg (fun x => (ψ x, φ x)) e) _

theorem scaled_operator_comp_surjective {φ : Γ →+ Δ} (hφ : Function.Surjective φ) {y : (SampleDomain → Δ) → W.M.F} (hy : Eqv y) (c : ℝ≥0)
    (hE : Uniform2 E) : meet2 W c (fun E => y (φ ∘ E)) E = meet2 W c y (φ ∘ E) := by
  obtain ⟨E', hEPrime, ind⟩ := exists_nondegenerate_indep Γ hE.1
  have bal := uniform_fibers_surjective_add_hom φ hφ
  have u : Uniform2 (pair2 E E') := nondegenerate_pair_iff.2 ⟨hE, hEPrime, ind.symm⟩
  have u' : Uniform2 (pair2 (φ ∘ E) (φ ∘ E')) := nondegenerate_pair_iff.2 ⟨hE.comp bal, hEPrime.comp bal,
    ind.symm.mono (fun _ _ e => congrArg φ e) fun _ _ e => congrArg φ e⟩
  have := stabilizerProj_quotient_shift (μ := AddMonoidHom.id Γ) hφ hφ (fun _ e => e) (fun y e => ⟨y, e, rfl⟩) u c (hy.perm_apply_eq_of_fixes_torsion u'.snd)
  rw [projected_shift_eq_of_pair (hy.comp bal) c u, projected_shift_eq_of_pair hy c u', box_comm, box_comm (y _)]
  simpa only [AddMonoidHom.id_apply, map_add, Function.comp_apply] using this

end AuxiliaryTheory.PrimeCoordinates.RowInterpolation
