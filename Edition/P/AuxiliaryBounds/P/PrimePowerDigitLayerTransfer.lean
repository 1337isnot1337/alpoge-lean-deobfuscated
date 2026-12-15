/- Reading edition
Separates the highest base p digit from a prime power residue and uses independence to
transfer a unit layer between layered digit sums and partition elements.
-/

module
public import P.AuxiliaryBounds.L.LiftedPartitionDistanceBounds
public import P.AuxiliaryBounds.N.NearFixedConesFromSparseApprox
public import P.AuxiliaryBounds.N.NearFixedVectorsAndPartitionCancellation
public import P.AuxiliaryBounds.P.ProfileStepInterlacingAndExcess
public import P.AuxiliaryBounds.M.ModelIntegralProfileIdentities
public import P.AuxiliaryBounds.M.MidpointProfilesForDigitShears
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.DigitLayerTransfer
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace ZeroEstimates

variable {p : ℕ} [Fact p.Prime]

theorem eq_of_reduction_and_top_digit_eq {n : ℕ} {x y : ZMod (p ^ (n + 1))}
    (hr : ((x.val : ℕ) : ZMod (p ^ n)) = ((y.val : ℕ) : ZMod (p ^ n)))
    (ht : (((x).val / p ^ n : ℕ) : ZMod p) = (((y).val / p ^ n : ℕ) : ZMod p)) : x = y := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hx : x.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt x
  have hy : y.val < p ^ n * p := by rw [← pow_succ]; exact ZMod.val_lt y
  rw [ZMod.natCast_eq_natCast_iff'] at hr
  rw [ZMod.natCast_eq_natCast_iff'] at ht
  rw [Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hx), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul hy)] at ht
  apply ZMod.val_injective
  rw [← Nat.div_add_mod x.val (p ^ n), ← Nat.div_add_mod y.val (p ^ n), ht, hr]

theorem reduction_eq_castHom {n : ℕ} (x : ZMod (p ^ (n + 1))) :
    ((x.val : ℕ) : ZMod (p ^ n)) = ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) (ZMod (p ^ n)) x := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]

def pairShearEquiv (q : ℕ) (c : ZMod q) : ZMod q × ZMod q ≃ ZMod q × ZMod q where
  toFun z := (z.1 + c * z.2, z.2)
  invFun z := (z.1 - c * z.2, z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp

theorem nondegenerate_update_unimodular {q : ℕ} [NeZero q] {F₁ F₂ : SampleDomain → ZMod q} (h : Uniform2 (pair2 F₁ F₂)) (c : ZMod q) :
    Uniform2 (pair2 (fun o => F₁ o + c * F₂ o) F₂) :=
  h.comp (uniform_fibers_equiv (pairShearEquiv q c))


theorem reduction_add_prime_mul {n : ℕ} (x y : ZMod (p ^ (n + 1))) :
    (((x + (p : ZMod (p ^ (n + 1))) * y).val : ℕ) : ZMod (p ^ n)) =
      ((x.val : ℕ) : ZMod (p ^ n)) + (p : ZMod (p ^ n)) * ((y.val : ℕ) : ZMod (p ^ n)) := by
  rw [reduction_eq_castHom, reduction_eq_castHom x, reduction_eq_castHom y, map_add, map_mul, map_natCast]

theorem uniform_fibers_fst_of_equiv {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] (e : Γ ≃ Δ × Θ) :
    isBalancedMap fun a => (e a).1 := by
  intro c
  have h₁ : Nat.card {a // (e a).1 = c} = Nat.card {x : Δ × Θ // x.1 = c} :=
    Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  have e₂ : {x : Δ × Θ // x.1 = c} ≃ Θ :=
    { toFun := fun x => x.1.2
      invFun := fun t => ⟨(c, t), rfl⟩
      left_inv := fun x => by
        obtain ⟨⟨a, b⟩, h⟩ := x
        simp only at h
        subst h
        rfl
      right_inv := fun _ => rfl }
  rw [h₁, Nat.card_congr e₂, Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_prod, mul_comm]

theorem nondegenerate_unshear_top_digit_pair {n : ℕ} {ρ : Type} [Fintype ρ] (v : ZMod (p ^ n))
    {A B : SampleDomain → ZMod (p ^ (n + 1))} {R R' : SampleDomain → ρ} {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)}
    (hu : Uniform2 fun o => (A o, B o, R o, R' o))
    (h₁ : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = firstCoord o + v * secondCoord o)
    (h₂ : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = secondCoord o) :
    Uniform2 fun o => ((firstCoord o, secondCoord o), (((((A o)).val / p ^ n : ℕ) : ZMod p), R o)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne'⟩
  have : NeZero p := ⟨hp.ne'⟩
  let red : ZMod (p ^ (n + 1)) → ZMod (p ^ n) := fun x => ((x.val : ℕ) : ZMod (p ^ n))
  let g : ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ →
      ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ) :=
    fun x => (((red x.1 - v * red x.2.1, red x.2.1), ((((x.1).val / p ^ n : ℕ) : ZMod p), x.2.2.1)),
      ((((x.2.1).val / p ^ n : ℕ) : ZMod p), x.2.2.2))
  have hinj : Function.Injective g := by
    rintro ⟨a, b, r, r'⟩ ⟨a', b', s, s'⟩ h
    simp only [g, Prod.mk.injEq] at h
    obtain ⟨⟨⟨hA, hB⟩, hPairCondition, hr⟩, hOuterCondition, hr'⟩ := h
    have hA' : red a = red a' := by rw [hB] at hA; exact sub_left_injective hA
    have ha : a = a' := eq_of_reduction_and_top_digit_eq hA' hPairCondition
    have hb : b = b' := eq_of_reduction_and_top_digit_eq hB hOuterCondition
    rw [ha, hb, hr, hr']
  have hcard : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ × ρ) =
      Fintype.card (((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ)) × (ZMod p × ρ)) := by
    simp only [Fintype.card_prod, ZMod.card, pow_succ]
    ring
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hinj, hcard⟩)
  have hc := hu.comp (uniform_fibers_fst_of_equiv e)
  convert hc using 1
  funext o
  simp only [Function.comp_apply, e, Equiv.ofBijective_apply, g, red, h₁, h₂, add_sub_cancel_right]


theorem loc_of_determined_by_restriction {Γ : Type} {L : SampleDomain → Γ} {I : Finset CoordSlot} (h : determinedBy L (restrictTo I)) : Loc L :=
  ⟨I, fun x y hxy => h x y (funext fun n => hxy n (by exact_mod_cast n.2))⟩

theorem approx_restriction_of_dist_le {W : ResidueClosureModel p} [W.IsDense] {I₀ : Finset CoordSlot} {η δ : ℝ} {u u' : W.M.F}
    (hu : nearFixed I₀ η u) (h : dist u' u ≤ δ) : nearFixed I₀ (η + δ) u' := by
  have hc := stabilizer_fixed_closed_subcone (X := W.M.F) (restrictTo I₀)
  have hC := hc.1.closed_convex_nonempty hc.2
  unfold nearFixed at *
  calc dist u' (stabilizerProj (restrictTo I₀) u') ≤ dist u' (stabilizerProj (restrictTo I₀) u) := dist_proj_le hC _ (proj_mem hC u)
    _ ≤ dist u' u + dist u (stabilizerProj (restrictTo I₀) u) := dist_triangle _ _ _
    _ ≤ δ + η := add_le_add h hu
    _ = η + δ := add_comm _ _

theorem approx_restriction_of_partition_dist {W : ResidueClosureModel p} [W.IsDense] {I₀ : Finset CoordSlot} {Γ Δ : Type} {L : SampleDomain → Γ}
    {Z : SampleDomain → Δ} {δ : ℝ} (hL : determinedBy L (restrictTo I₀)) (h : dist (partitionValue W L) (partitionValue W Z) ≤ δ) : nearFixed I₀ δ (partitionValue W Z) := by
  have h0 : nearFixed I₀ 0 (partitionValue W L) := nearFixed_zero_of_fixed (Invariant2.mono (partitionElement_fixedByStabilizer (loc_of_determined_by_restriction hL)) hL)
  simpa using approx_restriction_of_dist_le h0 (by rw [dist_comm]; exact h)


section Cone

variable {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D)

theorem decreasing_unit_block {n : ℕ} : IsDecreasingProfile n (Cone.prefixProfile n (1 : ℝ → ℝ≥0)) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold Cone.prefixProfile; split_ifs
    · exact measurable_one
    · exact measurable_zero
  · unfold Cone.prefixProfile; split_ifs <;> simp
  · unfold Cone.prefixProfile; split_ifs <;> first | omega | simp
  · unfold Cone.prefixProfile; simp [show ¬ m < n by omega]

open LogIntegration in
theorem perturbed_units_eq_add_unit_block {n : ℕ} {ω : ℕ → ℝ → ℝ≥0} (hω : IsDecreasingProfile n ω) :
    truncatedProfile ω n = ω + Cone.prefixProfile n (1 : ℝ → ℝ≥0) := by
  funext i μ
  simp only [truncatedProfile, Cone.prefixProfile, Pi.add_apply]
  split_ifs with h
  · simp
  · simp [hω.2.2.2 i (by omega)]

open LogIntegration in
theorem absorb_lower_digits_into_profile (hW : StandardWindowConventions) {n : ℕ} {ρ' : Type} {A : SampleDomain → ZMod (p ^ (n + 1))} {residueMap5 : SampleDomain → ρ'}
    {primaryForm F₂ : SampleDomain → ZMod (p ^ n)} {ω : ℕ → ℝ → ℝ≥0} (hω : IsDecreasingProfile n ω)
    (hACastEq : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = primaryForm o) (hU : Uniform2 (pair2 primaryForm F₂))
    (hI : Indep (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), residueMap5 o)) (pair2 primaryForm F₂)) :
    (layeredDigitSum S n ω primaryForm ⊞₂ layeredDigitSum S n ω F₂) ⊞₂ partitionValue W (pair2 A residueMap5) =
      (layeredDigitSum S n (truncatedProfile ω n) primaryForm ⊞₂ layeredDigitSum S n ω F₂) ⊞₂ partitionValue W (fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), residueMap5 o)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  set Z : SampleDomain → ZMod p × ρ' := fun o => (((((A o)).val / p ^ n : ℕ) : ZMod p), residueMap5 o) with hDataZ
  have hL : Uniform2 primaryForm := hU.of_pair_left
  have hConeEval : layeredDigitSum S n (Cone.prefixProfile n 1) primaryForm = partitionValue W primaryForm := by
    rw [Cone.layered_digit_sum_unit_step S hW le_rfl hL]
    congr 1
    funext o
    simp [Function.comp, reduce2]
  have hFstIndepZ : Indep primaryForm Z :=
    hI.symm.mono (fun o o' h => congrArg Prod.fst h) (fun _ _ h => h)
  have hA : partitionValue W (pair2 A residueMap5) = partitionValue W primaryForm ⊞₂ partitionValue W Z := by
    have h1 : partitionValue W (pair2 A residueMap5) = partitionValue W (pair2 primaryForm Z) := by
      apply partitionElement_eq_of_refines
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        obtain ⟨h3, h4⟩ := Prod.mk.inj h2
        have hAEq : A o = A o' := eq_of_reduction_and_top_digit_eq ((hACastEq o).trans (h1.trans (hACastEq o').symm)) h3
        show (A o, residueMap5 o) = (A o', residueMap5 o')
        rw [hAEq, h4]
      · intro o o' h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        show (primaryForm o, (((((A o)).val / p ^ n : ℕ) : ZMod p), residueMap5 o)) = (primaryForm o', (((((A o')).val / p ^ n : ℕ) : ZMod p), residueMap5 o'))
        rw [← hACastEq o, ← hACastEq o', h1, h2]
    rw [h1, (partitionElement_pair_of_indep hFstIndepZ).1]
  have hB : layeredDigitSum S n (truncatedProfile ω n) primaryForm = layeredDigitSum S n ω primaryForm ⊞₂ partitionValue W primaryForm := by
    rw [perturbed_units_eq_add_unit_block hω, Cone.weighted_sum_add S hω decreasing_unit_block hL, hConeEval]
  obtain ⟨ℒ, hLattice6, hmem, hfix, -⟩ := S.exists_flat_subcone_orthogonal_cones (Uniform2.fin_two_of_pair hU)
  have hu : layeredDigitSum S n ω primaryForm ∈ ℒ := hmem 0 _ (Cone.layered_digit_sum_mem_cone S hω)
  have hw : layeredDigitSum S n ω F₂ ∈ ℒ := hmem 1 _ (Cone.layered_digit_sum_mem_cone S hω)
  have hf : partitionValue W primaryForm ∈ ℒ := hConeEval ▸ hmem 0 _ (Cone.layered_digit_sum_mem_cone S decreasing_unit_block)
  have hPairDetermined3 : determinedBy (fun o (α : Fin 2) => ![primaryForm, F₂] α o) (pair2 primaryForm F₂) := by
    intro o o' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    fin_cases α
    · simpa using h1
    · simpa using h2
  have hFixedPair3 : ∀ x ∈ ℒ, Invariant2 (pair2 primaryForm F₂) x := fun x hx => (hfix x hx).2.mono hPairDetermined3
  have key := (dist_box_and_assoc_of_indep (W := W) hI (polar_partitionElement hI.1) (partitionElement_fixedByStabilizer hI.1) (hFixedPair3 _ hf)
    (hFixedPair3 _ (hLattice6.box _ hu _ hw))).2
  rw [hA, hB]
  calc (layeredDigitSum S n ω primaryForm ⊞₂ layeredDigitSum S n ω F₂) ⊞₂ (partitionValue W primaryForm ⊞₂ partitionValue W Z)
      = (partitionValue W Z ⊞₂ partitionValue W primaryForm) ⊞₂ (layeredDigitSum S n ω primaryForm ⊞₂ layeredDigitSum S n ω F₂) := by
        rw [box_comm (partitionValue W primaryForm) (partitionValue W Z), box_comm]
    _ = partitionValue W Z ⊞₂ (partitionValue W primaryForm ⊞₂ (layeredDigitSum S n ω primaryForm ⊞₂ layeredDigitSum S n ω F₂)) := key.symm
    _ = (partitionValue W primaryForm ⊞₂ (layeredDigitSum S n ω primaryForm ⊞₂ layeredDigitSum S n ω F₂)) ⊞₂ partitionValue W Z := box_comm _ _
    _ = ((layeredDigitSum S n ω primaryForm ⊞₂ partitionValue W primaryForm) ⊞₂ layeredDigitSum S n ω F₂) ⊞₂ partitionValue W Z := by
        rw [← hLattice6.box_assoc2 hf hu hw, box_comm (partitionValue W primaryForm) (layeredDigitSum S n ω primaryForm)]



theorem transfer_unit_layer_to_partition (hW : StandardWindowConventions) {n : ℕ} {ρ' : Type} {A B : SampleDomain → ZMod (p ^ (n + 1))} {residueMap5 : SampleDomain → ρ'}
    {primaryForm F₂ : SampleDomain → ZMod (p ^ n)} {a a₀ c : ℕ → ℝ → ℝ≥0} (ha₀ : IsDecreasingProfile n a₀) (hc : IsDecreasingProfile n c)
    (hAgreeWindow : ∀ i, ∀ μ ∈ admissibleInterval p, a i μ = (a₀ + Cone.prefixProfile (n + 1) (1 : ℝ → ℝ≥0)) i μ)
    (hACast : ∀ o, (((A o).val : ℕ) : ZMod (p ^ n)) = primaryForm o) (hBCast : ∀ o, (((B o).val : ℕ) : ZMod (p ^ n)) = F₂ o)
    (hU : Uniform2 (pair2 A B)) (hI : Indep residueMap5 (pair2 A B)) :
    (layeredDigitSum S (n + 1) a A ⊞₂ layeredDigitSum S (n + 1) c B) ⊞₂ partitionValue W residueMap5 =
      (layeredDigitSum S n a₀ primaryForm ⊞₂ layeredDigitSum S n c F₂) ⊞₂ partitionValue W (pair2 A residueMap5) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hA : Uniform2 A := hU.of_pair_left
  have hB : Uniform2 B := (hU.comp (uniform_fibers_equiv (Equiv.prodComm _ _))).of_pair_left
  have ha₀' : IsDecreasingProfile (n + 1) a₀ :=
    ⟨ha₀.1, ha₀.2.1, ha₀.2.2.1, fun m hm => ha₀.2.2.2 m (by omega)⟩
  have hc' : IsDecreasingProfile (n + 1) c :=
    ⟨hc.1, hc.2.1, hc.2.2.1, fun m hm => hc.2.2.2 m (by omega)⟩
  have hConeEval : layeredDigitSum S (n + 1) (Cone.prefixProfile (n + 1) 1) A = partitionValue W A := by
    rw [Cone.layered_digit_sum_unit_step S hW le_rfl hA]
    congr 1
    funext o
    simp [Function.comp, reduce2]
  have hPa : layeredDigitSum S (n + 1) a A = layeredDigitSum S (n + 1) a₀ A ⊞₂ partitionValue W A := by
    rw [Cone.layered_digit_sum_congr_on_window S hAgreeWindow, Cone.weighted_sum_add S ha₀' decreasing_unit_block hA, hConeEval]
  have hSuccA : layeredDigitSum S (n + 1) a₀ A = layeredDigitSum S n a₀ primaryForm := by
    rw [(Cone.layered_digit_sum_truncate S ha₀ (Nat.le_succ n) hA).2]
    congr 1
    funext o
    simp [Function.comp, reduce2, hACast]
  have hSuccB : layeredDigitSum S (n + 1) c B = layeredDigitSum S n c F₂ := by
    rw [(Cone.layered_digit_sum_truncate S hc (Nat.le_succ n) hB).2]
    congr 1
    funext o
    simp [Function.comp, reduce2, hBCast]
  have hIndepA : Indep A residueMap5 := hI.symm.mono (fun _ _ h => congrArg Prod.fst h) (fun _ _ h => h)
  have hF : partitionValue W (pair2 A residueMap5) = partitionValue W A ⊞₂ partitionValue W residueMap5 := (partitionElement_pair_of_indep hIndepA).1
  obtain ⟨ℒ, hLattice6, hmem, hfix, -⟩ := S.exists_flat_subcone_orthogonal_cones (Uniform2.fin_two_of_pair hU)
  have hu : layeredDigitSum S (n + 1) a₀ A ∈ ℒ := hmem 0 _ (Cone.layered_digit_sum_mem_cone S ha₀')
  have hw : layeredDigitSum S (n + 1) c B ∈ ℒ := hmem 1 _ (Cone.layered_digit_sum_mem_cone S hc')
  have hf : partitionValue W A ∈ ℒ := hConeEval ▸ hmem 0 _ (Cone.layered_digit_sum_mem_cone S decreasing_unit_block)
  have hPairDetermined3 : determinedBy (fun o (α : Fin 2) => ![A, B] α o) (pair2 A B) := by
    intro o o' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    funext α
    fin_cases α
    · simpa using h1
    · simpa using h2
  have hFixedPair3 : ∀ x ∈ ℒ, Invariant2 (pair2 A B) x := fun x hx => (hfix x hx).2.mono hPairDetermined3
  have key := (dist_box_and_assoc_of_indep (W := W) hI (polar_partitionElement hI.1) (partitionElement_fixedByStabilizer hI.1) (hFixedPair3 _ hf)
    (hFixedPair3 _ (hLattice6.box _ hu _ hw))).2
  rw [hPa, ← hSuccA, ← hSuccB, hF]
  set u := layeredDigitSum S (n + 1) a₀ A
  set w := layeredDigitSum S (n + 1) c B
  calc ((u ⊞₂ partitionValue W A) ⊞₂ w) ⊞₂ partitionValue W residueMap5 = (partitionValue W A ⊞₂ (u ⊞₂ w)) ⊞₂ partitionValue W residueMap5 := by
        rw [box_comm u (partitionValue W A), hLattice6.box_assoc2 hf hu hw]
    _ = partitionValue W residueMap5 ⊞₂ (partitionValue W A ⊞₂ (u ⊞₂ w)) := box_comm _ _
    _ = (partitionValue W residueMap5 ⊞₂ partitionValue W A) ⊞₂ (u ⊞₂ w) := key
    _ = (u ⊞₂ w) ⊞₂ (partitionValue W A ⊞₂ partitionValue W residueMap5) := by rw [box_comm (partitionValue W residueMap5) (partitionValue W A), box_comm]


end Cone

end ZeroEstimates.DigitLayerTransfer
