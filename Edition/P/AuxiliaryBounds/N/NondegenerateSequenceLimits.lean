/- Reading edition
Studies sequences whose finite subfamilies are nondegenerate, proving convergence of
averaged shifted pairs to stabilizer projections and a norm inequality for limits of
weighted digit pairs.
-/

module

public import P.AuxiliaryBounds.W.WeightedDigitExpansion

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (IndependentCopiesOver balanced_digit finset_box_sum_insert_of_flat conj exists_nondegenerate_indep is_fibre_closed_cone_cancels_on_steps)
export _root_.AuxiliaryTheory.PrimeCoordinates (independent_copy_average_limits projected_shift_equivariant)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.IsBoxCone
export _root_.AuxiliaryTheory.PrimeCoordinates.IsBoxCone (coneSum)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.IsBoxCone
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EvalBounds
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

section Seq

variable {Γ : Type} [Fintype Γ]

def NondegenerateSeq (E : ℕ → SampleDomain → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), Uniform2 fun ω α => E (i α) ω

variable {E : ℕ → SampleDomain → Γ} (hE : NondegenerateSeq E)

include hE

theorem NondegenerateSeq.pair2 {a b : ℕ} (h : a ≠ b) : Uniform2 (pair2 (E a) (E b)) := by
  have inj : Function.Injective ![a, b] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact nondegenerate_comp_equiv (hE (Fin 2) ⟨_, inj⟩) (piFinTwoEquiv fun _ => _)

theorem NondegenerateSeq.exists_renaming_seq_fixing_head : ∃ g, IndependentCopiesOver (E 0) (fun i => E (i + 1)) g := by
  have conj : ∀ i : ℕ, ∃ g : RenamingGroup, rename2 g (E 0) = E 0 ∧ rename2 g (E 1) = E (i + 1) := fun i => by
    obtain ⟨g, hg⟩ := conj' (hE.pair2 one_ne_zero).1 (hE.pair2 i.succ_ne_zero).1 fun c =>
      ((hE.pair2 one_ne_zero).2 c).trans ((hE.pair2 i.succ_ne_zero).2 c).symm
    exact ⟨g, congrArg (Prod.snd ∘ ·) hg, congrArg (Prod.fst ∘ ·) hg⟩
  choose g hg using conj
  refine ⟨g, ⟨fun i => (hg i).1, fun i => (hg i).2, fun i => ?_⟩⟩
  refine (indep_coord_complement (hE (Fin (i + 2)) Fin.valEmbedding) (Fin.last (i + 1))).mono (fun _ _ e => e)
    fun ω ω' e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, fun h => by simp [Fin.ext_iff] at h⟩
  · exact congrFun e ⟨l.succ.castSucc, fun h => by simp [Fin.ext_iff] at h; omega⟩

end Seq

section LocalLemmas

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

omit [AddCommGroup Γ] in
theorem NondegenerateSeq.tendsto_frobenius_lift_stabilizer_proj {E : ℕ → SampleDomain → Γ} (hE : NondegenerateSeq E) {z : (SampleDomain → Γ) → (SampleDomain → Γ) → W.M.F}
    (hz : ∀ (g : RenamingGroup) L L', Uniform2 (PrimeCoordinates.pair2 L L') → g • z L L' = z (rename2 g L) (rename2 g L')) :
    Tendsto (prefixBarycenter fun i => z (E 0) (E (i + 1))) atTop (𝓝 (stabilizerProj (E 0) (z (E 0) (E 1)))) := by
  have fx : ∀ {a b : ℕ}, a ≠ b → Invariant2 (PrimeCoordinates.pair2 (E a) (E b)) (z (E a) (E b)) :=
    fun {a b} hab g hg => by
      rw [hz g _ _ (hE.pair2 hab),
        show rename2 g (E a) = E a from funext fun ω => congrArg Prod.fst (congrFun hg ω),
        show rename2 g (E b) = E b from funext fun ω => congrArg Prod.snd (congrFun hg ω)]
  obtain ⟨g, hg⟩ := hE.exists_renaming_seq_fixing_head
  refine ((independent_copy_average_limits hg (fx (a := 0) (b := 1) one_ne_zero.symm)).2).congr fun N => frobenius_lift_congr fun i _ => ?_
  rw [hz (g i) _ _ (hE.pair2 (by decide : (0 : ℕ) ≠ 1)), hg.keep i, hg.move i]

def shiftedPartition (c : ℝ≥0) (y : (SampleDomain → Γ) → W.M.F) (L L' : SampleDomain → Γ) : W.M.F :=
  y L' ⊞₂ c • partitionValue W fun ω => L ω + L' ω

theorem smul_shifted_pair {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : RenamingGroup) (L L' : SampleDomain → Γ)
    (h : Uniform2 (pair2 L L')) :
    g • shiftedPartition c y L L' = shiftedPartition c y (rename2 g L) (rename2 g L') := by
  rw [shiftedPartition, shiftedPartition, smul_box2, hy g L' (nondegenerate_pair_iff.1 h).2.1, smul_comm,
    smul_partitionElement g (show Loc fun ω => L ω + L' ω from h.1.comp fun p => p.1 + p.2)]
  rfl

theorem NondegenerateSeq.tendsto_frobenius_lift_shifted_partition {E : ℕ → SampleDomain → Γ} (hE : NondegenerateSeq E) {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) :
    Tendsto (prefixBarycenter fun i => shiftedPartition c y (E 0) (E (i + 1))) atTop (𝓝 (meet2 W c y (E 0))) := by
  convert hE.tendsto_frobenius_lift_stabilizer_proj (z := shiftedPartition c y) fun g L L' h => smul_shifted_pair hy c g L L' h using 2
  exact projected_shift_eq_of_pair hy c (hE.pair2 zero_ne_one)

end LocalLemmas

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n : ℕ}

theorem slot_compression_zero_zero2 : slotCompression p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by
  simp [slotCompression]

theorem slot_compression_zero_one3 : slotCompression p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  simp [slotCompression, ZMod.val_one]

def shiftedDigitPair (D : WeightedSupportData W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : SampleDomain → ZMod (p ^ n)) : W.M.F :=
  weightedCoordSum2 D β (digitsEquiv2 p n ∘ L') ⊞₂ weightedCoordSum2 D (fun _ _ => c) fun ω => digitsEquiv2 p n (L ω) + digitsEquiv2 p n (L' ω)

variable [W.IsDense] (D : WeightedSupportData W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, isAdmissibleWeight p (β i))

omit [W.IsDense] in
theorem nondegenerate_digit_family {L L' : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 L L')) :
    Uniform2 (pair2 (digitsEquiv2 p n ∘ L) (digitsEquiv2 p n ∘ L')) := by
  exact h.comp (uniform_fibers_equiv ((digitsEquiv2 p n).prodCongr (digitsEquiv2 p n)))

omit [W.IsDense] in
theorem weighted_digit_vector_digits_equiv (β : ℕ → ℝ → ℝ≥0) (L : SampleDomain → ZMod (p ^ n)) :
    weightedCoordSum2 D β (digitsEquiv2 p n ∘ L) = digitWeightedSum D n β L := by
  show digitWeightedSum D n β ((digitsEquiv2 p n).symm ∘ digitsEquiv2 p n ∘ L) = _
  rw [← Function.comp_assoc, Equiv.symm_comp_self]
  rfl

omit [W.IsDense] in
theorem shifted_digit_pair_eq_box_sums (β : ℕ → ℝ → ℝ≥0) (L L' : SampleDomain → ZMod (p ^ n)) : shiftedDigitPair D c β L L' =
    coneSum (Finset.range n) (fun i => D.digitCone (β i) (slotCompression p i ∘ L')) ⊞₂
      coneSum (Finset.range n) fun i =>
        D.digitCone (fun _ => c) fun ω => slotCompression p i (L ω) + slotCompression p i (L' ω) := by
  have e : ∀ (x : ZMod (p ^ n)) (i : Fin n), digitsEquiv2 p n x i = slotCompression p i x := fun x i => by
    simpa using (slot_compression_digits_equiv_symm i.2 (digitsEquiv2 p n x)).symm
  rw [shiftedDigitPair, weighted_coord_sum_eq_finset_box_sum D (E := digitsEquiv2 p n ∘ L') (u := fun i => D.digitCone (β i) (slotCompression p i ∘ L')) fun i =>
      congrArg _ (funext fun ω => e _ i),
    weighted_coord_sum_eq_finset_box_sum D (u := fun i => D.digitCone (fun _ => c) fun ω => slotCompression p i (L ω) + slotCompression p i (L' ω))
      fun i => congrArg _ (funext fun ω => by simp [e])]

include hβ

theorem smul_weighted_digit_pair (g : RenamingGroup) (L L' : SampleDomain → ZMod (p ^ n)) (h : Uniform2 (pair2 L L')) :
    g • shiftedDigitPair D c β L L' = shiftedDigitPair D c β (rename2 g L) (rename2 g L') := by
  have u := nondegenerate_digit_family h
  rw [shiftedDigitPair, shiftedDigitPair, smul_box2]
  congr 1
  · exact (equivariant_polar_family_weighted_coord_sum D hβ).eqv g _ (nondegenerate_snd_of_pair u)
  · exact (equivariant_polar_family_weighted_coord_sum D fun _ => isAdmissibleWeight.const c).eqv g _ (nondegenerate_snd_of_pair (nondegenerate_pair_add_left u))

theorem stabilizer_proj_shifted_digit_pair {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hGammaLe10 : ∀ i μ, β i μ ≤ ϱ) {L L' : SampleDomain → ZMod (p ^ n)}
    (h : Uniform2 (pair2 L L')) : stabilizerProj L (shiftedDigitPair D c β L L') = digitWeightedSum D n ((fun _ _ => c) ⊓ β) L := by
  rw [stabilizer_proj_eq_of_mutual_dep (Z := L) (Z' := digitsEquiv2 p n ∘ L) (fun _ _ e => (digitsEquiv2 p n).injective e)
    (fun _ _ e => congrArg (digitsEquiv2 p n) e), ← weighted_digit_vector_digits_equiv]
  exact stabilizer_proj_weighted_coord_sum_add D hβ (fun _ => isAdmissibleWeight.const c) h0 hGammaLe10 (nondegenerate_digit_family h)

theorem controlled_approx_weighted_digit_pair (hp : 3 ≤ p) {x : DigitFamily W (n + 1)} (hx : Eqv x)
    (controlled_approx_of_same_point : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (n + 1) L) (x L) (digitWeightedSum D (n + 1) β L))
    {L L' : SampleDomain → ZMod (p ^ (n + 1))} (h : Uniform2 (pair2 L L')) :
    ControlledApprox (familyResidueSum W (n + 1) ![L, L']) (shiftedPartition c x L L') (shiftedDigitPair D c β L L') := by
  have hL : Uniform2 fun ω => L ω + L' ω := nondegenerate_snd_of_pair (nondegenerate_pair_add_left h)
  have one : ∀ _ : ℕ, isAdmissibleWeight p 1 := fun _ => isAdmissibleWeight.const 1
  have hCutSum : digitWeightedSum D (n + 1) (fun _ _ => c) (fun ω => L ω + L' ω) =
      c • partitionValue W (fun ω => L ω + L' ω) := by
    rw [show (fun (_ : ℕ) (_ : ℝ) => c) = c • fun _ : ℕ => (1 : ℝ → ℝ≥0) by funext i μ; simp,
      (weighted_digit_sum_add_smul_gram one one c hL).2.1, weighted_digit_sum_one_eq_partition hL]
  have hPairNondeg : Uniform2 fun ω α => ![L, L'] α ω := by
    convert nondegenerate_comp_equiv h (piFinTwoEquiv fun _ => _).symm using 1
    funext ω α; fin_cases α <;> rfl
  let g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (n + 1))) := !![1, 1; 0, 1]
  have hg : IsUnit g := by simp [g, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two_of]
  have hRatioEq : ratio_scalar_descends (g 0) ![L, L'] = fun ω => L ω + L' ω := by funext ω; simp [ratio_scalar_descends, g, Fin.sum_univ_two]
  have l1 : ratio_scalar_descends (g 1) ![L, L'] = L' := by funext ω; simp [ratio_scalar_descends, g, Fin.sum_univ_two]
  have ch := chart2 (D := D) hPairNondeg g hg ![fun _ _ => c, β]
    (Fin.forall_fin_two.2 ⟨fun _ => isAdmissibleWeight.const c, hβ⟩)
    ![c • partitionValue W fun ω => L ω + L' ω, x L']
    (Fin.forall_fin_two.2
      ⟨by simp only [Matrix.cons_val_zero, hRatioEq]; exact (stabilizer_fixed_closed_subcone _).1.smul c _ (partitionElement_fixedByStabilizer hL.1),
        by simp only [Matrix.cons_val_one, l1]; exact hx.perm_apply_eq_of_fixes_torsion (nondegenerate_snd_of_pair h)⟩)
    (Fin.forall_fin_two.2 ⟨by simp only [Matrix.cons_val_zero, hRatioEq, hCutSum]; simp [ControlledApprox, asymptoticDist],
      by simp only [Matrix.cons_val_one, l1]; exact controlled_approx_of_same_point L' (nondegenerate_snd_of_pair h)⟩) hp
  rw [finsetBoxSum_split_pair, finsetBoxSum_split_pair] at ch
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ch
  rw [shiftedPartition, shifted_digit_pair_eq_box_sums, box_comm (x L'), box_comm (coneSum _ fun i => D.digitCone (β i) _)]
  convert ch using 3 <;> funext i <;> congr 1 <;> funext ω <;>
    simp [digitLinearCombination, ratio_scalar_descends, g, Fin.sum_univ_two, slot_compression_zero_one3, slot_compression_zero_zero2]

omit [W.IsDense] in
theorem cancels_on_steps_shifted_digit_pair {Ξ targetElement : W.M.F} (of_equiv2 : Filtration2.IsOpposite Ξ targetElement) {L L' : SampleDomain → ZMod (p ^ n)}
    (h : Uniform2 (pair2 L L'))
    (eval_pairing_cancels : ∀ i < n, ∀ y, Invariant2 (pair2 (slotCompression p i ∘ L) (slotCompression p i ∘ L')) y → Filtration2.CancelsOnSteps Ξ targetElement y) :
    Filtration2.CancelsOnSteps Ξ targetElement (shiftedDigitPair D c β L L') := by
  have cone := (is_fibre_closed_cone_cancels_on_steps W.mass of_equiv2).cone
  have hd : ∀ i < n, Uniform2 (pair2 (slotCompression p i ∘ L) (slotCompression p i ∘ L')) := fun i hi =>
    nondegenerate_pair_iff.2 ⟨(nondegenerate_fst_of_pair h).comp (balanced_digit hi), (nondegenerate_snd_of_pair h).comp (balanced_digit hi),
      (indep_of_nondegenerate_pair h).mono (fun _ _ e => by simp [e]) fun _ _ e => by simp [e]⟩
  rw [shifted_digit_pair_eq_box_sums D c β L L']
  refine cone.box _ (IsBoxCone.coneSum cone fun i hi => ?_) _ (IsBoxCone.coneSum cone fun i hi => ?_) <;>
    rw [Finset.mem_range] at hi
  · exact eval_pairing_cancels i hi _ (Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion (D.eqv _ (hβ i))
      (nondegenerate_snd_of_pair (hd i hi)))
      fun _ _ e => congrArg Prod.snd e)
  · exact eval_pairing_cancels i hi _ (Invariant2.mono (Eqv.perm_apply_eq_of_fixes_torsion (D.eqv _ (isAdmissibleWeight.const c))
      (nondegenerate_snd_of_pair (nondegenerate_pair_add_left (hd i hi))))
      fun _ _ e => congrArg (fun z : ZMod p × ZMod p => z.1 + z.2) e)

omit hβ in
include D in
theorem asymptotic_dist_family_prefix_eq_single {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : Invariant2 (E a) x) (hy : Invariant2 (E a) y) :
    asymptoticDist (familyResidueSum W n E) x y = asymptoticDist (prefixPartitionSum W n (E a)) x y := by
  have hF : Uniform2 fun ω (k : σ × Fin n) => (slotCompression p k.2 ∘ E k.1) ω :=
    hE.comp (uniform_fibers_equiv ((Equiv.arrowCongr (Equiv.refl σ)
      (Equiv.ofBijective _ (digits_bijective n))).trans (Equiv.curry _ _ _).symm))
  obtain ⟨𝒦, flat, mem, hSub, -⟩ := D.flat hF
  have hNondegE := (nondegenerate_family_iff.1 hE).1
  have hPrefixMem : ∀ α, prefixPartitionSum W n (E α) ∈ 𝒦 := fun α => (flat_of_flat_subcone flat).coneSum fun i hi => by
    have hi := Finset.mem_range.1 hi
    rw [← weighted_digit_sum_one_eq_partition (D := D) ((hNondegE α).comp (balanced_reduce hi.le))]
    exact (flat_of_flat_subcone flat).coneSum fun k hk => by
      have hk := Finset.mem_range.1 hk
      rw [show slotCompression p k ∘ reduce2 p i ∘ E α = slotCompression p k ∘ E α from funext fun ω => digit_reduce hk hi.le _]
      exact mem _ (α, ⟨k, hk.trans hi⟩) (isAdmissibleWeight.const 1)
  have fix : ∀ α, Invariant2 (E α) (prefixPartitionSum W n (E α)) := fun α => (eqv_prefix_partition_sum n).perm_apply_eq_of_fixes_torsion (hNondegE α)
  rw [familyResidueSum, ← Finset.insert_erase (Finset.mem_univ a),
    finset_box_sum_insert_of_flat flat (Finset.notMem_erase a _) fun α _ => hPrefixMem α]
  refine asymptotic_dist_add_indep_fixed_polar (indep_coord_complement hE a).symm (hSub _ ((flat_of_flat_subcone flat).coneSum fun α _ => hPrefixMem α)).1
    ((stabilizer_fixed_closed_subcone _).1.coneSum fun β hβ =>
      (fix β).mono fun _ _ e => congrFun e ⟨β, Finset.ne_of_mem_erase hβ⟩) (fix a) hx hy

theorem model_integral_le_pow (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hGammaLe10 : ∀ i μ, β i μ ≤ ϱ) {x : DigitFamily W (n + 1)}
    (hx : Eqv x)
    (controlled_approx_of_same_point : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (n + 1) L) (x L) (digitWeightedSum D (n + 1) β L))
    {E : ℕ → SampleDomain → ZMod (p ^ (n + 1))} (hE : NondegenerateSeq E) :
    norm2 (meet2 W c x (E 0)) ^ 2 +
      asymptoticDist (prefixPartitionSum W (n + 1) (E 0)) (meet2 W c x (E 0))
          (digitWeightedSum D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        norm2 (digitWeightedSum D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have u0 : Uniform2 (E 0) := nondegenerate_fst_of_pair (hE.pair2 zero_ne_one)
  have hy' := hE.tendsto_frobenius_lift_stabilizer_proj (z := shiftedDigitPair D c β) fun g L L' h => smul_weighted_digit_pair D c hβ g L L' h
  rw [stabilizer_proj_shifted_digit_pair D c hβ h0 hGammaLe10 (hE.pair2 zero_ne_one)] at hy'
  refine norm_sq_add_asymptotic_dist_sq_le_of_limit (hE.tendsto_frobenius_lift_shifted_partition hx c) hy' fun N => ?_
  have hU := hE (Fin (N + 2)) Fin.valEmbedding
  obtain ⟨Z, -, ind⟩ := exists_nondegenerate_indep Unit hU.1
  obtain ⟨B, hB, -⟩ := hU.exists_representative_of_blocks ind.symm
  obtain ⟨targetElement, of_equiv2, -, -, -, eval_pairing_cancels⟩ :=
    exists_opposite_family_prefix_sum (W := W) (n := n + 1) (E := fun α : Fin (N + 2) => E α) hU hB
  refine ⟨_, targetElement, of_equiv2, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · exact cancels_on_steps_shifted_digit_pair D c hβ of_equiv2 (hE.pair2 (by omega : 0 ≠ i + 1)) fun j hj y hy => eval_pairing_cancels j hj y
      (hy.mono fun _ _ e => Prod.ext (congrFun e ⟨0, by omega⟩) (congrFun e ⟨i + 1, by omega⟩))
  · have hp2 := hE.pair2 (by omega : 0 ≠ i + 1)
    have hApply := controlled_approx_weighted_digit_pair D c hβ hp hx controlled_approx_of_same_point hp2
    let emb : Fin 2 ↪ Fin (N + 2) := ⟨![⟨0, by omega⟩, ⟨i + 1, by omega⟩], by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]⟩
    have fx : ∀ {z : _ → _ → W.M.F},
        (∀ g : RenamingGroup, g • z (E 0) (E (i + 1)) = z (rename2 g (E 0)) (rename2 g (E (i + 1)))) →
          Invariant2 (fun ω β => E (emb β) ω) (z (E 0) (E (i + 1))) := fun hz g hg => by
      rw [hz g, show rename2 g (E 0) = E 0 from funext fun ω => congrFun (congrFun hg ω) 0,
        show rename2 g (E (i + 1)) = E (i + 1) from funext fun ω => congrFun (congrFun hg ω) 1]
    refine (controlled_approx_iff_subfamily (E := fun α : Fin (N + 2) => E α) hU emb (fx fun g => smul_shifted_pair hx c g _ _ hp2)
      (fx fun g => smul_weighted_digit_pair D c hβ g _ _ hp2)).2 ?_
    convert hApply using 2
    funext β
    fin_cases β <;> rfl
  · exact (asymptotic_dist_family_prefix_eq_single D hU ⟨0, by omega⟩ ((projected_shift_equivariant hx c).perm_apply_eq_of_fixes_torsion u0)
      ((equivariant_polar_weighted_digit_sum fun i => (isAdmissibleWeight.const c).min (hβ i).1).eqv.perm_apply_eq_of_fixes_torsion u0)).ge

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EvalBounds
