/- Reading edition
Defines nondegenerate sequences of random variables and shows averaged equivariant
families converge to stabilizer projections. Builds weighted digit pairs, computes their
projections, proves controlled approximation, and derives an energy inequality for meets.
-/

module

public import P.PrimeCoordinates.W.WeightedDigitVectorSumsPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation

open MetricCone CompleteCATZeroSpace

section Seq

variable {Γ : Type} [Fintype Γ]

def NondegenerateSequence (E : ℕ → SampleDomain → Γ) : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ), Uniform2 fun ω α => E (i α) ω

variable {E : ℕ → SampleDomain → Γ} (hE : NondegenerateSequence E)

include hE

theorem NondegenerateSequence.pair2 {a b : ℕ} (h : a ≠ b) : Uniform2 (pair2 (E a) (E b)) := by
  have inj : Function.Injective ![a, b] := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [eq_comm]
  exact nondegenerate_comp_equiv (hE (Fin 2) ⟨_, inj⟩) (piFinTwoEquiv fun _ => _)

theorem NondegenerateSequence.exists_independent_copies : ∃ g, IndependentCopiesOver (E 0) (fun i => E (i + 1)) g := by
  have conj : ∀ i : ℕ, ∃ g : RenamingGroup, rename2 g (E 0) = E 0 ∧ rename2 g (E 1) = E (i + 1) := fun i => by
    obtain ⟨g, hg⟩ := conj' (hE.pair2 one_ne_zero).1 (hE.pair2 i.succ_ne_zero).1 fun c =>
      ((hE.pair2 one_ne_zero).2 c).trans ((hE.pair2 i.succ_ne_zero).2 c).symm
    exact ⟨g, congrArg (Prod.snd ∘ ·) hg, congrArg (Prod.fst ∘ ·) hg⟩
  choose g hg using conj
  refine ⟨g, ⟨fun i => (hg i).1, fun i => (hg i).2, fun i => ?_⟩⟩
  refine (indep_pair_of_pair_indep (hE (Fin (i + 2)) Fin.valEmbedding) (Fin.last (i + 1))).mono (fun _ _ e => e)
    fun ω ω' e => Prod.ext ?_ (funext fun l => ?_)
  · exact congrFun e ⟨0, fun h => by simp [Fin.ext_iff] at h⟩
  · exact congrFun e ⟨l.succ.castSucc, fun h => by simp [Fin.ext_iff] at h; omega⟩

end Seq

section Helpers5

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

omit [AddCommGroup Γ] in
theorem NondegenerateSequence.tendsto_barycenter_stabilizerProj {E : ℕ → SampleDomain → Γ} (hE : NondegenerateSequence E) {z : (SampleDomain → Γ) → (SampleDomain → Γ) → W.M.F}
    (hz : ∀ (g : RenamingGroup) L L', Uniform2 (PrimeCoordinates.pair2 L L') → g • z L L' = z (rename2 g L) (rename2 g L')) :
    Tendsto (prefixBarycenter fun i => z (E 0) (E (i + 1))) atTop (𝓝 (stabilizerProj (E 0) (z (E 0) (E 1)))) := by
  have fx : ∀ {a b : ℕ}, a ≠ b → Invariant2 (PrimeCoordinates.pair2 (E a) (E b)) (z (E a) (E b)) :=
    fun {a b} hab g hg => by
      rw [hz g _ _ (hE.pair2 hab),
        show rename2 g (E a) = E a from funext fun ω => congrArg Prod.fst (congrFun hg ω),
        show rename2 g (E b) = E b from funext fun ω => congrArg Prod.snd (congrFun hg ω)]
  obtain ⟨g, hg⟩ := hE.exists_independent_copies
  refine ((independent_copy_average_limits hg (fx (a := 0) (b := 1) one_ne_zero.symm)).2).congr fun N => uniformBarycenter_congr fun i _ => ?_
  rw [hz (g i) _ _ (hE.pair2 (by decide : (0 : ℕ) ≠ 1)), hg.keep i, hg.move i]

def boxWithWeightedPartition (c : ℝ≥0) (y : (SampleDomain → Γ) → W.M.F) (L L' : SampleDomain → Γ) : W.M.F :=
  y L' ⊞₂ c • partitionValue W fun ω => L ω + L' ω

theorem shiftedPair_equivariant {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y) (c : ℝ≥0) (g : RenamingGroup) (L L' : SampleDomain → Γ)
    (h : Uniform2 (pair2 L L')) :
    g • boxWithWeightedPartition c y L L' = boxWithWeightedPartition c y (rename2 g L) (rename2 g L') := by
  rw [boxWithWeightedPartition, boxWithWeightedPartition, smul_box2, hy g L' (nondegenerate_pair_iff.1 h).2.1, smul_comm,
    smul_partitionElement g (show Loc fun ω => L ω + L' ω from h.1.comp fun p => p.1 + p.2)]
  rfl

theorem NondegenerateSequence.tendsto_barycenter_shiftedPair {E : ℕ → SampleDomain → Γ} (hE : NondegenerateSequence E) {y : (SampleDomain → Γ) → W.M.F} (hy : Eqv y)
    (c : ℝ≥0) :
    Tendsto (prefixBarycenter fun i => boxWithWeightedPartition c y (E 0) (E (i + 1))) atTop (𝓝 (meet2 W c y (E 0))) := by
  convert hE.tendsto_barycenter_stabilizerProj (z := boxWithWeightedPartition c y) fun g L L' h => shiftedPair_equivariant hy c g L L' h using 2
  exact projected_shift_eq_of_pair hy c (hE.pair2 zero_ne_one)

end Helpers5

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n : ℕ}

theorem slot_compression_zero_zero : slotCompression p 0 (0 : ZMod (p ^ (n + 1))) = 0 := by
  simp [slotCompression]

theorem slot_compression_zero_one2 : slotCompression p 0 (1 : ZMod (p ^ (n + 1))) = 1 := by
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt⟩
  simp [slotCompression, ZMod.val_one]

def weightedDigitPair (D : WeightedSupportSystem W) (c : ℝ≥0) (β : ℕ → ℝ → ℝ≥0) (L L' : SampleDomain → ZMod (p ^ n)) : W.M.F :=
  weightedDigitVector D β (digitsEquiv2 p n ∘ L') ⊞₂ weightedDigitVector D (fun _ _ => c) fun ω => digitsEquiv2 p n (L ω) + digitsEquiv2 p n (L' ω)

variable [W.IsDense] (D : WeightedSupportSystem W) (c : ℝ≥0) {β : ℕ → ℝ → ℝ≥0} (hβ : ∀ i, isAdmissibleWeight p (β i))

omit [W.IsDense] in
theorem nondegenerate_digit_family {L L' : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 L L')) :
    Uniform2 (pair2 (digitsEquiv2 p n ∘ L) (digitsEquiv2 p n ∘ L')) := by
  exact h.comp (uniform_fibers_equiv ((digitsEquiv2 p n).prodCongr (digitsEquiv2 p n)))

omit [W.IsDense] in
theorem weightedDigitVector_digits (β : ℕ → ℝ → ℝ≥0) (L : SampleDomain → ZMod (p ^ n)) :
    weightedDigitVector D β (digitsEquiv2 p n ∘ L) = weighted_digit_sum_mem D n β L := by
  show weighted_digit_sum_mem D n β ((digitsEquiv2 p n).symm ∘ digitsEquiv2 p n ∘ L) = _
  rw [← Function.comp_assoc, Equiv.symm_comp_self]
  rfl

omit [W.IsDense] in
theorem weightedDigitPair_eq_box_sums (β : ℕ → ℝ → ℝ≥0) (L L' : SampleDomain → ZMod (p ^ n)) : weightedDigitPair D c β L L' =
    coneSum (Finset.range n) (fun i => D.digitPartition (β i) (slotCompression p i ∘ L')) ⊞₂
      coneSum (Finset.range n) fun i =>
        D.digitPartition (fun _ => c) fun ω => slotCompression p i (L ω) + slotCompression p i (L' ω) := by
  have e : ∀ (x : ZMod (p ^ n)) (i : Fin n), digitsEquiv2 p n x i = slotCompression p i x := fun x i => by
    simpa using (digit_digitsEquiv_symm i.2 (digitsEquiv2 p n x)).symm
  rw [weightedDigitPair, weightedDigitVector_eq_box_sum D (E := digitsEquiv2 p n ∘ L') (u := fun i => D.digitPartition (β i) (slotCompression p i ∘ L')) fun i =>
      congrArg _ (funext fun ω => e _ i),
    weightedDigitVector_eq_box_sum D (u := fun i => D.digitPartition (fun _ => c) fun ω => slotCompression p i (L ω) + slotCompression p i (L' ω))
      fun i => congrArg _ (funext fun ω => by simp [e])]

include hβ

theorem weightedDigitPair_equivariant (g : RenamingGroup) (L L' : SampleDomain → ZMod (p ^ n)) (h : Uniform2 (pair2 L L')) :
    g • weightedDigitPair D c β L L' = weightedDigitPair D c β (rename2 g L) (rename2 g L') := by
  have u := nondegenerate_digit_family h
  rw [weightedDigitPair, weightedDigitPair, smul_box2]
  congr 1
  · exact (weightedDigitVector_symmetric D hβ).eqv g _ (nondegenerate_snd_of_pair u)
  · exact (weightedDigitVector_symmetric D fun _ => isAdmissibleWeight.const c).eqv g _ (nondegenerate_snd_of_pair (nondegenerate_pair_add_left u))

theorem stabilizerProj_weightedDigitPair {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hGammaLe10 : ∀ i μ, β i μ ≤ ϱ) {L L' : SampleDomain → ZMod (p ^ n)}
    (h : Uniform2 (pair2 L L')) : stabilizerProj L (weightedDigitPair D c β L L') = weighted_digit_sum_mem D n ((fun _ _ => c) ⊓ β) L := by
  rw [stabilizer_proj_eq_of_mutual_dep (Z := L) (Z' := digitsEquiv2 p n ∘ L) (fun _ _ e => (digitsEquiv2 p n).injective e)
    (fun _ _ e => congrArg (digitsEquiv2 p n) e), ← weightedDigitVector_digits]
  exact stabilizerProj_weightedDigitVector_box D hβ (fun _ => isAdmissibleWeight.const c) h0 hGammaLe10 (nondegenerate_digit_family h)

theorem controlledApprox_shiftedPair (hp : 3 ≤ p) {x : LevelFunction W (n + 1)} (hx : Eqv x)
    (controlled_approx_of_same_point : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (n + 1) L) (x L) (weighted_digit_sum_mem D (n + 1) β L))
    {L L' : SampleDomain → ZMod (p ^ (n + 1))} (h : Uniform2 (pair2 L L')) :
    ControlledApprox (familyPrefixPartitionSum W (n + 1) ![L, L']) (boxWithWeightedPartition c x L L') (weightedDigitPair D c β L L') := by
  have hL : Uniform2 fun ω => L ω + L' ω := nondegenerate_snd_of_pair (nondegenerate_pair_add_left h)
  have one : ∀ _ : ℕ, isAdmissibleWeight p 1 := fun _ => isAdmissibleWeight.const 1
  have hCutSum : weighted_digit_sum_mem D (n + 1) (fun _ _ => c) (fun ω => L ω + L' ω) =
      c • partitionValue W (fun ω => L ω + L' ω) := by
    rw [show (fun (_ : ℕ) (_ : ℝ) => c) = c • fun _ : ℕ => (1 : ℝ → ℝ≥0) by funext i μ; simp,
      (weighted_digit_sum_linear_and_gram one one c hL).2.1, weighted_digit_sum_one hL]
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
  rw [boxWithWeightedPartition, weightedDigitPair_eq_box_sums, box_comm (x L'), box_comm (coneSum _ fun i => D.digitPartition (β i) _)]
  convert ch using 3 <;> funext i <;> congr 1 <;> funext ω <;>
    simp [digitLinearCombination, ratio_scalar_descends, g, Fin.sum_univ_two, slot_compression_zero_one2, slot_compression_zero_zero]

omit [W.IsDense] in
theorem cancelsOnSteps_weightedDigitPair {Ξ targetElement : W.M.F} (of_equiv2 : Filtration2.IsOpposite Ξ targetElement) {L L' : SampleDomain → ZMod (p ^ n)}
    (h : Uniform2 (pair2 L L'))
    (eval_pairing_cancels : ∀ i < n, ∀ y, Invariant2 (pair2 (slotCompression p i ∘ L) (slotCompression p i ∘ L')) y → Filtration2.CancelsOnSteps Ξ targetElement y) :
    Filtration2.CancelsOnSteps Ξ targetElement (weightedDigitPair D c β L L') := by
  have cone := (is_fibre_closed_cone_cancels_on_steps W.mass of_equiv2).cone
  have hd : ∀ i < n, Uniform2 (pair2 (slotCompression p i ∘ L) (slotCompression p i ∘ L')) := fun i hi =>
    nondegenerate_pair_iff.2 ⟨(nondegenerate_fst_of_pair h).comp (balanced_digit hi), (nondegenerate_snd_of_pair h).comp (balanced_digit hi),
      (indep_of_nondegenerate_pair h).mono (fun _ _ e => by simp [e]) fun _ _ e => by simp [e]⟩
  rw [weightedDigitPair_eq_box_sums D c β L L']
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
theorem asymptoticDist_family_eq_component {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω)
    (a : σ) {x y : W.M.F} (hx : Invariant2 (E a) x) (hy : Invariant2 (E a) y) :
    asymptoticDist (familyPrefixPartitionSum W n E) x y = asymptoticDist (prefixPartitionSum W n (E a)) x y := by
  have hF : Uniform2 fun ω (k : σ × Fin n) => (slotCompression p k.2 ∘ E k.1) ω :=
    hE.comp (uniform_fibers_equiv ((Equiv.arrowCongr (Equiv.refl σ)
      (Equiv.ofBijective _ (digits_bijective n))).trans (Equiv.curry _ _ _).symm))
  obtain ⟨𝒦, flat, mem, hSub, -⟩ := D.flat hF
  have hNondegE := (nondegenerate_family_iff.1 hE).1
  have hPrefixMem : ∀ α, prefixPartitionSum W n (E α) ∈ 𝒦 := fun α => (subcone_of_flatSubcone flat).coneSum fun i hi => by
    have hi := Finset.mem_range.1 hi
    rw [← weighted_digit_sum_one (D := D) ((hNondegE α).comp (balanced_reduce hi.le))]
    exact (subcone_of_flatSubcone flat).coneSum fun k hk => by
      have hk := Finset.mem_range.1 hk
      rw [show slotCompression p k ∘ reduce2 p i ∘ E α = slotCompression p k ∘ E α from funext fun ω => digit_reduce hk hi.le _]
      exact mem _ (α, ⟨k, hk.trans hi⟩) (isAdmissibleWeight.const 1)
  have fix : ∀ α, Invariant2 (E α) (prefixPartitionSum W n (E α)) := fun α => (prefix_partition_sum_equivariant n).perm_apply_eq_of_fixes_torsion (hNondegE α)
  rw [familyPrefixPartitionSum, ← Finset.insert_erase (Finset.mem_univ a),
    finset_box_sum_insert_of_flat flat (Finset.notMem_erase a _) fun α _ => hPrefixMem α]
  refine controlled_dist_add_independent (indep_pair_of_pair_indep hE a).symm (hSub _ ((subcone_of_flatSubcone flat).coneSum fun α _ => hPrefixMem α)).1
    ((stabilizer_fixed_closed_subcone _).1.coneSum fun β hβ =>
      (fix β).mono fun _ _ e => congrFun e ⟨β, Finset.ne_of_mem_erase hβ⟩) (fix a) hx hy

theorem model_integral_le_pow (hp : 3 ≤ p) {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hGammaLe10 : ∀ i μ, β i μ ≤ ϱ) {x : LevelFunction W (n + 1)}
    (hx : Eqv x)
    (controlled_approx_of_same_point : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (n + 1) L) (x L) (weighted_digit_sum_mem D (n + 1) β L))
    {E : ℕ → SampleDomain → ZMod (p ^ (n + 1))} (hE : NondegenerateSequence E) :
    norm2 (meet2 W c x (E 0)) ^ 2 +
      asymptoticDist (prefixPartitionSum W (n + 1) (E 0)) (meet2 W c x (E 0))
          (weighted_digit_sum_mem D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 ≤
        norm2 (weighted_digit_sum_mem D (n + 1) ((fun _ _ => c) ⊓ β) (E 0)) ^ 2 := by
  have u0 : Uniform2 (E 0) := nondegenerate_fst_of_pair (hE.pair2 zero_ne_one)
  have hy' := hE.tendsto_barycenter_stabilizerProj (z := weightedDigitPair D c β) fun g L L' h => weightedDigitPair_equivariant D c hβ g L L' h
  rw [stabilizerProj_weightedDigitPair D c hβ h0 hGammaLe10 (hE.pair2 zero_ne_one)] at hy'
  refine norm_sq_add_asymptoticDist_sq_le (hE.tendsto_barycenter_shiftedPair hx c) hy' fun N => ?_
  have hU := hE (Fin (N + 2)) Fin.valEmbedding
  obtain ⟨Z, -, ind⟩ := exists_nondegenerate_indep Unit hU.1
  obtain ⟨B, hB, -⟩ := hU.exists_representative_of_blocks ind.symm
  obtain ⟨targetElement, of_equiv2, -, -, -, eval_pairing_cancels⟩ :=
    exists_digitSum_opposite (W := W) (n := n + 1) (E := fun α : Fin (N + 2) => E α) hU hB
  refine ⟨_, targetElement, of_equiv2, fun i hi => ⟨?_, ?_⟩, ?_⟩
  · exact cancelsOnSteps_weightedDigitPair D c hβ of_equiv2 (hE.pair2 (by omega : 0 ≠ i + 1)) fun j hj y hy => eval_pairing_cancels j hj y
      (hy.mono fun _ _ e => Prod.ext (congrFun e ⟨0, by omega⟩) (congrFun e ⟨i + 1, by omega⟩))
  · have hp2 := hE.pair2 (by omega : 0 ≠ i + 1)
    have hApply := controlledApprox_shiftedPair D c hβ hp hx controlled_approx_of_same_point hp2
    let emb : Fin 2 ↪ Fin (N + 2) := ⟨![⟨0, by omega⟩, ⟨i + 1, by omega⟩], by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]⟩
    have fx : ∀ {z : _ → _ → W.M.F},
        (∀ g : RenamingGroup, g • z (E 0) (E (i + 1)) = z (rename2 g (E 0)) (rename2 g (E (i + 1)))) →
          Invariant2 (fun ω β => E (emb β) ω) (z (E 0) (E (i + 1))) := fun hz g hg => by
      rw [hz g, show rename2 g (E 0) = E 0 from funext fun ω => congrFun (congrFun hg ω) 0,
        show rename2 g (E (i + 1)) = E (i + 1) from funext fun ω => congrFun (congrFun hg ω) 1]
    refine (controlledApprox_subfamily_iff (E := fun α : Fin (N + 2) => E α) hU emb (fx fun g => shiftedPair_equivariant hx c g _ _ hp2)
      (fx fun g => weightedDigitPair_equivariant D c hβ g _ _ hp2)).2 ?_
    convert hApply using 2
    funext β
    fin_cases β <;> rfl
  · exact (asymptoticDist_family_eq_component D hU ⟨0, by omega⟩ ((projected_shift_equivariant hx c).perm_apply_eq_of_fixes_torsion u0)
      ((weighted_digit_sum_symmetric fun i => (isAdmissibleWeight.const c).min (hβ i).1).eqv.perm_apply_eq_of_fixes_torsion u0)).ge

end AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation
