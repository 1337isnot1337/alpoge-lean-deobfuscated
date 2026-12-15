/- Reading edition
Builds the digit equivalence between ℤ/pⁿ and (ℤ/p)ⁿ, proves nondegeneracy is preserved by
digitwise linear combinations, and establishes invariance, additivity and splitting
identities for weighted digit sums inside flat cones.
-/

module

public import P.PrimeCoordinates.G.GeneralPositionDigitPartitions

public import P.AuxiliaryBounds.M.MatrixInvariantFamilySumApproximations

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions.FlatSubcone
export _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitions.FlatSubcone (box_box_comm)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions.FlatSubcone
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
export _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitions (ThetaSplitting finsetBoxSum_box finsetBoxSum_congr finsetBoxSum_eq_single finsetBoxSum_eq_zero determined_comp)
export _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitions (fst_factors_through_pair snd_factors_through_pair nondegenerate_comp_bijective)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (balanced_digit digits_bijective indicator2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.DigitPartitions

open MetricCone CompleteCATZeroSpace

section Prod

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def vectorTimesRow (x : (SampleDomain → Γ) → W.M.F) (y : (SampleDomain → Δ) → W.M.F) (e : SampleDomain → Γ × Δ) : W.M.F :=
  x (Prod.fst ∘ e) ⊞₂ y (Prod.snd ∘ e)

theorem nondegenerate_prod_components_indep {e : SampleDomain → Γ × Δ} (he : Uniform2 e) :
    Uniform2 (Prod.fst ∘ e) ∧ Uniform2 (Prod.snd ∘ e) ∧ Indep (Prod.fst ∘ e) (Prod.snd ∘ e) :=
  nondegenerate_pair_iff.1 he

variable [W.IsDense]

theorem inFixedPolar_box_equivariant {x : (SampleDomain → Γ) → W.M.F} {y : (SampleDomain → Δ) → W.M.F} (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y)
    {e : SampleDomain → Γ} {e' : SampleDomain → Δ} (he : Uniform2 (pair2 e e')) : InFixedPolar (x e ⊞₂ y e') :=
  let ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 he
  (invariantPart_and_polar_box_of_indep ind (hx.outputNode e u) (hx.eqv.perm_apply_eq_of_fixes_torsion u) (hy.eqv.perm_apply_eq_of_fixes_torsion u')).2 (hy.outputNode e' u')

omit [W.IsDense] in
theorem fixedByStabilizer_pair_box {x : (SampleDomain → Γ) → W.M.F} {y : (SampleDomain → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {e : SampleDomain → Γ} {e' : SampleDomain → Δ} (he : Uniform2 (pair2 e e')) :
    Invariant2 (pair2 e e') (x e ⊞₂ y e') := fun g hg => by
  rw [smul_box2, hx.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 he).1 g (congrArg (Prod.fst ∘ ·) hg),
    hy.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 he).2.1 g (congrArg (Prod.snd ∘ ·) hg)]

theorem equivariantPolarFamily_vectorTimesRow {x : (SampleDomain → Γ) → W.M.F} {y : (SampleDomain → Δ) → W.M.F} (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) :
    EquivariantPolarFamily (vectorTimesRow x y) :=
  ⟨fun g E hE => by
    rw [vectorTimesRow, vectorTimesRow, smul_box2, hx.eqv g _ (nondegenerate_prod_components_indep hE).1, hy.eqv g _ (nondegenerate_prod_components_indep hE).2.1]; rfl,
    fun E hE => inFixedPolar_box_equivariant hx hy hE⟩

omit [W.IsDense] in
theorem equivariantPolarFamily_smul {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) (c : ℝ≥0) : EquivariantPolarFamily fun e => c • x e :=
  ⟨fun g E hE => by rw [smul_comm, hx.eqv g E hE], fun E hE => (hx.outputNode E hE).smul c⟩

variable [AddCommGroup Γ] [AddCommGroup Δ]

private theorem nondegenerate_pair_add_left2 {Γ : Type} [Fintype Γ] [AddCommGroup Γ] {E E' : SampleDomain → Γ}
    (h : Uniform2 (pair2 E E')) : Uniform2 (pair2 (fun ω => E ω + E' ω) E') :=
  nondegenerate_comp_bijective h (Equiv.bijective ⟨fun x : Γ × Γ => (x.1 + x.2, x.2), fun x => (x.1 - x.2, x.2),
    fun x => by simp, fun x => by simp⟩)

theorem vectorTimesRow_mono {x x' : (SampleDomain → Γ) → W.M.F} {y y' : (SampleDomain → Δ) → W.M.F} (hx : EquivariantPolarFamily x)
    (hx' : EquivariantPolarFamily x') (hy : Eqv y) (hy' : Eqv y') (h : Le x x') (h' : Le y y') :
    Le (vectorTimesRow x y) (vectorTimesRow x' y') := by
  intro E E' hE
  have all : Uniform2 (pair2 (pair2 (Prod.fst ∘ E) (Prod.fst ∘ E'))
      (pair2 (Prod.snd ∘ E) (Prod.snd ∘ E'))) :=
    hE.comp (uniform_fibers_equiv (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 all
  have prod := fun {a : SampleDomain → Γ} {c : SampleDomain → Δ} (ha : Uniform2 (pair2 a (Prod.fst ∘ E')))
      (hc : Uniform2 (pair2 c (Prod.snd ∘ E'))) (fa : determinedBy a (pair2 (Prod.fst ∘ E) (Prod.fst ∘ E')))
      (hDetermined13 : determinedBy c (pair2 (Prod.snd ∘ E) (Prod.snd ∘ E'))) =>
    (indep_product_formulas ind (hx.outputNode _ (nondegenerate_pair_iff.1 ha).1) (hx'.outputNode _ (nondegenerate_pair_iff.1 u).2.1)
      (inFixedPolar_box_equivariant hx hx' ha) ((hx.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 ha).1).mono fa)
      ((hx'.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 u).2.1).mono (snd_factors_through_pair _ _))
      ((hy.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 hc).1).mono hDetermined13)
      ((hy'.perm_apply_eq_of_fixes_torsion (nondegenerate_pair_iff.1 u').2.1).mono (snd_factors_through_pair _ _))).2.2
  have l := prod (nondegenerate_pair_add_left2 u) (nondegenerate_pair_add_left2 u')
    (determined_comp _ fun c : Γ × Γ => c.1 + c.2) (determined_comp _ fun c : Δ × Δ => c.1 + c.2)
  have r := prod u u' (fst_factors_through_pair _ _) (fst_factors_through_pair _ _)
  simp only [vectorTimesRow] at l r ⊢
  exact l.trans ((congrArg₂ _ (h _ _ u) (h' _ _ u')).trans r.symm)

theorem ThetaSplitting.vectorTimesRow {θ : ℝ≥0} {M P : (SampleDomain → Γ) → W.M.F} {M' P' : (SampleDomain → Δ) → W.M.F}
    (h : ThetaSplitting θ M P) (h' : ThetaSplitting θ M' P') : ThetaSplitting θ (vectorTimesRow M M') (vectorTimesRow P P') := by
  have hFixedPair : ∀ e : SampleDomain → Γ × Δ, Uniform2 e →
      DigitPartitions.vectorTimesRow (fun e => θ • partitionValue W e) (fun e => θ • partitionValue W e) e = θ • partitionValue W e :=
    fun e he => by
    rw [DigitPartitions.vectorTimesRow, ← smul_box, ← (partitionElement_pair_of_indep (nondegenerate_prod_components_indep he).2.2).1]; rfl
  refine ⟨equivariantPolarFamily_vectorTimesRow h.polarM h'.polarM, equivariantPolarFamily_vectorTimesRow h.goodPrimeCount h'.goodPrimeCount, fun e he => ?_, fun E E' hE => ?_,
    fun e he => ?_⟩
  · obtain ⟨u, u', ind⟩ := nondegenerate_prod_components_indep he
    rw [← hFixedPair e he, DigitPartitions.vectorTimesRow, DigitPartitions.vectorTimesRow, DigitPartitions.vectorTimesRow, (indep_product_formulas ind (h.goodPrimeCount.outputNode _ u)
      (h.polarM.outputNode _ u) (h.sum _ u ▸ (polar_partitionElement u.1).smul θ) (h.goodPrimeCount.eqv.perm_apply_eq_of_fixes_torsion u) (h.polarM.eqv.perm_apply_eq_of_fixes_torsion u)
      (h'.goodPrimeCount.eqv.perm_apply_eq_of_fixes_torsion u') (h'.polarM.eqv.perm_apply_eq_of_fixes_torsion u')).2.2, h.sum _ u, h'.sum _ u']
  · have u' := (nondegenerate_pair_iff.1 hE).2.1
    show _ ⊞₂ θ • partitionValue W E' = _ ⊞₂ θ • partitionValue W E'
    rw [← hFixedPair _ u', vectorTimesRow_mono h.polarM (equivariantPolarFamily_smul partition_equivariant_polar θ) h'.polarM.eqv (equivariantPolarFamily_smul partition_equivariant_polar θ).eqv h.le h'.le
      E E' hE, hFixedPair _ u']
  · simp only [DigitPartitions.vectorTimesRow]; rw [← h.neg _ (nondegenerate_prod_components_indep he).1, ← h'.neg _ (nondegenerate_prod_components_indep he).2.1]; rfl

end Prod

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n : ℕ}

def digitsEquiv (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (digits_bijective n)

def digitLinearCombination2 (c c' : ZMod p) (L L' : SampleDomain → ZMod (p ^ n)) : SampleDomain → ZMod (p ^ n) := fun ω =>
  (digitsEquiv p n).symm (c • digitsEquiv p n (L ω) + c' • digitsEquiv p n (L' ω))

theorem slotCompression_digitsEquiv_symm (v : Fin n → ZMod p) {i : ℕ} (hi : i < n) :
    slotCompression p i ((digitsEquiv p n).symm v) = v ⟨i, hi⟩ :=
  congrFun ((digitsEquiv p n).apply_symm_apply v) ⟨i, hi⟩

theorem slotCompression_digitLinearCombination (c c' : ZMod p) (L L' : SampleDomain → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    slotCompression p i ∘ digitLinearCombination2 c c' L L' = fun ω => c * slotCompression p i (L ω) + c' * slotCompression p i (L' ω) := funext fun ω => by
  simp only [Function.comp_apply, digitLinearCombination2, slotCompression_digitsEquiv_symm _ hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; rfl

theorem nondegenerate_pair_digitLinearCombination {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) {L L' : SampleDomain → ZMod (p ^ n)}
    (h : Uniform2 (pair2 L L')) : Uniform2 (pair2 (digitLinearCombination2 c c' L L') L') := by
  refine nondegenerate_comp_bijective (f := fun x => ((digitsEquiv p n).symm (c • digitsEquiv p n x.1 + c' • digitsEquiv p n x.2), x.2))
    h (Finite.injective_iff_bijective.1 ?_)
  rintro ⟨a, b⟩ ⟨a', b'⟩ e
  obtain ⟨e, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e
  exact Prod.ext ((digitsEquiv p n).injective (smul_right_injective _ hc
    (add_right_cancel ((digitsEquiv p n).symm.injective e)))) rfl

theorem nondegenerate_pair_swap {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {e : SampleDomain → Γ} {e' : SampleDomain → Δ}
    (h : Uniform2 (pair2 e e')) : Uniform2 (pair2 e' e) :=
  let ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 h
  nondegenerate_pair_iff.2 ⟨u', u, ind.symm⟩

theorem nondegenerate_slot_pair {L L' : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 L L')) {i : ℕ} (hi : i < n) :
    Uniform2 (pair2 (slotCompression p i ∘ L) (slotCompression p i ∘ L')) :=
  let ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 h
  nondegenerate_pair_iff.2 ⟨u.comp (balanced_digit hi), u'.comp (balanced_digit hi),
    ind.mono (determined_comp _ _) (determined_comp _ _)⟩

theorem nondegenerate_fin_two_of_pair {Γ : Type} [Fintype Γ] {e e' : SampleDomain → Γ} (h : Uniform2 (pair2 e e')) :
    Uniform2 fun ω (α : Fin 2) => ![e, e'] α ω := by
  have e₀ : (fun ω (α : Fin 2) => ![e, e'] α ω) = (piFinTwoEquiv fun _ => Γ).symm ∘ pair2 e e' :=
    funext fun ω => funext fun α => by fin_cases α <;> rfl
  exact e₀ ▸ nondegenerate_comp_bijective h (Equiv.bijective _)

variable [W.IsDense] (D : WeightedSupportData W) {γ γ' δ δ' : ℕ → ℝ → ℝ≥0}
  {L L' : SampleDomain → ZMod (p ^ n)}

private theorem exists_flatSubcone_weightedSupport_pair (D : WeightedSupportData W) {L L' : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 L L')) :
    ∃ K : Set W.M.F, FlatSubcone K ∧ (∀ γ, isAdmissibleWeight p γ → ∀ i < n,
      D.digitCone γ (slotCompression p i ∘ L) ∈ K ∧ D.digitCone γ (slotCompression p i ∘ L') ∈ K) ∧ ∀ x ∈ K, InFixedPolar x := by
  obtain ⟨K, flat, mem, outputNode, -⟩ := D.flat (E := fun (α : Fin n ⊕ Fin n) ω =>
    Sum.elim (fun i : Fin n => slotCompression p i (L ω)) (fun i : Fin n => slotCompression p i (L' ω)) α) (nondegenerate_comp_bijective h
      (((digitsEquiv p n).prodCongr (digitsEquiv p n)).trans (Equiv.sumArrowEquivProdArrow _ _ _).symm).bijective)
  exact ⟨K, flat, fun γ hγ i hi => ⟨mem γ (.inl ⟨i, hi⟩) hγ, mem γ (.inr ⟨i, hi⟩) hγ⟩,
    fun x hx => (outputNode x hx).1⟩

theorem weightedSupport_shear_invariant {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) {e e' : SampleDomain → ZMod p} (he : Uniform2 (pair2 e e'))
    {c : ZMod p} (hc : c ≠ 0) (c' : ZMod p) :
    D.digitCone γ (fun ω => c * e ω + c' * e' ω) ⊞₂ D.digitCone γ' e' = D.digitCone γ e ⊞₂ D.digitCone γ' e' := by
  obtain ⟨u, u', -⟩ := nondegenerate_pair_iff.1 he
  rcases eq_or_ne c' 0 with rfl | hc'
  · simpa only [zero_mul, add_zero] using congrArg (· ⊞₂ D.digitCone γ' e') (D.scaleParameter hγ u hc)
  have := D.le hγ hγ' h _ _ (nondegenerate_comp_bijective (f := fun x : ZMod p × ZMod p => (c * x.1, c' * x.2)) he
    (Finite.injective_iff_bijective.1 fun a b e => Prod.ext (mul_left_cancel₀ hc
      (congrArg Prod.fst e)) (mul_left_cancel₀ hc' (congrArg Prod.snd e))))
  rwa [D.scaleParameter hγ' u' hc', D.scaleParameter hγ u hc] at this

theorem digitWeightedSum_box_pair (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hγ' : ∀ i, isAdmissibleWeight p (γ' i))
    (h : Uniform2 (pair2 L L')) : digitWeightedSum D n γ L ⊞₂ digitWeightedSum D n γ' L' = coneSum (Finset.range n)
      fun i => D.digitCone (γ i) (slotCompression p i ∘ L) ⊞₂ D.digitCone (γ' i) (slotCompression p i ∘ L') := by
  obtain ⟨K, flat, mem, -⟩ := exists_flatSubcone_weightedSupport_pair D h
  exact finsetBoxSum_box flat (fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1)
    fun i hi => (mem _ (hγ' i) i (Finset.mem_range.1 hi)).2

theorem digitWeightedSum_shear_invariant (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hγ' : ∀ i, isAdmissibleWeight p (γ' i))
    (hle : ∀ i, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ ≤ γ' i μ) (h : Uniform2 (pair2 L L')) {c : ZMod p}
    (hc : c ≠ 0) (c' : ZMod p) :
    digitWeightedSum D n γ (digitLinearCombination2 c c' L L') ⊞₂ digitWeightedSum D n γ' L' = digitWeightedSum D n γ L ⊞₂ digitWeightedSum D n γ' L' := by
  rw [digitWeightedSum_box_pair D hγ hγ' (nondegenerate_pair_digitLinearCombination hc c' h), digitWeightedSum_box_pair D hγ hγ' h]
  refine finsetBoxSum_congr fun i hi => ?_
  rw [slotCompression_digitLinearCombination c c' L L' (Finset.mem_range.1 hi)]
  exact weightedSupport_shear_invariant D (hγ i) (hγ' i) (hle i) (nondegenerate_slot_pair h (Finset.mem_range.1 hi)) hc c'

theorem weighted_digit_sum_congr (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hγ' : ∀ i, isAdmissibleWeight p (γ' i))
    (h : ∀ i < n, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ i μ = γ' i μ) (hL : Uniform2 L) :
    digitWeightedSum D n γ L = digitWeightedSum D n γ' L :=
  finsetBoxSum_congr fun i hi => D.congr (hγ i) (hγ' i) (hL.comp (balanced_digit (Finset.mem_range.1 hi)))
    (by filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from D.measure_finite_support_and_mass.2.1] with μ hμ
        exact h i (Finset.mem_range.1 hi) μ hμ)

theorem digitWeightedSum_single_level {m : ℕ} (hm : m < n) (a : ℝ → ℝ≥0) (hL : Uniform2 L) :
    digitWeightedSum D n (fun i => if i = m then a else 0) L = D.digitCone a (slotCompression p m ∘ L) := by
  unfold digitWeightedSum
  rw [finsetBoxSum_eq_single (Finset.mem_range.2 hm) fun i hi hiCond => ?_]
  · exact congrArg (D.digitCone · _) (by simp)
  · simpa only [hiCond, ↓reduceIte] using D.topPath (hL.comp (balanced_digit (Finset.mem_range.1 hi)))

theorem weighted_digit_sum_zero (hL : Uniform2 L) : digitWeightedSum D n 0 L = 0 :=
  finsetBoxSum_eq_zero fun i hi => D.topPath (hL.comp (balanced_digit (Finset.mem_range.1 hi)))

theorem digitWeightedSum_const (θ : ℝ≥0) (hL : Uniform2 L) : digitWeightedSum D n (fun _ _ => θ) L = θ • partitionValue W L := by
  have e : (fun (_ : ℕ) (_ : ℝ) => θ) = θ • fun _ => (1 : ℝ → ℝ≥0) := by funext _ _; simp
  rw [e, (weighted_digit_sum_add_smul_gram (D := D) (γ := fun _ => (1 : ℝ → ℝ≥0)) (γ' := fun _ => (1 : ℝ → ℝ≥0))
    (fun _ => .const 1) (fun _ => .const 1) θ hL).2.1, weighted_digit_sum_one_eq_partition hL]

theorem digitWeightedSum_add_weights_box (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hγ' : ∀ i, isAdmissibleWeight p (γ' i)) (hδ : ∀ i, isAdmissibleWeight p (δ i))
    (hDeltaNonneg10 : ∀ i, isAdmissibleWeight p (δ' i)) (h : Uniform2 (pair2 L L')) :
    digitWeightedSum D n (γ + δ) L ⊞₂ digitWeightedSum D n (γ' + δ') L' =
      (digitWeightedSum D n γ L ⊞₂ digitWeightedSum D n γ' L') ⊞₂ (digitWeightedSum D n δ L ⊞₂ digitWeightedSum D n δ' L') ∧
    pairing2 (digitWeightedSum D n γ L ⊞₂ digitWeightedSum D n γ' L') (digitWeightedSum D n δ L ⊞₂ digitWeightedSum D n δ' L') =
      pairing2 (digitWeightedSum D n γ L) (digitWeightedSum D n δ L) + pairing2 (digitWeightedSum D n γ' L') (digitWeightedSum D n δ' L') := by
  obtain ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 h
  obtain ⟨K, flat, mem, -⟩ := exists_flatSubcone_weightedSupport_pair D h
  have cone : IsBoxCone K := ⟨flat.zero, flat.smul, flat.box⟩
  have hDigitSumMem : ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, isAdmissibleWeight p (γ i)) → digitWeightedSum D n γ L ∈ K ∧ digitWeightedSum D n γ L' ∈ K :=
    fun γ hγ => ⟨cone.coneSum fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).1,
      cone.coneSum fun i hi => (mem _ (hγ i) i (Finset.mem_range.1 hi)).2⟩
  have ha := (hDigitSumMem γ hγ).1
  have hb := (hDigitSumMem δ hδ).1
  have hc := (hDigitSumMem γ' hγ').2
  have hd := (hDigitSumMem δ' hDeltaNonneg10).2
  rw [(weighted_digit_sum_add_smul_gram hγ hδ 1 u).1, (weighted_digit_sum_add_smul_gram hγ' hDeltaNonneg10 1 u').1]
  refine ⟨FlatSubcone.box_box_comm flat ha hb hc hd, ?_⟩
  rw [flat.add _ hb _ hd _ (flat.box _ ha _ hc), inner_comm _ (digitWeightedSum D n δ L),
    inner_comm _ (digitWeightedSum D n δ' L'), flat.add _ ha _ hc _ hb, flat.add _ ha _ hc _ hd,
    gram_eq_zero_of_indep ind ((equivariant_polar_weighted_digit_sum hδ).outputNode _ u) ((equivariant_polar_weighted_digit_sum hδ).eqv.perm_apply_eq_of_fixes_torsion u) ((equivariant_polar_weighted_digit_sum hγ').eqv.perm_apply_eq_of_fixes_torsion u'),
    gram_eq_zero_of_indep ind.symm ((equivariant_polar_weighted_digit_sum hDeltaNonneg10).outputNode _ u') ((equivariant_polar_weighted_digit_sum hDeltaNonneg10).eqv.perm_apply_eq_of_fixes_torsion u')
      ((equivariant_polar_weighted_digit_sum hγ).eqv.perm_apply_eq_of_fixes_torsion u), inner_comm (digitWeightedSum D n δ L), inner_comm (digitWeightedSum D n δ' L')]
  ring

def digitWeightContribution2 (D : WeightedSupportData W) (γ : ℕ → ℝ → ℝ≥0) (e : SampleDomain → Fin n → ZMod p) : W.M.F :=
  digitWeightedSum D n γ ((digitsEquiv p n).symm ∘ e)

theorem equivariantPolarFamily_digitVectorSum (hγ : ∀ i, isAdmissibleWeight p (γ i)) : EquivariantPolarFamily (digitWeightContribution2 (n := n) D γ) :=
  ⟨(equivariant_polar_weighted_digit_sum (D := D) hγ).eqv.comp (uniform_fibers_equiv (digitsEquiv p n).symm),
    fun E hE => (equivariant_polar_weighted_digit_sum (D := D) hγ).outputNode _ (hE.comp (uniform_fibers_equiv (digitsEquiv p n).symm))⟩

theorem thetaSplitting_digitVectorSum (hγ : ∀ i, isAdmissibleWeight p (γ i)) (θ : ℝ≥0) :
    ThetaSplitting θ (digitWeightContribution2 (n := n) D (γ ⊓ fun _ _ => θ)) (digitWeightContribution2 D ((fun _ _ => θ) - γ)) := by
  have hM : ∀ i, isAdmissibleWeight p ((γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) i) := fun i =>
    (hγ i).min measurable_const
  have hP : ∀ i, isAdmissibleWeight p (((fun (_ : ℕ) (_ : ℝ) => θ) - γ) i) := fun i =>
    (isAdmissibleWeight.const θ).sub2 (hγ i).1
  have hFixedPair : ∀ e : SampleDomain → Fin n → ZMod p, partitionValue W e = partitionValue W ((digitsEquiv p n).symm ∘ e) := fun e =>
    partitionElement_eq_of_refines (fun a b h => (digitsEquiv p n).symm.injective h) (determined_comp _ _)
  have hEquivNondeg : ∀ {e : SampleDomain → Fin n → ZMod p}, Uniform2 e → Uniform2 ((digitsEquiv p n).symm ∘ e) := fun he =>
    nondegenerate_comp_bijective he (digitsEquiv p n).symm.bijective
  refine ⟨equivariantPolarFamily_digitVectorSum D hM, equivariantPolarFamily_digitVectorSum D hP, fun e he => ?_, fun E E' hE => ?_, fun e he => ?_⟩
  · rw [digitWeightContribution2, digitWeightContribution2, ← (weighted_digit_sum_add_smul_gram hP hM 1 (hEquivNondeg he)).1, hFixedPair, show ((fun (_ : ℕ) (_ : ℝ) => θ) - γ) +
      (γ ⊓ fun (_ : ℕ) (_ : ℝ) => θ) = fun (_ : ℕ) (_ : ℝ) => θ from
      funext fun i => funext fun μ => by simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply,
        min_comm, tsub_add_min], digitWeightedSum_const D θ (hEquivNondeg he)]
  · have hL : Uniform2 (pair2 ((digitsEquiv p n).symm ∘ E) ((digitsEquiv p n).symm ∘ E')) :=
      hE.comp (uniform_fibers_equiv ((digitsEquiv p n).symm.prodCongr (digitsEquiv p n).symm))
    simp only [digitWeightContribution2]
    rw [show (digitsEquiv p n).symm ∘ (fun ω => E ω + E' ω) =
        digitLinearCombination2 1 1 ((digitsEquiv p n).symm ∘ E) ((digitsEquiv p n).symm ∘ E') from funext fun ω => by simp [digitLinearCombination2],
      hFixedPair, ← digitWeightedSum_const D θ (nondegenerate_pair_iff.1 hL).2.1]
    exact digitWeightedSum_shear_invariant D hM (fun _ => isAdmissibleWeight.const θ) (fun i μ _ => inf_le_right) hL one_ne_zero 1
  · refine finsetBoxSum_congr fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    rw [show slotCompression p i ∘ (digitsEquiv p n).symm ∘ (fun ω => -e ω) =
      fun ω => (-1 : ZMod p) * (slotCompression p i ∘ (digitsEquiv p n).symm ∘ e) ω from funext fun ω => by
        simp [slotCompression_digitsEquiv_symm _ hi]]
    exact D.scaleParameter (hM i) ((hEquivNondeg he).comp (balanced_digit hi)) (neg_ne_zero.2 one_ne_zero)

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.DigitPartitions
