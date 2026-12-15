/- Reading edition
Identifies ZMod pⁿ with digit vectors and defines weighted digit vector sums. Proves
membership in a flat subcone, equivariance, negation invariance, additivity and
monotonicity in weights, and a stabilizer projection formula with infimum weights.
-/

module

public import P.PrimeCoordinates.C.ComplementaryFamilyProjectionPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {n : ℕ}

def digitsEquiv2 (p n : ℕ) [Fact p.Prime] : ZMod (p ^ n) ≃ (Fin n → ZMod p) :=
  Equiv.ofBijective _ (digits_bijective n)

theorem digit_digitsEquiv_symm {i : ℕ} (hi : i < n) (v : Fin n → ZMod p) :
    slotCompression p i ((digitsEquiv2 p n).symm v) = v ⟨i, hi⟩ := by
  simpa [digitsEquiv2] using
    congrFun (Equiv.ofBijective_apply_symm_apply _ (digits_bijective (p := p) n) v) ⟨i, hi⟩

private theorem weightedSupport_digit_symm_comp (D : WeightedSupportSystem W) (γ : ℕ → ℝ → ℝ≥0) (E : SampleDomain → Fin n → ZMod p) {i : ℕ}
    (hi : i < n) :
    D.digitPartition (γ i) (slotCompression p i ∘ (digitsEquiv2 p n).symm ∘ E) = D.digitPartition (γ i) fun ω => E ω ⟨i, hi⟩ :=
  congrArg _ (funext fun _ => digit_digitsEquiv_symm hi _)

def weightedDigitVector (D : WeightedSupportSystem W) (γ : ℕ → ℝ → ℝ≥0) (E : SampleDomain → Fin n → ZMod p) : W.M.F :=
  weighted_digit_sum_mem D n γ ((digitsEquiv2 p n).symm ∘ E)

variable [W.IsDense] (D : WeightedSupportSystem W) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i))
  (hγ' : ∀ i, isAdmissibleWeight p (γ' i)) {E E' : SampleDomain → Fin n → ZMod p}

omit [W.IsDense] in
theorem weightedDigitVector_eq_box_sum {E : SampleDomain → Fin n → ZMod p} {u : ℕ → W.M.F}
    (h : ∀ i : Fin n, D.digitPartition (γ i) (fun ω => E ω i) = u i) :
    weightedDigitVector D γ E = coneSum (Finset.range n) u :=
  finsetBoxSum_congr fun i hi => (weightedSupport_digit_symm_comp D γ E (Finset.mem_range.1 hi)).trans (h ⟨i, _⟩)

theorem weightedDigitVector_one (hE : Uniform2 E) : weightedDigitVector D (fun _ => 1) E = partitionValue W E := by
  rw [weightedDigitVector, weighted_digit_sum_one (D := D) (hE.comp (uniform_fibers_equiv _))]
  unfold partitionValue; congr 2; ext a b; exact (digitsEquiv2 p n).symm.injective.eq_iff

theorem exists_flatSubcone_weightedDigits (hE : Uniform2 E) : ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧
    ∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, isAdmissibleWeight p (γ i)) → weightedDigitVector D γ E ∈ 𝒦 := by
  obtain ⟨𝒦, hCone5, mem, -, -⟩ := D.flat (E := fun (α : Fin n) ω => E ω α) hE
  exact ⟨𝒦, hCone5, fun γ hγ => (subcone_of_flatSubcone hCone5).coneSum fun i hi =>
    (weightedSupport_digit_symm_comp D γ E (Finset.mem_range.1 hi)).symm ▸ mem _ _ (hγ i)⟩

include hγ

theorem weightedDigitVector_symmetric : EquivariantPolarFamily (weightedDigitVector (n := n) D γ) := by
  have h := weighted_digit_sum_symmetric (D := D) (j := n) hγ
  exact ⟨h.eqv.comp (uniform_fibers_equiv _), fun _ hE => h.outputNode _ (hE.comp (uniform_fibers_equiv _))⟩

theorem weightedDigitVector_neg (hE : Uniform2 E) : weightedDigitVector D γ (fun ω => -E ω) = weightedDigitVector D γ E := by
  have hc := ((nondegenerate_family_iff (E := fun α ω => E ω α)).1 hE).1
  refine finsetBoxSum_congr fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [weightedSupport_digit_symm_comp D γ _ hi, weightedSupport_digit_symm_comp D γ _ hi]
  simpa [neg_one_mul] using D.scaleParameter (hγ i) (hc ⟨i, hi⟩) (c := -1) (neg_ne_zero.2 one_ne_zero)

include hγ'

theorem weightedDigitVector_add_weights (hE : Uniform2 E) : weightedDigitVector D (γ + γ') E = weightedDigitVector D γ E ⊞₂ weightedDigitVector D γ' E :=
  (weighted_digit_sum_linear_and_gram (D := D) hγ hγ' 0 (hE.comp (uniform_fibers_equiv _))).1

theorem weightedDigitVector_box_eq_sum (hE : Uniform2 (pair2 E E')) : weightedDigitVector D γ E ⊞₂ weightedDigitVector D γ' E' = coneSum (Finset.range n) fun i =>
    D.digitPartition (γ i) (slotCompression p i ∘ (digitsEquiv2 p n).symm ∘ E) ⊞₂
      D.digitPartition (γ' i) (slotCompression p i ∘ (digitsEquiv2 p n).symm ∘ E') := by
  let F : Fin n ⊕ Fin n → SampleDomain → ZMod p := Sum.elim (fun α ω => E ω α) (fun α ω => E' ω α)
  have hF : Uniform2 fun ω α => F α ω := by
    convert hE.comp
      (uniform_fibers_equiv (Equiv.sumArrowEquivProdArrow (Fin n) (Fin n) (ZMod p)).symm) using 1
    funext ω α; cases α <;> rfl
  obtain ⟨𝒦, hCone5, mem, -, -⟩ := D.flat hF
  refine finsetBoxSum_box hCone5 (fun i hi => ?_) fun i hi => ?_ <;> rw [Finset.mem_range] at hi
  · rw [weightedSupport_digit_symm_comp D γ E hi]; exact mem _ (Sum.inl ⟨i, hi⟩) (hγ i)
  · rw [weightedSupport_digit_symm_comp D γ' E' hi]; exact mem _ (Sum.inr ⟨i, hi⟩) (hγ' i)

theorem weightedDigitVector_le_of_weights_le (h : ∀ i μ, γ i μ ≤ γ' i μ) : Le (weightedDigitVector (n := n) D γ) (weightedDigitVector D γ') := by
  intro E E' hE
  have hPairNondegenerate : Uniform2 fun ω (α : Fin n) => (E ω α, E' ω α) :=
    hE.comp (uniform_fibers_equiv (Equiv.arrowProdEquivProdArrow _ _ _).symm)
  have hc := ((nondegenerate_family_iff (E := fun α ω => (E ω α, E' ω α))).1 hPairNondegenerate).1
  rw [weightedDigitVector_box_eq_sum D hγ hγ' (nondegenerate_pair_swap (nondegenerate_pair_snd_add hE)), weightedDigitVector_box_eq_sum D hγ hγ' hE]
  refine finsetBoxSum_congr fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [weightedSupport_digit_symm_comp D γ _ hi, weightedSupport_digit_symm_comp D γ' _ hi, weightedSupport_digit_symm_comp D γ _ hi]
  exact D.le (hγ i) (hγ' i) (fun μ _ => h i μ) _ _ (hc ⟨i, hi⟩)

theorem stabilizerProj_weightedDigitVector_box {ϱ : ℝ≥0} (h0 : ϱ ≠ 0) (hGammaLe10 : ∀ i μ, γ i μ ≤ ϱ) (hE : Uniform2 (pair2 E E')) :
    stabilizerProj E (weightedDigitVector D γ E' ⊞₂ weightedDigitVector D γ' fun ω => E ω + E' ω) = weightedDigitVector D (γ' ⊓ γ) E := by
  set δ : ℕ → ℝ → ℝ≥0 := γ' ⊓ γ with hδ
  set α : ℕ → ℝ → ℝ≥0 := ϱ⁻¹ • (γ - δ) with hα
  have hDeltaAdmissible : ∀ i, isAdmissibleWeight p (δ i) := fun i => (hγ' i).min (hγ i).1
  have pb : ∀ i, isAdmissibleWeight p ((γ' - δ) i) := fun i => (hγ' i).sub2 (hDeltaAdmissible i).1
  have hGammaSubDeltaAdmissible : ∀ i, isAdmissibleWeight p ((γ - δ) i) := fun i => (hγ i).sub2 (hDeltaAdmissible i).1
  have pa : ∀ i, isAdmissibleWeight p (α i) := fun i => (hGammaSubDeltaAdmissible i).smul ϱ⁻¹
  have pc : ∀ i, isAdmissibleWeight p ((1 - α) i) := fun i => (isAdmissibleWeight.const 1).sub2 (pa i).1
  have hEAux := nondegenerate_snd_of_pair hE
  have hNondegenerateEstimate : ∀ u : SampleDomain → Fin n → ZMod p, Uniform2 u →
      weightedDigitVector D γ' u = weightedDigitVector D δ u ⊞₂ weightedDigitVector D (γ' - δ) u := fun u hu => by
    rw [← weightedDigitVector_add_weights D hDeltaAdmissible pb hu]; congr 1; funext i μ; exact (add_tsub_cancel_of_le inf_le_left).symm
  have hDigitVectorDecomp : weightedDigitVector D γ E' = weightedDigitVector D δ E' ⊞₂ ϱ • weightedDigitVector D α E' := by
    have hs : ϱ • weightedDigitVector D α E' = weightedDigitVector D (ϱ • α) E' :=
      (weighted_digit_sum_linear_and_gram (D := D) pa pa ϱ (hEAux.comp (uniform_fibers_equiv _))).2.1.symm
    rw [hs, hα, smul_inv_smul₀ h0, ← weightedDigitVector_add_weights D hDeltaAdmissible hGammaSubDeltaAdmissible hEAux]; congr 1; funext i μ
    exact (add_tsub_cancel_of_le inf_le_right).symm
  have compl (u : SampleDomain → Fin n → ZMod p) (hu : Uniform2 u) : weightedDigitVector D α u ⊞₂ weightedDigitVector D (1 - α) u = partitionValue W u := by
    rw [← weightedDigitVector_add_weights D pa pc hu, ← weightedDigitVector_one D hu]; congr 1; funext i μ
    refine add_tsub_cancel_of_le ?_
    calc α i μ = ϱ⁻¹ * (γ i μ - δ i μ) := rfl
      _ ≤ ϱ⁻¹ * ϱ := by gcongr; exact tsub_le_self.trans (hGammaLe10 i μ)
      _ = 1 := inv_mul_cancel₀ h0
  have z : ∀ i μ, (γ' - δ) i μ * α i μ = 0 := fun i μ => by
    rcases le_total (γ' i μ) (γ i μ) with h | h <;> simp [hδ, hα, h]
  rw [hDigitVectorDecomp, hNondegenerateEstimate _ (nondegenerate_snd_of_pair (nondegenerate_pair_add_left hE))]
  refine stabilizerProj_box_of_complement (weightedDigitVector_symmetric D pa) (weightedDigitVector_symmetric D pc) (weightedDigitVector_symmetric D hDeltaAdmissible) (weightedDigitVector_symmetric D pb)
    ⟨fun g u hu => ?_, fun u hu => ?_⟩ (weightedDigitVector_le_of_weights_le D pc pc fun _ _ => le_rfl)
    (weightedDigitVector_le_of_weights_le D hDeltaAdmissible hDeltaAdmissible fun _ _ => le_rfl) (fun u u' hu => ?_) (fun _ hu => weightedDigitVector_neg D hDeltaAdmissible hu) compl
    (fun u hu => ?_) (fun u hu => ?_) ϱ hE
  · rw [← hNondegenerateEstimate _ hu, ← hNondegenerateEstimate _ (hu.rename2 g)]; exact (weightedDigitVector_symmetric D hγ').eqv g u hu
  · rw [← hNondegenerateEstimate _ hu]; exact (weightedDigitVector_symmetric D hγ').outputNode u hu
  · dsimp only; rw [← hNondegenerateEstimate _ (nondegenerate_snd_of_pair hu)]; exact weightedDigitVector_le_of_weights_le D hDeltaAdmissible hγ' (fun i μ => inf_le_left) u u' hu
  · obtain ⟨𝒦, hCone5, m⟩ := exists_flatSubcone_weightedDigits D hu
    rw [← compl u hu]; exact (hCone5.add _ (m _ pa) _ (m _ pc) _ (m _ hDeltaAdmissible)).le
  · obtain ⟨𝒦, hCone5, m⟩ := exists_flatSubcone_weightedDigits D hu
    rw [← compl u hu, hCone5.add _ (m _ pa) _ (m _ pc) _ (m _ pb)]
    have := (weighted_digit_sum_linear_and_gram (D := D) (j := n) pb pa 0 (hu.comp (uniform_fibers_equiv (digitsEquiv2 p n).symm))).2.2
    simp only [← NNReal.coe_mul, z, NNReal.coe_zero, MeasureTheory.integral_zero,
      Finset.sum_const_zero] at this
    change pairing2 (weightedDigitVector D (γ' - δ) u) (weightedDigitVector D α u) = 0 at this
    rw [this, zero_add]

end AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation
