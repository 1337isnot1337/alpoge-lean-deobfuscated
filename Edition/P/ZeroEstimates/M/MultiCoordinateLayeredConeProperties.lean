/- Reading edition
Establishes equivariance, stabilizer invariance, linearity, Gram and squared-distance
decompositions, sum-type splitting, shear-update invariance, monotonicity, and distance
and norm bounds for multi-coordinate box sums of layered digit sums.
-/

module
public import P.ZeroEstimates.L.LayeredDigitSumProjectiveIdentities
import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination
import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
import P.PrimeCoordinates.L.LogCircleMeasureUniqueness
import P.PrimeCoordinates.R.RenamingGroupFixedProjection
import P.CoordinateModels.W.WindowStepApproximationOnUnitToPRange

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0} {F : SampleDomain → σ → ZMod (p ^ n)}

private theorem exists_flat_subcone_orthogonal_coords (hF : Uniform2 F) : ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧
    (∀ α x, Cone (S.coneGenerators n (fun ω => F ω α)) x → x ∈ ℒ) ∧ (∀ x ∈ ℒ, InFixedPolar x ∧ Invariant2 F x) ∧
    ∀ α α' x x', α ≠ α' → Cone (S.coneGenerators n (fun ω => F ω α)) x → Cone (S.coneGenerators n (fun ω => F ω α')) x' →
      pairing2 x x' = 0 :=
  S.exists_common_flat_orthogonal_cone (E := fun α ω => F ω α) hF

omit [W.IsDense] in
private theorem nondegenerate_coord11 (hF : Uniform2 F) (α : σ) : Uniform2 fun ω => F ω α :=
  ((nondegenerate_family_iff (E := fun α ω => F ω α)).1 hF).1 α

omit [W.IsDense] in
private theorem dist_sq_eq_gram_expansion (x y : W.M.F) : dist x y ^ 2 = pairing2 x x + pairing2 y y - 2 * pairing2 x y := by
  simp only [pairing2, dist_self]
  ring

private def shearSumEquiv2 : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) where
  toFun q := Sum.elim (q.1 + q.2) q.2
  invFun f := (fun α => f (Sum.inl α) - f (Sum.inr α), fun α => f (Sum.inr α))
  left_inv q := by ext <;> simp
  right_inv f := by ext (_ | _) <;> simp

private def sumArrowProdEquiv : (σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n)) ≃ (σ ⊕ σ → ZMod (p ^ n)) :=
  (Equiv.sumArrowEquivProdArrow σ σ (ZMod (p ^ n))).symm

private theorem nondegenerate_pair_eval {E E' : SampleDomain → σ → ZMod (p ^ n)} (h : Uniform2 (pair2 E E')) (α : σ) :
    Uniform2 (pair2 (fun ω => E ω α) fun ω => E' ω α) :=
  h.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prodMap
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α)) fun q => ⟨(fun _ => q.1, fun _ => q.2), rfl⟩)

private theorem nondegenerate_pair_of_ne (hF : Uniform2 F) {α γ : σ} (hαγ : α ≠ γ) :
    Uniform2 (pair2 (fun ω => F ω α) fun ω => F ω γ) :=
  hF.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α).prod
    (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) γ)) fun q =>
      ⟨Function.update (fun _ => q.2) α q.1, Prod.ext (by simp) (by simp [Function.update_of_ne hαγ.symm])⟩)

private def coordinateShearEquiv2 {α γ : σ} (hαγ : α ≠ γ) (β : (ZMod (p ^ n))ˣ) (c : ZMod (p ^ n)) :
    (σ → ZMod (p ^ n)) ≃ (σ → ZMod (p ^ n)) where
  toFun x := Function.update x α (β * x α + c * x γ)
  invFun x := Function.update x α ((β⁻¹ : (ZMod (p ^ n))ˣ) * (x α - c * x γ))
  left_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [Function.update_of_ne hαγ.symm]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    rcases eq_or_ne j α with rfl | hj
    · simp [Function.update_of_ne hαγ.symm]
    · simp [Function.update_of_ne hj]

omit [W.IsDense] in
private theorem gram_self_eq_norm_sq (x : W.M.F) : pairing2 x x = norm2 x ^ 2 := by
  simp only [pairing2, dist_self]
  ring

private theorem logMeasure_univ : (logMeasure p).real Set.univ = Real.log p := by
  have h1 : (logMeasure p).real Set.univ = ((logMeasure p).map Real.log).real Set.univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply Real.measurable_log MeasurableSet.univ,
      Set.preimage_univ]
  have hLogBound28 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  rw [h1, LogCircle.map_logMeasure_log, measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Ico, zero_add, sub_zero, ENNReal.toReal_ofReal hLogBound28]

theorem cone_sum_equivariant_polar (hA : ∀ α, IsDecreasingProfile n (A α)) : EquivariantPolarFamily (coneSum2 S n A) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · simp only [coneSum2, smul_finset_box_sum]
    exact finsetBoxSum_congr fun α _ => (equivariant_polar_layered_digit_sum S (hA α)).eqv g _ (nondegenerate_coord11 hE α)
  · obtain ⟨ℒ, hFlatSubcone, hmem, hN, -⟩ := exists_flat_subcone_orthogonal_coords S hE
    exact (hN _ (hFlatSubcone.finsetBoxSum_mem fun α _ => hmem α _ (layered_digit_sum_mem_cone S (hA α)))).1

theorem cone_sum_fixed_by_stabilizer (hA : ∀ α, IsDecreasingProfile n (A α)) (hF : Uniform2 F) : Invariant2 F (coneSum2 S n A F) := by
  obtain ⟨ℒ, hFlatSubcone, hmem, hN, -⟩ := exists_flat_subcone_orthogonal_coords S hF
  exact (hN _ (hFlatSubcone.finsetBoxSum_mem fun α _ => hmem α _ (layered_digit_sum_mem_cone S (hA α)))).2

theorem cone_add_eq_join (hA : ∀ α, IsDecreasingProfile n (A α)) (hB : ∀ α, IsDecreasingProfile n (B α)) (hF : Uniform2 F) :
    coneSum2 S n (A + B) F = coneSum2 S n A F ⊞₂ coneSum2 S n B F := by
  obtain ⟨ℒ, hFlatSubcone, hmem, -, -⟩ := exists_flat_subcone_orthogonal_coords S hF
  refine Eq.trans ?_ (hFlatSubcone.finsetBoxSum_box (fun α _ => hmem α _ (layered_digit_sum_mem_cone S (hA α))) fun α _ => hmem α _ (layered_digit_sum_mem_cone S (hB α)))
  exact finsetBoxSum_congr fun α _ => weighted_sum_add S (hA α) (hB α) (nondegenerate_coord11 hF α)

theorem cone_sum_smul (hA : ∀ α, IsDecreasingProfile n (A α)) (t : ℝ≥0) (hF : Uniform2 F) :
    coneSum2 S n (t • A) F = t • coneSum2 S n A F := by
  simp only [coneSum2, smul_box_sum]
  exact finsetBoxSum_congr fun α _ => layeredDigitSum_smul S (hA α) t (nondegenerate_coord11 hF α)

theorem gram_cone_sum_eq_block_sum (hA : ∀ α, IsDecreasingProfile n (A α)) (hB : ∀ α, IsDecreasingProfile n (B α)) (hF : Uniform2 F) :
    pairing2 (coneSum2 S n A F) (coneSum2 S n B F) = ∑ α, blockMinGram p n (A α) (B α) := by
  obtain ⟨ℒ, hFlatSubcone, hmem, -, hSpec⟩ := exists_flat_subcone_orthogonal_coords S hF
  simp only [coneSum2]
  rw [hFlatSubcone.inner_cone_sum_cone_sum (fun α _ => hmem α _ (layered_digit_sum_mem_cone S (hA α))) fun α _ => hmem α _ (layered_digit_sum_mem_cone S (hB α))]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_eq_single α (fun β _ hβ => hSpec α β _ _ (Ne.symm hβ) (layered_digit_sum_mem_cone S (hA α)) (layered_digit_sum_mem_cone S (hB β)))
    (by simp)]
  exact gram_layered_digit_sum S (hA α) (hB α) (nondegenerate_coord11 hF α)

theorem dist_sq_cone_sum_eq_block_sum (hA : ∀ α, IsDecreasingProfile n (A α)) (hB : ∀ α, IsDecreasingProfile n (B α)) (hF : Uniform2 F) :
    dist (coneSum2 S n A F) (coneSum2 S n B F) ^ 2 = ∑ α, logDistanceSq p n (A α) (B α) := by
  rw [dist_sq_eq_gram_expansion, gram_cone_sum_eq_block_sum S hA hA hF, gram_cone_sum_eq_block_sum S hB hB hF, gram_cone_sum_eq_block_sum S hA hB hF, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hα := nondegenerate_coord11 hF α
  rw [← dist_sq_layered_digit_sum S (hA α) (hB α) hα, dist_sq_eq_gram_expansion, gram_layered_digit_sum S (hA α) (hA α) hα, gram_layered_digit_sum S (hB α) (hB α) hα,
    gram_layered_digit_sum S (hA α) (hB α) hα]

theorem cone_sum_sum_type_split {τ : Type} [Fintype τ] [DecidableEq τ] {A : σ ⊕ τ → ℕ → ℝ → ℝ≥0}
    {F : SampleDomain → σ ⊕ τ → ZMod (p ^ n)} (hA : ∀ α, IsDecreasingProfile n (A α)) (hF : Uniform2 F) :
    coneSum2 S n A F = coneSum2 S n (fun α => A (Sum.inl α)) (fun ω α => F ω (Sum.inl α)) ⊞₂
      coneSum2 S n (fun α => A (Sum.inr α)) (fun ω α => F ω (Sum.inr α)) := by
  obtain ⟨ℒ, hFlatSubcone, hmem, -, -⟩ := exists_flat_subcone_orthogonal_coords S hF
  have hu : ∀ α, layeredDigitSum S n (A α) (fun ω => F ω α) ∈ ℒ := fun α => hmem α _ (layered_digit_sum_mem_cone S (hA α))
  have huniv : (Finset.univ : Finset (σ ⊕ τ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  simp only [coneSum2]
  rw [huniv, hFlatSubcone.cone_sum_union (Finset.disjoint_map_inl_map_inr _ _) (fun i _ => hu i),
    hFlatSubcone.cone_sum_map _ (fun i _ => hu _), hFlatSubcone.cone_sum_map _ (fun i _ => hu _)]
  rfl

theorem cone_update_eq (hA : ∀ α, IsDecreasingProfile n (A α)) {α γ : σ} (hαγ : α ≠ γ) (i : Fin 2)
    (h : ∀ m, ∀ μ ∈ admissibleWindow p, A α (m + i) μ ≤ A γ m μ) (β : (ZMod (p ^ n))ˣ) (χ : ZMod (p ^ n)) (hF : Uniform2 F) :
    coneSum2 S n A (fun ω => Function.update (F ω) α (β * F ω α + (p : ZMod (p ^ n)) ^ (i : ℕ) * χ * F ω γ)) =
      coneSum2 S n A F := by
  set c : ZMod (p ^ n) := (p : ZMod (p ^ n)) ^ (i : ℕ) * χ with hc
  have hF' : Uniform2 fun ω => coordinateShearEquiv2 hαγ β c (F ω) := hF.comp (uniform_fibers_equiv _)
  obtain ⟨ℒ, hFlatSubcone, hmem, -, -⟩ := exists_flat_subcone_orthogonal_coords S hF
  obtain ⟨ℒ', hFlatPrime, hCoordMem7, -, -⟩ := exists_flat_subcone_orthogonal_coords S hF'
  have hγ' : (fun ω => coordinateShearEquiv2 hαγ β c (F ω) γ) = fun ω => F ω γ :=
    funext fun ω => Function.update_of_ne hαγ.symm _ _
  have hα' : (fun ω => coordinateShearEquiv2 hαγ β c (F ω) α) = fun ω => (β : ZMod (p ^ n)) * F ω α + c * F ω γ :=
    funext fun ω => Function.update_self _ _ _
  show coneSum Finset.univ (fun j => layeredDigitSum S n (A j) fun ω => coordinateShearEquiv2 hαγ β c (F ω) j) =
    coneSum Finset.univ fun j => layeredDigitSum S n (A j) fun ω => F ω j
  rw [hFlatPrime.finsetBoxSum_split_pair hαγ (fun j => hCoordMem7 j _ (layered_digit_sum_mem_cone S (hA j))), hFlatSubcone.finsetBoxSum_split_pair hαγ (fun j => hmem j _ (layered_digit_sum_mem_cone S (hA j)))]
  congr 1
  · rw [hα', hγ']
    exact layeredDigitSum_shear_invariant S (hA α) (hA γ) i h β χ (nondegenerate_pair_of_ne hF hαγ)
  · exact finsetBoxSum_congr fun j hj => by
      rw [show (fun ω => coordinateShearEquiv2 hαγ β c (F ω) j) = fun ω => F ω j from
        funext fun ω => Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)) _ _]

theorem weighted_family_mono (hA : ∀ α, IsDecreasingProfile n (A α)) (hB : ∀ α, IsDecreasingProfile n (B α))
    (h : ∀ α i, ∀ μ ∈ admissibleWindow p, A α i μ ≤ B α i μ) : Le (coneSum2 S n A) (coneSum2 S n B) := by
  intro E E' hIndep39
  obtain ⟨ℒ, hFlatSubcone, hmem, -, -⟩ := exists_flat_subcone_orthogonal_coords S (F := fun ω => shearSumEquiv2 (E ω, E' ω))
    (hIndep39.comp (uniform_fibers_equiv shearSumEquiv2))
  obtain ⟨ℒ', hFlatPrime, hCoordMem7, -, -⟩ := exists_flat_subcone_orthogonal_coords S (F := fun ω => sumArrowProdEquiv (E ω, E' ω))
    (hIndep39.comp (uniform_fibers_equiv sumArrowProdEquiv))
  refine (hFlatSubcone.finsetBoxSum_box (s := Finset.univ) (u := fun α => layeredDigitSum S n (A α) fun ω => E ω α + E' ω α)
    (v := fun α => layeredDigitSum S n (B α) fun ω => E' ω α) (fun α _ => hmem (Sum.inl α) _ (layered_digit_sum_mem_cone S (hA α)))
    (fun α _ => hmem (Sum.inr α) _ (layered_digit_sum_mem_cone S (hB α)))).symm.trans (Eq.trans ?_ (hFlatPrime.finsetBoxSum_box
    (u := fun α => layeredDigitSum S n (A α) fun ω => E ω α) (v := fun α => layeredDigitSum S n (B α) fun ω => E' ω α)
    (fun α _ => hCoordMem7 (Sum.inl α) _ (layered_digit_sum_mem_cone S (hA α))) (fun α _ => hCoordMem7 (Sum.inr α) _ (layered_digit_sum_mem_cone S (hB α)))))
  exact finsetBoxSum_congr fun α _ => weighted_sum_mono S (hA α) (hB α) (h α) _ _ (nondegenerate_pair_eval hIndep39 α)

theorem cone_sum_le_scaled_partition (hA : ∀ α, IsDecreasingProfile n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ admissibleWindow p, A α 0 μ ≤ ϱ) :
    Le (coneSum2 S n A) fun F => ϱ • partitionValue W F := by
  intro E E' hIndep39
  have hENondeg : Uniform2 E' := by
    have := hIndep39.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.snd (σ → ZMod (p ^ n)) (σ → ZMod (p ^ n)))
      fun x => ⟨(0, x), rfl⟩)
    exact this
  have hPartDecomp : partitionValue W E' = coneSum Finset.univ fun α => partitionValue W fun ω => E' ω α :=
    partitionElement_eq_boxSum (e := fun α ω => E' ω α) hENondeg Finset.univ fun ω ω' => by simp [funext_iff]
  obtain ⟨ℒ, hFlatSubcone, hmem, -, -⟩ := exists_flat_subcone_orthogonal_coords S (F := fun ω => shearSumEquiv2 (E ω, E' ω))
    (hIndep39.comp (uniform_fibers_equiv shearSumEquiv2))
  obtain ⟨ℒ', hFlatPrime, hCoordMem7, -, -⟩ := exists_flat_subcone_orthogonal_coords S (F := fun ω => sumArrowProdEquiv (E ω, E' ω))
    (hIndep39.comp (uniform_fibers_equiv sumArrowProdEquiv))
  show coneSum2 S n A (fun ω => E ω + E' ω) ⊞₂ ϱ • partitionValue W E' = coneSum2 S n A E ⊞₂ ϱ • partitionValue W E'
  rw [hPartDecomp, smul_box_sum]
  refine (hFlatSubcone.finsetBoxSum_box (s := Finset.univ) (u := fun α => layeredDigitSum S n (A α) fun ω => E ω α + E' ω α)
    (v := fun α => ϱ • partitionValue W fun ω => E' ω α) (fun α _ => hmem (Sum.inl α) _ (layered_digit_sum_mem_cone S (hA α)))
    (fun α _ => hFlatSubcone.smul ϱ _ (hmem (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))).symm.trans
    (Eq.trans ?_ (hFlatPrime.finsetBoxSum_box (u := fun α => layeredDigitSum S n (A α) fun ω => E ω α)
    (v := fun α => ϱ • partitionValue W fun ω => E' ω α) (fun α _ => hCoordMem7 (Sum.inl α) _ (layered_digit_sum_mem_cone S (hA α)))
    (fun α _ => hFlatPrime.smul ϱ _ (hCoordMem7 (Sum.inr α) _ (Cone.gen (Or.inr (Or.inr rfl)))))))
  exact finsetBoxSum_congr fun α _ => layeredDigitSum_le_const_smul S (hA α) (h α) _ _ (nondegenerate_pair_eval hIndep39 α)

theorem dist_cone_sum_le_entropy (hA : ∀ α, IsDecreasingProfile n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ admissibleWindow p, A α 0 μ ≤ ϱ)
    {F₁ F₂ : SampleDomain → σ → ZMod (p ^ n)} (h₁ : Uniform2 F₁) (h₂ : Uniform2 F₂) :
    dist (coneSum2 S n A F₁) (coneSum2 S n A F₂) ≤ 4 * ϱ * √(H fun ω => F₁ ω - F₂ ω) := by
  simpa using AsympMonotone (cone_sum_equivariant_polar S hA).eqv (app_le_app_iff.1 (cone_sum_le_scaled_partition S hA h)) h₁ h₂

theorem norm_cone_sum_le (hA : ∀ α, IsDecreasingProfile n (A α)) {ϱ : ℝ≥0} (h : ∀ α, ∀ μ ∈ admissibleWindow p, A α 0 μ ≤ ϱ) (hF : Uniform2 F) :
    norm2 (coneSum2 S n A F) ≤ ϱ * √(Fintype.card σ * n * Real.log p) := by
  have hL := logMeasure_univ (p := p)
  have hLogBound28 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hb : ∀ α i μ, (ZeroEstimates.cut2 p (A α i) μ : ℝ) ≤ ϱ := by
    intro α i μ
    have hanti : Antitone fun m => A α m μ := antitone_nat_of_succ_le fun m => (hA α).2.2.1 m μ
    by_cases hμ : μ ∈ admissibleWindow p
    · simp only [ZeroEstimates.cut2, Set.indicator, hμ, if_true]
      exact NNReal.coe_le_coe.2 ((hanti (Nat.zero_le i)).trans (h α μ hμ))
    · simp [ZeroEstimates.cut2, Set.indicator, hμ]
  have hg : ∀ α, blockMinGram p n (A α) (A α) ≤ n * ((ϱ : ℝ) ^ 2 * Real.log p) := by
    intro α
    have hi : ∀ i, logInner p (ZeroEstimates.cut2 p (A α i)) (ZeroEstimates.cut2 p (A α i)) ≤ (ϱ : ℝ) ^ 2 * Real.log p := by
      intro i
      have hc : ∫ _μ, ((ϱ : ℝ) ^ 2) ∂logMeasure p = (ϱ : ℝ) ^ 2 * Real.log p := by
        simp only [integral_const, smul_eq_mul, ← measureReal_def, hL]
        ring
      rw [← hc]
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
        (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
      have := hb α i μ
      have h0 := NNReal.coe_nonneg (ZeroEstimates.cut2 p (A α i) μ)
      dsimp only
      nlinarith
    calc blockMinGram p n (A α) (A α) ≤ ∑ _i ∈ Finset.range n, (ϱ : ℝ) ^ 2 * Real.log p :=
          Finset.sum_le_sum fun i _ => hi i
      _ = n * ((ϱ : ℝ) ^ 2 * Real.log p) := by simp
  have hpos : 0 ≤ (Fintype.card σ : ℝ) * n * Real.log p := by positivity
  have hsq : norm2 (coneSum2 S n A F) ^ 2 ≤ ((ϱ : ℝ) * √(Fintype.card σ * n * Real.log p)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hpos, ← gram_self_eq_norm_sq, gram_cone_sum_eq_block_sum S hA hA hF]
    calc ∑ α, blockMinGram p n (A α) (A α) ≤ ∑ _α : σ, n * ((ϱ : ℝ) ^ 2 * Real.log p) :=
          Finset.sum_le_sum fun α _ => hg α
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  calc norm2 (coneSum2 S n A F) = √(norm2 (coneSum2 S n A F) ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(((ϱ : ℝ) * √(Fintype.card σ * n * Real.log p)) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = _ := Real.sqrt_sq (by positivity)

end ZeroEstimates.Cone
