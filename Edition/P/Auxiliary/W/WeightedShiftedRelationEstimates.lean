/- Reading edition
Bounds weighted sums of local relation distances over prime factors, proving
nonnegativity, triangle inequalities and join defect estimates, then passes to ultrafilter
limits for residue counts across coprime moduli.
-/

module

public import P.Auxiliary.H.HeightPairingAdditivityDefects
import P.Auxiliary.D.DepthRescalingAndBusemannContinuity
import P.Auxiliary.P.PrimeLocalRelationEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone ValuedLattice

namespace FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubmoduleSequence}
variable {u : ℕ → ℕ} {g : ℝ}

section Index
variable {m : ℕ} {φ : ℝ} {U U' targetSteps : S.A.M.Sub Unit}

private theorem log_mul_eq_sum_primeFactors (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ supportFunction m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization, Finset.sum_mul,
    Finset.sum_mul]
  exact Finset.sum_bij' (fun p hp => ⟨p, Nat.prime_of_mem_primeFactors hp⟩) (fun ℓ _ => ℓ.1)
    (fun _ hp => Finset.mem_subtype.2 hp) (fun _ hℓ => Finset.mem_subtype.1 hℓ)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => by ring

private theorem sum_log_mul_le_sum_log_mul {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)

private theorem mul_factorization_nonneg (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)

theorem localRelSum_nonneg : 0 ≤ S.weightedShiftedRelation m φ U U' :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

theorem localRelSum_le_log_mul_rel (hφ : 0 ≤ φ) : S.weightedShiftedRelation m φ U U' ≤ Real.log m * φ * rel U U' := by
  rw [log_mul_eq_sum_primeFactors]
  exact sum_log_mul_le_sum_log_mul fun ℓ => LocalRelations.localShiftedRel_le_mul_rel ℓ (mul_factorization_nonneg hφ ℓ) U U'

theorem localRelSum_triangle (hφ : 0 ≤ φ) :
    S.weightedShiftedRelation m φ U targetSteps ≤ S.weightedShiftedRelation m φ U U' + S.weightedShiftedRelation m φ U' targetSteps := by
  simp only [weightedShiftedRelation, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_mul_le_sum_log_mul fun ℓ => LocalRelations.localShiftedRel_triangle ℓ (mul_factorization_nonneg hφ ℓ) U U' targetSteps

theorem localRelSum_sup_left_le (hφ : 0 ≤ φ) (h : S.A.Generated U) (h' : S.A.Generated U') : S.weightedShiftedRelation m φ (U ⊔ U') targetSteps ≤
    S.weightedShiftedRelation m φ U targetSteps + S.weightedShiftedRelation m φ U' targetSteps + ∑ ℓ ∈ supportFunction m, Real.log ℓ * S.A.localJoinDefect ℓ U U' := by
  simp only [weightedShiftedRelation, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_mul_le_sum_log_mul fun ℓ => LocalRelations.localShiftedRel_sup_le ℓ S.d (mul_factorization_nonneg hφ ℓ) h h' targetSteps

theorem localRelSum_inf_right_le (hφ : 0 ≤ φ) (h : S.A.Generated U) (h' : S.A.Generated U') : S.weightedShiftedRelation m φ targetSteps (U ⊓ U') ≤
    S.weightedShiftedRelation m φ targetSteps U + S.weightedShiftedRelation m φ targetSteps U' + ∑ ℓ ∈ supportFunction m, Real.log ℓ * S.A.localJoinDefect ℓ U U' := by
  simp only [weightedShiftedRelation, ← Finset.sum_add_distrib, ← mul_add]
  exact sum_log_mul_le_sum_log_mul fun ℓ => LocalRelations.localShiftedRel_inf_right_le ℓ S.d (mul_factorization_nonneg hφ ℓ) h h' targetSteps

theorem log_mul_rel_sub_localRelSum_le (hφ : 0 ≤ φ) (h : S.A.Generated U) (h' : S.A.Generated U') :
    Real.log m * φ * rel U U' - S.weightedShiftedRelation m φ U U' ≤
      ∑ ℓ ∈ supportFunction m, Real.log ℓ * S.A.localJoinDefect ℓ U U' := by
  rw [log_mul_eq_sum_primeFactors, weightedShiftedRelation, sub_le_iff_le_add, ← Finset.sum_add_distrib]
  simp only [← mul_add]
  exact sum_log_mul_le_sum_log_mul fun ℓ =>
    (LocalRelations.mul_rel_le_localShiftedRel_add_defect ℓ S.d (mul_factorization_nonneg hφ ℓ) h h').trans_eq (add_comm _ _)

theorem sum_log_mul_defect_le_tsum (h : S.A.Generated U) (h' : S.A.Generated U') (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, Real.log ℓ * S.A.localJoinDefect ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ U U' :=
  (LocalRelations.summable_log_mul_join_defect S.d h h').sum_le_tsum s fun _ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem sum_coprime_gap_le_tsum_defect (h : S.A.Generated U) (h' : S.A.Generated U') {ι : Type} [Fintype ι]
    {m : ι → ℕ} {φ : ι → ℝ} (hφ : ∀ f, 0 ≤ φ f)
    (hm : Pairwise fun f f' => Nat.Coprime (m f) (m f')) :
    ∑ f, (Real.log (m f) * φ f * rel U U' - S.weightedShiftedRelation (m f) (φ f) U U') ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ U U' := by
  classical
  have hPairwiseDisjoint : Set.PairwiseDisjoint (↑(Finset.univ : Finset ι)) fun f => supportFunction (m f) :=
    fun f _ f' _ ne => Finset.disjoint_left.2 fun _ hf hf' => Finset.disjoint_left.1
      (hm ne).disjoint_primeFactors (Finset.mem_subtype.1 hf) (Finset.mem_subtype.1 hf')
  refine (Finset.sum_le_sum fun f _ => log_mul_rel_sub_localRelSum_le (hφ f) h h').trans ?_
  rw [← Finset.sum_biUnion hPairwiseDisjoint]
  exact sum_log_mul_defect_le_tsum h h' _

end Index

private theorem eventually_lam_mul_J_pos : ∀ᶠ i in (R.U : Filter ℕ), 0 < (S.lam i : ℝ) * R.J i :=
  S.eventually_one_le_lam_and_J.mono fun _ h => by nlinarith [h.1, h.2]

private theorem mul_lam_nonneg (hg : 0 ≤ g) (i : ℕ) : 0 ≤ g * S.lam i :=
  mul_nonneg hg (Nat.cast_nonneg _)

private theorem le_of_tendsto_div_lam_J {f f' : ℕ → ℝ} {a a' : ℝ}
    (h : Tendsto (fun i => f i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a))
    (h' : Tendsto (fun i => f' i / (S.lam i * R.J i)) (R.U : Filter ℕ) (𝓝 a'))
    (le : ∀ᶠ i in (R.U : Filter ℕ), f i ≤ f' i) : a ≤ a' :=
  le_of_tendsto_of_tendsto h h' ((le.and (eventually_lam_mul_J_pos (S := S))).mono fun _ hi =>
    div_le_div_of_nonneg_right hi.1 hi.2.le)

private theorem tendsto_log_mul_rel_div (hu : (Place2.fin u).withinBounds R) (g : ℝ) (T T' : S.SubmoduleSequence) :
    Tendsto (fun i => Real.log (u i) * (g * S.lam i) * rel (T i) (T' i) / (S.lam i * R.J i))
      (R.U : Filter ℕ) (𝓝 ((Place2.fin u).depth R * g * rel (S.weightLevelSet T) (S.weightLevelSet T'))) := by
  refine ((hu.tendsto_log_div_J.mul_const g).mul (S.latticeUltralimit.tendsto_rel T T')).congr' ?_
  filter_upwards [eventually_lam_mul_J_pos (S := S)] with i hi
  have : (S.lam i : ℝ) ≠ 0 := fun e => by simp [e] at hi
  have : R.J i ≠ 0 := fun e => by simp [e] at hi
  simp only [Place2.u]
  field_simp

theorem tendsto_localRelSum_div (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (T T' : S.SubmoduleSequence) : Tendsto
    (fun i => S.weightedShiftedRelation (u i) (g * S.lam i) (T i) (T' i) / (S.lam i * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.residueCount u g T T')) := by
  set b := (Place2.fin u).depth R * g * rel (S.weightLevelSet T) (S.weightLevelSet T')
  refine tendsto_ultrafilterLimit_of_bounded R.U (C := |b| + 1) ?_
  filter_upwards [eventually_lam_mul_J_pos (S := S), (tendsto_log_mul_rel_div hu g T T').eventually (gt_mem_nhds
    (show b < |b| + 1 by linarith [le_abs_self b]))] with i hi hb
  rw [abs_of_nonneg (div_nonneg localRelSum_nonneg hi.le)]
  exact (div_le_div_of_nonneg_right (localRelSum_le_log_mul_rel (mul_lam_nonneg hg i)) hi.le).trans hb.le

theorem stage_sequence_length_le (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (T T' : S.SubmoduleSequence) :
    S.residueCount u g T T' ≤ (Place2.fin u).depth R * g * rel (S.weightLevelSet T) (S.weightLevelSet T') :=
  le_of_tendsto_div_lam_J (tendsto_localRelSum_div hu hg T T') (tendsto_log_mul_rel_div hu g T T')
    (.of_forall fun i => localRelSum_le_log_mul_rel (mul_lam_nonneg hg i))

theorem limLocalRel_triangle (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (T T' T'' : S.SubmoduleSequence) :
    S.residueCount u g T T'' ≤ S.residueCount u g T T' + S.residueCount u g T' T'' :=
  le_of_tendsto_div_lam_J (tendsto_localRelSum_div hu hg T T'') (by
    simpa only [add_div] using (tendsto_localRelSum_div hu hg T T').add (tendsto_localRelSum_div hu hg T' T''))
    (.of_forall fun i => localRelSum_triangle (mul_lam_nonneg hg i))

theorem limLocalRel_congr (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) {V V' : S.SubmoduleSequence} (e : S.weightLevelSet T = S.weightLevelSet V)
    (e' : S.weightLevelSet T' = S.weightLevelSet V') : S.residueCount u g T T' = S.residueCount u g V V' := by
  have zero : ∀ {W W'}, S.weightLevelSet W = S.weightLevelSet W' → S.residueCount u g W W' = 0 := fun e =>
    le_antisymm ((stage_sequence_length_le hu hg _ _).trans_eq (by simp [e, rel])) <| ge_of_tendsto
      (tendsto_localRelSum_div hu hg _ _) ((eventually_lam_mul_J_pos (S := S)).mono fun _ hi => div_nonneg localRelSum_nonneg hi.le)
  have := limLocalRel_triangle hu hg T V T'; have := limLocalRel_triangle hu hg V V' T'
  have := limLocalRel_triangle hu hg V T V'; have := limLocalRel_triangle hu hg T T' V'
  linarith [zero e, zero e', zero e.symm, zero e'.symm]

theorem AdmissibleSubspaceSequence.limLocalRel_sup_left_le (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (V : S.SubmoduleSequence) :
    S.residueCount u g (T ⊔ T') V ≤ S.residueCount u g T V + S.residueCount u g T' V + S.joinDefect T T' :=
  le_of_tendsto_div_lam_J (tendsto_localRelSum_div hu hg (T ⊔ T') V) (by simpa only [add_div] using
    ((tendsto_localRelSum_div hu hg T V).add (tendsto_localRelSum_div hu hg T' V)).add (h.tendsto_normalized_join_defect h'))
    (.of_forall fun i => (localRelSum_sup_left_le (mul_lam_nonneg hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (sum_log_mul_defect_le_tsum (h.word i) (h'.word i) _)))

theorem AdmissibleSubspaceSequence.limLocalRel_inf_right_le (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') (hu : (Place2.fin u).withinBounds R) (hg : 0 ≤ g) (V : S.SubmoduleSequence) :
    S.residueCount u g V (T ⊓ T') ≤ S.residueCount u g V T + S.residueCount u g V T' + S.joinDefect T T' :=
  le_of_tendsto_div_lam_J (tendsto_localRelSum_div hu hg V (T ⊓ T')) (by simpa only [add_div] using
    ((tendsto_localRelSum_div hu hg V T).add (tendsto_localRelSum_div hu hg V T')).add (h.tendsto_normalized_join_defect h'))
    (.of_forall fun i => (localRelSum_inf_right_le (mul_lam_nonneg hg i) (h.word i) (h'.word i)).trans
      (add_le_add le_rfl (sum_log_mul_defect_le_tsum (h.word i) (h'.word i) _)))

theorem AdmissibleSubspaceSequence.sum_disjoint_limLocalRel_gap_le (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ}
    {g : ι → ℝ} (hu : ∀ f, (Place2.fin (u f)).withinBounds R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (Place2.fin (u f)).IsCoprime2 R (.fin (u f'))) :
    ∑ f, ((Place2.fin (u f)).depth R * g f * rel (S.weightLevelSet T) (S.weightLevelSet T') - S.residueCount (u f) (g f) T T') ≤
      S.joinDefect T T' := by
  have hEventuallyCoprime : ∀ᶠ i in (R.U : Filter ℕ), ∀ f f', f ≠ f' → Nat.Coprime (u f i) (u f' i) :=
    eventually_all.2 fun f => eventually_all.2 fun f' => by
      by_cases e : f = f'
      · exact .of_forall fun _ ne => absurd e ne
      · exact (hd e : ∀ᶠ i in (R.U : Filter ℕ), _).mono fun _ hi _ => hi
  exact le_of_tendsto_div_lam_J (S := S) (by
      simpa only [Finset.sum_div, sub_div] using tendsto_finsetSum _ fun f _ =>
        (tendsto_log_mul_rel_div (hu f).1 (g f) T T').sub (tendsto_localRelSum_div (hu f).1 (hu f).2 T T'))
    (h.tendsto_normalized_join_defect h') (hEventuallyCoprime.mono fun i hi => sum_coprime_gap_le_tsum_defect (h.word i) (h'.word i)
      (fun f => mul_lam_nonneg (hu f).2 i) fun _ _ ne => hi _ _ ne)

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
