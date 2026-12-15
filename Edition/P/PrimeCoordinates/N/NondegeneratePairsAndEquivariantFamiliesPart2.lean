/- Reading edition
Derives conjugacy, projection, swap and shear stability for nondegenerate variable pairs,
shows reduced finitary group columns give nondegenerate even linear forms, and computes
signed coordinate sums as box combinations.
-/

module

public import P.PrimeCoordinates.D.DigitReductionAndAdaptedBasesPart2

public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

section Uniform2

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : SampleDomain → Γ} {E' initialPartner : SampleDomain → Δ}

theorem Uniform2.conj (h₀ : Uniform2 E₀) (h : Uniform2 E) : ∃ g : RenamingGroup, PrimeCoordinates.rename2 g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem Uniform2.conj_pair (h₀ : Uniform2 (pair2 E₀ initialPartner)) (h : Uniform2 (pair2 E E')) :
    ∃ g : RenamingGroup, PrimeCoordinates.rename2 g E₀ = E ∧ PrimeCoordinates.rename2 g initialPartner = E' :=
  Locality.conj_pair h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem Uniform2.toPaired (h : Uniform2 (pair2 E E')) : Uniform2 E := (nondegenerate_pair_iff.1 h).1

theorem Uniform2.snd (h : Uniform2 (pair2 E E')) : Uniform2 E' := (nondegenerate_pair_iff.1 h).2.1

theorem Uniform2.linear_independent_of_cover (h : Uniform2 (pair2 E E')) : Indep E E' := (nondegenerate_pair_iff.1 h).2.2

theorem Uniform2.swap (h : Uniform2 (pair2 E E')) : Uniform2 (pair2 E' E) :=
  h.comp (uniform_fibers_equiv (Equiv.prodComm Γ Δ))

theorem Uniform2.shearMatrix (h : Uniform2 (pair2 E E')) (e : Δ → Γ ≃ Γ) :
    Uniform2 (pair2 (fun ω => e (E' ω) (E ω)) E') :=
  let ⟨u, u', i⟩ := nondegenerate_pair_iff.1 h
  let ⟨v, w⟩ := i.shearMatrix u e
  nondegenerate_pair_iff.2 ⟨v, u', w⟩

theorem Uniform2.pair_add_function_of_snd [AddCommGroup Γ] (h : Uniform2 (pair2 E E')) (κ : Δ → Γ) :
    Uniform2 (pair2 (fun ω => E ω + κ (E' ω)) E') :=
  h.shearMatrix fun d => Equiv.addRight (κ d)

theorem Uniform2.fin_two_of_pair {E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E')) : Uniform2 fun ω α => ![E, E'] α ω := by
  convert h.comp (uniform_fibers_equiv (piFinTwoEquiv fun _ => Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

theorem Uniform2.exists_signed_digit_expansion2 (h : Uniform2 E) : ∃ B : SignedDigitExpansion, B.Is E := by
  obtain ⟨I, hI⟩ := h.1
  exact (h.exists_representative_of_blocks (Z := fun _ => ()) (indep_of_disjoint_supports hI (I' := ∅) (fun _ _ _ => rfl)
    (Finset.disjoint_empty_right _))).imp fun _ b => b.1

variable {K : Type} [Field K] {W : EquivariantModel K} {x y : (SampleDomain → Γ) → W.M.F}

theorem Eqv.inner_eq_integral_mul (hx : Eqv x) (hy : Eqv y) (h₀ : Uniform2 E₀) (h : Uniform2 E) :
    pairing2 (x E) (y E) = pairing2 (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, inner_smul_smul2]

theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  simp only [← hx g E hE, smul_comm]

theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [smul_box2, hx g E hE, hy g E hE]

theorem Le.smul_mono3 [AddCommGroup Γ] (hx : Le x x) {ϱ secondWeight : ℝ≥0} (hGammaLe10 : ϱ ≤ secondWeight) :
    Le (fun E => ϱ • x E) fun E => secondWeight • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le hGammaLe10
  simp only
  rw [← box_smul_assoc, ← box_smul_assoc, ← smul_box, ← smul_box, hx E E' hE]

end Uniform2

private theorem coordinateExpansion_top_eq_partitionElement (g : LinearGroup p j) (l : ℕ) : (coordinateExpansion evenEmbedding g l).top W = partitionValue W (evenLinearForm (survives g l)) := by
  unfold SignedDigitExpansion.top partitionValue
  rw [expansion_is_generator]

open NatPrimes

namespace LinearCombinations

theorem slot_compression_zero_eq_val_cast (x : ZMod (p ^ (j + 1))) :
    slotCompression p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp [slotCompression]

theorem reduceCoeffs_basis_ne_zero (i : ℕ) : reduceCoeffs (basisVector i : LevelVector p j) ≠ 0 := by simp [reduce_coeffs_basis]

theorem nondegenerate_transformed_basis (g : LinearGroup p j) (i : ℕ) : Uniform2 (evenLinearForm (survives g i)) := nondegenerate_of_nonzero_reduction (reduce_basis_image_ne_zero g i)

theorem nondegenerate_basis (i : ℕ) : Uniform2 (evenLinearForm (basisVector i : LevelVector p j)) := nondegenerate_of_nonzero_reduction (reduceCoeffs_basis_ne_zero i)

theorem nondegenerate_transformed_pair (g : LinearGroup p j) : Uniform2 (pair2 (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1))) := by
  obtain ⟨c, hc⟩ := exists_finitary_gl_reduce_coeffs g
  have li := (linear_independent_basis_pair (p := p) zero_ne_one).map' c.1.toLinearMap c.1.ker
  have := nondegenerate_of_independent_mod_p evenEmbedding ![survives g 0, survives g 1]
    (by convert li using 1; funext i; fin_cases i <;> simp [← hc, reduce_coeffs_basis])
  exact this.comp (uniform_fibers_equiv (piFinTwoEquiv _))

theorem exists_map_basis_pair {a b : LevelVector p j} (h : LinearIndependent (ZMod p) ![reduceCoeffs a, reduceCoeffs b]) :
    ∃ g : LinearGroup p j, survives g 0 = a ∧ survives g 1 = b := by
  obtain ⟨g, hg⟩ := exists_uniform_realization ![a, b] (by convert h using 1; funext i; fin_cases i <;> rfl)
    Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩

end LinearCombinations

open LinearCombinations

theorem Eqv.action_linear_form {x : LevelFunction W (j + 1)} (hx : Eqv x) (g : LinearGroup p j) {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) :
    rho2 _ evenEmbedding g • x (evenLinearForm a) = x (evenLinearForm (g.1 a)) := by
  rw [hx _ _ (nondegenerate_of_nonzero_reduction ha), rho_apply_linear_form evenEmbedding (two_le_prime_pow_succ (p := p) (j := j))]

theorem Eqv.adapted_of_ne_basis_index [W.IsDense] {x : LevelFunction W (j + 1)} (hx : Eqv x) (g : LinearGroup p j) {i i' : ℕ}
    (h : i ≠ i') : (coordinateExpansion evenEmbedding g i).IsAdapted W (x (evenLinearForm (survives g i'))) := by
  have u := nondegenerate_transformed_basis (1 : LinearGroup p j) i'
  have e : x (evenLinearForm (survives g i')) = rho2 _ evenEmbedding g • x (evenLinearForm (survives 1 i')) :=
    (hx.action_linear_form g (reduce_basis_image_ne_zero 1 i')).symm
  rw [e, SignedDigitExpansion.IsAdapted, coordinateExpansion, inv_smul_smul]
  refine ((hx.perm_apply_eq_of_fixes_torsion u).supported_on_of_depends_on (I := {digitIndex (p ^ (j + 1)) (evenEmbedding i')}) fun ω ω' hω => ?_).agreeOff
    (Finset.disjoint_singleton.2 fun e => h (evenEmbedding.injective (congrArg Prod.snd e)))
  rw [unit_generator_basis_vector, evenLinearForm, basisVector, linear_form_single_one]
  unfold coord2
  rw [hω _ (by simp)]

namespace LinearCombinations

private theorem finset_box_sum_pair {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) (u : σ → X) : coneSum {a, b} u = u a ⊞₂ u b := by
  have hp : ({a, b} : Finset σ).toList.Perm [a, b] :=
    (Finset.toList_insert (by simpa using hab)).trans (by rw [Finset.toList_singleton])
  rcases List.pair_perm.mp hp.symm with h | h <;> simp [coneSum, h, MetricCone.box_zero]
  exact MetricCone.box_comm _ _

theorem boxSum_eq_box_of_support_pair {X σ : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X}
    (hu : ∀ i ∉ s, u i = 0) : coneSum s u = u a ⊞₂ u b := by
  have hs' := Finset.subset_singleton_iff.1 (Finset.subset_insert_iff.1 hs)
  by_cases ha : a ∈ s
  · rcases hs' with h | h <;> rw [← Finset.insert_erase ha, h]
    · rw [hu b fun hb => by simpa [h] using Finset.mem_erase.2 ⟨hab.symm, hb⟩]
      simp [coneSum, MetricCone.box_zero]
    · exact finset_box_sum_pair hab u
  · rw [Finset.erase_eq_of_notMem ha] at hs'
    rcases hs' with rfl | rfl <;> simp [coneSum, hu, hab, MetricCone.box_zero, MetricCone.zero_box]

theorem signed_smul_of_nonneg {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (n n' : X) (c : ℝ≥0) :
    level2 n n' c = c • n := by
  simp [level2, Real.toNNReal_eq_zero.2 (by simp : -(c : ℝ) ≤ 0), MetricCone.box_zero]

theorem weighted_boxSum_two_nonneg (g : LinearGroup p j) (a b : ℝ≥0) :
    weightedBoxSum W evenEmbedding g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
      a • partitionValue W (evenLinearForm (survives g 0)) ⊞₂ b • partitionValue W (evenLinearForm (survives g 1)) := by
  unfold weightedBoxSum
  rw [boxSum_eq_box_of_support_pair zero_ne_one (fun i hi => ?_)
    (fun i hi => by rw [Finsupp.notMem_support_iff.1 hi]; simp [level2])]
  · simp [signed_smul_of_nonneg, coordinateExpansion_top_eq_partitionElement]
  · contrapose! hi
    simp_all

theorem scalar_estimate (g : LinearGroup p j) (a : ℝ≥0) :
    weightedBoxSum W evenEmbedding g (Finsupp.single 0 (a : ℝ)) = a • partitionValue W (evenLinearForm (survives g 0)) := by
  simpa using weighted_boxSum_two_nonneg (W := W) g a 0

theorem weighted_boxSum_single_neg_one (g : LinearGroup p j) (i : ℕ) :
    weightedBoxSum W evenEmbedding g (Finsupp.single i (-1)) = (coordinateExpansion evenEmbedding g i).neg2 W := by
  simp [weightedBoxSum, coneSum, level2, Real.toNNReal_eq_zero.2 (by norm_num : (-1 : ℝ) ≤ 0)]

end LinearCombinations

theorem EventuallyMatchesGrowth.mem_hom_iff_intertwines {G : LevelFunction W j} {g : LinearGroup p j} {β} {u : W.M.F} (hu : EventuallyMatchesGrowth G g β u) : u ∈ growthMatchingClosure G g :=
  subset_closure ⟨β, hu⟩

end AuxiliaryTheory.PrimeCoordinates
