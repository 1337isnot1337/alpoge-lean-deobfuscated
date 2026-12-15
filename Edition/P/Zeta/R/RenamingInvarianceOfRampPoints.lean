/- Reading edition
Shows admissible weights are closed under natural multiples, ramp tables give window
weights, and the group action commutes with renaming in layered digit sums, cone sums and
ramp table points.
-/

module
public import P.Zeta.A.AffineRampTablesAndIntegralBound
public import P.Zeta.L.LevelOneLineFamily
public import P.Zeta.T.TriangularChangeOfDigitCoordinates
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.ZeroEstimates.L.LayeredDigitIncrementsAndSummationByParts

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.LevelOneEnergyBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r : ℕ}

omit [Fact p.Prime] in
private theorem is_admissible_weight_of_le {f γ : ℝ → ℝ≥0} (hf : Measurable f) (hγ : isAdmissibleWeight p γ) (hle : ∀ μ, f μ ≤ γ μ) :
    isAdmissibleWeight p f := by
  refine ⟨hf, ?_⟩
  obtain ⟨B, hB⟩ := hγ.2
  refine ⟨B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (hle μ).trans (hB ⟨μ, hμ, rfl⟩)

omit [Fact p.Prime] in
private theorem is_admissible_weight_add2 {f γ : ℝ → ℝ≥0} (hf : isAdmissibleWeight p f) (hγ : isAdmissibleWeight p γ) : isAdmissibleWeight p (f + γ) := by
  refine ⟨hf.1.add hγ.1, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  obtain ⟨C, hC⟩ := hγ.2
  refine ⟨B + C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact add_le_add (hB ⟨μ, hμ, rfl⟩) (hC ⟨μ, hμ, rfl⟩)

omit [Fact p.Prime] in
private theorem admissible_weight_nsmul (k : ℕ) {f : ℝ → ℝ≥0} (hf : isAdmissibleWeight p f) : isAdmissibleWeight p (k • f) := by
  have hm : Measurable (k • f) := by
    have : k • f = fun μ => (k : ℝ≥0) * f μ := by
      funext μ
      simp [nsmul_eq_mul]
    rw [this]
    exact measurable_const.mul hf.1
  refine ⟨hm, ?_⟩
  obtain ⟨B, hB⟩ := hf.2
  refine ⟨k • B, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact nsmul_le_nsmul_right (hB ⟨μ, hμ, rfl⟩) k

private theorem ramp_table_digit_sum_window {ω c : ℝ → ℝ≥0} (hω : isAdmissibleWeight p ω) (hc : isAdmissibleWeight p c) (i : Fin (r + 1)) (m : ℕ) :
    isWindowWeight p (ZeroEstimates.Cone.digitWeightContribution (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 ω) (ZeroEstimates.Cone.prefixProfile 1 c) i) p m) := by
  have hγ : isAdmissibleWeight p ((r - (i : ℕ)) • ω + c) := is_admissible_weight_add2 (admissible_weight_nsmul _ hω) hc
  have hConeBound : ∀ k μ, hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 ω) (ZeroEstimates.Cone.prefixProfile 1 c) i k μ ≤
      ((r - (i : ℕ)) • ω + c) μ := by
    intro k μ
    simp only [hLimitLeft, ZeroEstimates.Cone.prefixProfile, Pi.add_apply, Pi.smul_apply]
    split_ifs <;> simp
  have hmeas : ∀ k, Measurable (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 ω) (ZeroEstimates.Cone.prefixProfile 1 c) i k) := by
    intro k
    have h1 := (admissible_weight_nsmul (r - (i : ℕ)) hω).1
    simp only [hLimitLeft, ZeroEstimates.Cone.prefixProfile]
    split_ifs
    · exact h1.add hc.1
    · simp only [_root_.smul_zero, add_zero]
      exact measurable_const
  refine ⟨is_admissible_weight_of_le ?_ hγ fun μ => ?_, fun μ hμ => ?_⟩
  · exact ((hmeas m).sub (hmeas (m + 1))).indicator ZeroEstimates.Cone.measurableSet_admissibleWindow
  · simp only [ZeroEstimates.Cone.digitWeightContribution, ZeroEstimates.cut2]
    exact (Set.indicator_le_self _ _ μ).trans (tsub_le_self.trans (hConeBound m μ))
  · simp only [ZeroEstimates.Cone.digitWeightContribution, ZeroEstimates.cut2]
    exact Set.indicator_of_notMem hμ _

private theorem layered_digit_sum_smul_rename {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ∀ m, isWindowWeight p (ZeroEstimates.Cone.digitWeightContribution a p m)) (g : RenamingGroup)
    {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) : g • ZeroEstimates.layeredDigitSum S n a E = ZeroEstimates.layeredDigitSum S n a (rename2 g E) := by
  rw [ZeroEstimates.Cone.layeredDigitSum_eq_boxSum, ZeroEstimates.Cone.layeredDigitSum_eq_boxSum, smul_finset_box_sum]
  exact finsetBoxSum_congr fun m hm => (S.up_symmetric (ha m) (Finset.mem_range.1 hm)).eqv g E hE

private theorem cone_sum_smul_rename {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α m, isWindowWeight p (ZeroEstimates.Cone.digitWeightContribution (A α) p m)) (g : RenamingGroup) {F : SampleDomain → σ → ZMod (p ^ n)} (hF : Uniform2 F) :
    g • ZeroEstimates.Cone.coneSum2 S n A F = ZeroEstimates.Cone.coneSum2 S n A (rename2 g F) := by
  simp only [ZeroEstimates.Cone.coneSum2, smul_finset_box_sum]
  exact finsetBoxSum_congr fun α _ => layered_digit_sum_smul_rename S (hA α) g (((nondegenerate_family_iff (E := fun α ω => F ω α)).1 hF).1 α)

theorem exists_rename_to_standard_digits {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ 1)} (hDataZ : Uniform2 Z) {Δ : Type} {Z' : SampleDomain → Δ}
    (hZZPrime : Indep Z Z') :
    ∃ (ι : ℕ ↪ ℕ) (g : RenamingGroup), rename2 g Z = levelOneValues ι r ∧
      (SignedDigitExpansion.copySupport (initialCoordSet (p ^ (0 + 1)) ι (r + 1))).isLocalOffBlock (rename2 g Z') := by
  classical
  obtain ⟨B, hB, hoff⟩ := Uniform2.exists_representative_of_blocks hDataZ hZZPrime
  have hq : 2 ≤ p ^ 1 := by rw [pow_one]; exact (Fact.out : p.Prime).two_le
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨g, hg, hcov⟩ := SignedDigitExpansion.exists_rename_coords_of_expansion (q := p ^ 1) (E := fun (α : Fin (r + 1)) ω => Z ω α) hq hB hDataZ
    (Fin.valEmbedding.trans (Function.Embedding.refl ℕ))
  refine ⟨Function.Embedding.refl ℕ, g⁻¹, ?_, ?_⟩
  · funext ω l
    have h1 := congrFun (hg l) (g.1 ω)
    simp only [rename2, Function.comp_apply, Equiv.symm_apply_apply] at h1
    show Z ((g⁻¹ : RenamingGroup).1.symm ω) l = coordForm (Function.Embedding.refl ℕ) (basisVector (l : ℕ) : LevelVector p 0) ω
    have h2 : (g⁻¹ : RenamingGroup).1.symm ω = g.1 ω := by
      rw [Subgroup.coe_inv, Equiv.Perm.inv_def, Equiv.symm_symm]
    rw [h2, ← h1, coordForm, linear_form_single_one]
    rfl
  · have h2 : (SignedDigitExpansion.mk g (Finset.univ.image fun α : Fin (r + 1) =>
        digitIndex (p ^ 1) ((Fin.valEmbedding.trans (Function.Embedding.refl ℕ)) α))).isLocalOffBlock Z' :=
      ⟨hoff.1, hcov ▸ hoff.2⟩
    have h3 := Locality.depends_off_block_move h2 g⁻¹
    convert h3 using 1
    simp only [SignedDigitExpansion.move, SignedDigitExpansion.copySupport, inv_mul_cancel]
    congr 1
    ext x
    simp [initialCoordSet, Fin.exists_iff]


theorem ramp_point_smul_rename {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ 1)} (hDataZ : Uniform2 Z) {ω c : ℝ → ℝ≥0}
    (hω : isAdmissibleWeight p ω) (hc : isAdmissibleWeight p c) (g : RenamingGroup) (w : IntegralProjectivePoint) :
    g • nodeShellPoint S 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 ω) (ZeroEstimates.Cone.prefixProfile 1 c)) Z w =
      nodeShellPoint S 1 (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 ω) (ZeroEstimates.Cone.prefixProfile 1 c)) (rename2 g Z) w := by
  have hA : ∀ (i : Fin (r + 1)) m,
      isWindowWeight p (ZeroEstimates.Cone.digitWeightContribution (hLimitLeft r (ZeroEstimates.Cone.prefixProfile 1 ω) (ZeroEstimates.Cone.prefixProfile 1 c) i) p m) :=
    ramp_table_digit_sum_window hω hc
  cases w with
  | none =>
    exact cone_sum_smul_rename S (fun α m => hA (Fin.rev α) m) g hDataZ
  | some v =>
    exact cone_sum_smul_rename S hA g (Rational2.nondegenerate_binomialMatrix_map hDataZ _)


end ZetaTheory.ProjectiveLineShells.LevelOneEnergyBound
