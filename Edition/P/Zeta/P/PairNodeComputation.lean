/- Reading edition
Proves graded and constant tables are monotone and decreasing, graded tables plus
reversals give constant tables, and a family supported on two nodes interpolates to the
constant finite shell.
-/

module

public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.E.ExtendedFiltrationForCofiniteBlocks
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.P.PScaledTransvectionInvariance
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.ZeroEstimates.P.PartitionedFiltrationConstructionAndDegree
public import P.PrimeCoordinates.S.SupportFiberLimitPropertiesPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.PairNodeComputation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def pairOnlyFamily (U : Set ℝ) (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then nodeShellPoint S n (descendingProfileFamily r n (indicatorWeight U)) Z (ℓ v) else 0


omit [Fact p.Prime] [W.IsDense] in
private theorem graded_table_dominated (γ : ℝ → ℝ≥0) : isModuliDominated p (descendingProfileFamily r n γ) := by
  intro i j μ _
  simp only [descendingProfileFamily, Pi.smul_apply]
  exact nsmul_le_nsmul_left zero_le (by simp; omega)

omit [Fact p.Prime] [W.IsDense] in
private theorem constant_table_dominated (γ : ℝ → ℝ≥0) : isModuliDominated p (constantProfileFamily r n γ) := by
  intro _ j μ _
  simp [constantProfileFamily]

omit [Fact p.Prime] [W.IsDense] in
private theorem constant_table_increasing (γ : ℝ → ℝ≥0) : isRowIncreasing p (constantProfileFamily r n γ) := by
  intro _ j μ _
  simp [constantProfileFamily]

private theorem decreasingProfile_nsmul {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (k : ℕ) : ZeroEstimates.IsDecreasingProfile n (k • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨k • B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa [Pi.smul_apply] using (hm m).const_smul k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hB m μ) k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hd m μ) k
  · simp [hz m hm']

private theorem graded_table_decreasing (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) :
    IsDecreasingTable n (descendingProfileFamily r n (indicatorWeight U)) := fun _ =>
  decreasingProfile_nsmul (ZeroEstimates.Cone.ProjectiveApproximation.isDecreasingProfile_of_subwindow hW hUo.measurableSet hUI le_rfl) _

private theorem constant_table_decreasing (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p) :
    IsDecreasingTable n (constantProfileFamily r n (indicatorWeight U)) := fun _ =>
  decreasingProfile_nsmul (ZeroEstimates.Cone.ProjectiveApproximation.isDecreasingProfile_of_subwindow hW hUo.measurableSet hUI le_rfl) _

private theorem graded_add_rev_eq_constant (γ : ℝ → ℝ≥0) : descendingProfileFamily r n γ + descendingProfileFamily r n γ ∘ Fin.rev = constantProfileFamily r n γ := by
  funext i
  simp only [Pi.add_apply, Function.comp_apply, descendingProfileFamily, constantProfileFamily, Fin.val_rev, ← add_nsmul]
  congr 1
  have := i.isLt
  omega

private theorem rev_add_graded_eq_constant (γ : ℝ → ℝ≥0) : descendingProfileFamily r n γ ∘ Fin.rev + descendingProfileFamily r n γ = constantProfileFamily r n γ := by
  funext i
  simp only [Pi.add_apply, Function.comp_apply, descendingProfileFamily, constantProfileFamily, Fin.val_rev, ← add_nsmul]
  congr 1
  have := i.isLt
  omega


omit [Fact p.Prime] [W.IsDense] in
private theorem binomial_matrix_int_cast_zero (x : Fin (r + 1) → ZMod (p ^ n)) : binomialMatrix ((0 : ℤ) : ZMod (p ^ n)) x = x := by
  simp [binomialMatrix, pascalShiftMatrix_zero]

private theorem cone_add_table {a b : ProfileFamily r} (ha : IsDecreasingTable n a) (hb : IsDecreasingTable n b)
    {F : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hF : Uniform2 F) :
    ZeroEstimates.Cone.coneSum2 S n (a + b) F = ZeroEstimates.Cone.coneSum2 S n a F ⊞₂ ZeroEstimates.Cone.coneSum2 S n b F := by
  have h := nodeShellPoint_add S ha hb hF (some 0)
  simp only [nodeShellPoint, finiteShellPoint, binomial_matrix_int_cast_zero] at h
  exact h

private theorem cone_graded_add_rev (hW : ZeroEstimates.StandardWindowConventions) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p)
    {F : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hF : Uniform2 F) :
    ZeroEstimates.Cone.coneSum2 S n (descendingProfileFamily r n (indicatorWeight U)) F ⊞₂ ZeroEstimates.Cone.coneSum2 S n (descendingProfileFamily r n (indicatorWeight U) ∘ Fin.rev) F =
        ZeroEstimates.Cone.coneSum2 S n (constantProfileFamily r n (indicatorWeight U)) F ∧
      ZeroEstimates.Cone.coneSum2 S n (descendingProfileFamily r n (indicatorWeight U) ∘ Fin.rev) F ⊞₂ ZeroEstimates.Cone.coneSum2 S n (descendingProfileFamily r n (indicatorWeight U)) F =
        ZeroEstimates.Cone.coneSum2 S n (constantProfileFamily r n (indicatorWeight U)) F := by
  have hU := graded_table_decreasing (n := n) (r := r) hW hUo hUI
  have hRevValid2 : IsDecreasingTable n (descendingProfileFamily r n (indicatorWeight U) ∘ Fin.rev) := fun i => hU (Fin.rev i)
  constructor
  · rw [← cone_add_table S hU hRevValid2 hF, graded_add_rev_eq_constant]
  · rw [← cone_add_table S hRevValid2 hU hF, rev_add_graded_eq_constant]

open Matrix in
private theorem nodeShellPoint_graded_pair_sum (hW : ZeroEstimates.StandardWindowConventions) (hDataZ : Uniform2 Z) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ admissibleWindow p)
    {u v : IntegralProjectivePoint} (huv : u.weightLevelSet p ≠ v.weightLevelSet p) :
    nodeShellPoint S n (descendingProfileFamily r n (indicatorWeight U)) Z u ⊞₂ nodeShellPoint S n (descendingProfileFamily r n (indicatorWeight U)) Z v = finiteShellPoint S n (constantProfileFamily r n (indicatorWeight U)) Z 0 := by
  have hU := graded_table_decreasing (n := n) (r := r) hW hUo hUI
  have hRevValid2 : IsDecreasingTable n (descendingProfileFamily r n (indicatorWeight U) ∘ Fin.rev) := fun i => hU (Fin.rev i)
  have hV := constant_table_decreasing (n := n) (r := r) hW hUo hUI
  have hfU := graded_table_dominated (p := p) (r := r) (n := n) (indicatorWeight U)
  have hfUAux := Rational2.rev_increasing_of_dominated hfU
  rcases u with _ | a <;> rcases v with _ | b
  · exact absurd rfl huv
  ·
    obtain ⟨T₂, h1, hTUnit, hTwoMLeT⟩ := one_eq_triangular_mul_pascal r (b : ZMod (p ^ n))
    have hF := Rational2.nondegenerate_binomialMatrix_map hDataZ (b : ZMod (p ^ n))
    have eZ : Z = fun ω => T₂ *ᵥ binomialMatrix (b : ZMod (p ^ n)) (Z ω) := by
      funext ω
      rw [binomialMatrix, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]
    have hx : nodeShellPoint S n (descendingProfileFamily r n (indicatorWeight U)) Z none =
        ZeroEstimates.Cone.coneSum2 S n (descendingProfileFamily r n (indicatorWeight U) ∘ Fin.rev) fun ω => binomialMatrix (b : ZMod (p ^ n)) (Z ω) := by
      show ZeroEstimates.Cone.coneSum2 S n (descendingProfileFamily r n (indicatorWeight U) ∘ Fin.rev) Z = _
      conv_lhs => rw [eZ]
      exact cone_invariant_upper_triangular S hRevValid2 hfUAux hTUnit hTwoMLeT hF
    rw [hx]
    show _ ⊞₂ ZeroEstimates.Cone.coneSum2 S n (descendingProfileFamily r n (indicatorWeight U)) (fun ω => binomialMatrix (b : ZMod (p ^ n)) (Z ω)) = _
    rw [(cone_graded_add_rev S hW hUo hUI hF).2]
    exact finiteShellPoint_eq_zero_of_increasing S hV (constant_table_increasing _) hDataZ b
  ·
    obtain ⟨T₂, h1, hTUnit, hTwoMLeT⟩ := one_eq_triangular_mul_pascal r (a : ZMod (p ^ n))
    have hF := Rational2.nondegenerate_binomialMatrix_map hDataZ (a : ZMod (p ^ n))
    have eZ : Z = fun ω => T₂ *ᵥ binomialMatrix (a : ZMod (p ^ n)) (Z ω) := by
      funext ω
      rw [binomialMatrix, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]
    have hx : nodeShellPoint S n (descendingProfileFamily r n (indicatorWeight U)) Z none =
        ZeroEstimates.Cone.coneSum2 S n (descendingProfileFamily r n (indicatorWeight U) ∘ Fin.rev) fun ω => binomialMatrix (a : ZMod (p ^ n)) (Z ω) := by
      show ZeroEstimates.Cone.coneSum2 S n (descendingProfileFamily r n (indicatorWeight U) ∘ Fin.rev) Z = _
      conv_lhs => rw [eZ]
      exact cone_invariant_upper_triangular S hRevValid2 hfUAux hTUnit hTwoMLeT hF
    rw [hx]
    show ZeroEstimates.Cone.coneSum2 S n (descendingProfileFamily r n (indicatorWeight U)) (fun ω => binomialMatrix (a : ZMod (p ^ n)) (Z ω)) ⊞₂ _ = _
    rw [(cone_graded_add_rev S hW hUo hUI hF).1]
    exact finiteShellPoint_eq_zero_of_increasing S hV (constant_table_increasing _) hDataZ a
  ·
    have hab : ((a : ℤ) : ZMod p) ≠ (b : ZMod p) := fun h => huv (by simp [IntegralProjectivePoint.weightLevelSet, h])
    obtain ⟨C, T₁, T₂, hC, h1, h2, hFirst, hSecond, hTUnit, hTwoMLeT⟩ :=
      pascalShiftMatrix_triangular_factor r (a : ZMod (p ^ n)) (b : ZMod (p ^ n)) (ScaledTransvectionInvariance.is_unit_sub_of_ne_mod_prime hab)
    have hF := Rational2.nondegenerate_mul_vec_of_is_unit_det hDataZ hC
    have hBinomB : (fun ω => binomialMatrix (b : ZMod (p ^ n)) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [binomialMatrix, h1, Matrix.mulVec_mulVec]
    have hBinomRevA : (fun ω => binomialMatrix (a : ZMod (p ^ n)) (Z ω) ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [Matrix.mulVec_mulVec, ← h2]
      rfl
    have hConeEq : nodeShellPoint S n (descendingProfileFamily r n (indicatorWeight U)) Z (some b) = ZeroEstimates.Cone.coneSum2 S n (descendingProfileFamily r n (indicatorWeight U)) fun ω => C *ᵥ Z ω := by
      show ZeroEstimates.Cone.coneSum2 S n (descendingProfileFamily r n (indicatorWeight U)) (fun ω => binomialMatrix (b : ZMod (p ^ n)) (Z ω)) = _
      rw [hBinomB]
      exact cone_invariant_lower_triangular S hU hfU hFirst hSecond hF
    have xa : nodeShellPoint S n (descendingProfileFamily r n (indicatorWeight U)) Z (some a) =
        ZeroEstimates.Cone.coneSum2 S n (descendingProfileFamily r n (indicatorWeight U) ∘ Fin.rev) fun ω => C *ᵥ Z ω := by
      show ZeroEstimates.Cone.coneSum2 S n (descendingProfileFamily r n (indicatorWeight U)) (fun ω => binomialMatrix (a : ZMod (p ^ n)) (Z ω)) = _
      rw [Rational2.cone_sum_rev_eq S hU (Rational2.nondegenerate_binomialMatrix_map hDataZ _), hBinomRevA]
      exact cone_invariant_upper_triangular S hRevValid2 hfUAux hTUnit hTwoMLeT hF
    rw [xa, hConeEq, (cone_graded_add_rev S hW hUo hUI hF).2, ← cone_invariant_lower_triangular S hV (constant_table_dominated _) hFirst hSecond hF, ← hBinomB]
    exact finiteShellPoint_eq_zero_of_increasing S hV (constant_table_increasing _) hDataZ b

omit [W.IsDense] in
private theorem fibreInterp_two_support {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {z : OnePoint (ZMod p) → M.F} {v₁ v₂ : OnePoint (ZMod p)}
    (h₁₂ : v₁ ≠ v₂) {N : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∈ N) (h₂ : v₂ ∈ N)
    (h0 : ∀ v ∈ N, v ≠ v₁ → v ≠ v₂ → z v = 0) (s : OnePoint (ZMod p)) :
    fibreInterp p N z s = z v₁ ⊞₂ z v₂ := by
  classical
  unfold fibreInterp
  have hinj := (embed2 (K := PrimeFieldClosure p) p).injective
  have hg : ∀ v, z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 p v)) = z v := fun v => by
    rw [Function.leftInverse_invFun hinj v]
  rw [supportFiberLimit_subset_zero (p := p) (z := fun w => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) w)) (s := embed2 p s)
    (N := {embed2 p v₁, embed2 p v₂}) (N' := N.map (embed2 p)) ?_ ?_]
  · rw [supportFiberLimit_pair (p := p) (z := fun w => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) w)) (s := embed2 p s)
      (hinj.ne h₁₂)]
    simp only [hg]
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_map_of_mem _ h₁
    · exact Finset.mem_map_of_mem _ h₂
  · intro w hw hwn
    obtain ⟨v, hvMem, rfl⟩ := Finset.mem_map.1 hw
    rw [hg]
    refine h0 v hvMem (fun e => hwn ?_) (fun e => hwn ?_) <;> simp [e]

open Classical in
theorem fibreInterp_pairOnly_eq (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hDataZ : Uniform2 Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ admissibleWindow p) {lam : ℝ≥0} (hLamSpec : withinBounds p (indicatorWeight U) lam) {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))}
    (h₁ : v₁ ∉ K) (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (hℓ : ∀ v, (ℓ v).weightLevelSet p = v)
    (s : OnePoint (ZMod p)) :
    fibreInterp p (insert v₁ (insert v₂ K)) (pairOnlyFamily S U Z v₁ v₂ ℓ) s = finiteShellPoint S n (constantProfileFamily r n (indicatorWeight U)) Z 0 := by
  have hOtherZero : ∀ v ∈ insert v₁ (insert v₂ K), v ≠ v₁ → v ≠ v₂ → pairOnlyFamily S U Z v₁ v₂ ℓ v = 0 :=
    fun v _ e1 e2 => by simp [pairOnlyFamily, e1, e2]
  rw [fibreInterp_two_support h₁₂ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hOtherZero s]
  have e1 : pairOnlyFamily S U Z v₁ v₂ ℓ v₁ = nodeShellPoint S n (descendingProfileFamily r n (indicatorWeight U)) Z (ℓ v₁) := by simp [pairOnlyFamily]
  have e2 : pairOnlyFamily S U Z v₁ v₂ ℓ v₂ = nodeShellPoint S n (descendingProfileFamily r n (indicatorWeight U)) Z (ℓ v₂) := by simp [pairOnlyFamily]
  rw [e1, e2]
  exact nodeShellPoint_graded_pair_sum S hW hDataZ hUo hUI (by rw [hℓ, hℓ]; exact h₁₂)

end ZetaTheory.ProjectiveLineShells.PairNodeComputation
