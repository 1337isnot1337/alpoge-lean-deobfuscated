/- Reading edition
Shows that relations are preserved by embeddings into ℂ and force vanishing of low-degree
polynomials vanishing on the cone. Combines this with closure results to characterize
theta null vectors by finitely many relations.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension
import P.AdditionalResults.C.ClosednessOfThetaNullCone
import P.AdditionalResults.T.ThetaNullImmersionAndDerivatives
import P.AdditionalResults.B.BoundedDiagonalSumIndices
import P.AdditionalResults.Z.ZariskiClosureOfAnalyticImage
import P.AdditionalResults.C.ComputableMonotoneMajorantsPart2
import P.AdditionalResults.B.BoundedRelationsFromDimensionGrowth

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K Torsion5 AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K.IsFormulaDefinable

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem relations_map_ringHom {k : Type} [Field k] (e : k →+* ℂ) {ζ : k} {D : ℕ} {y : LayeredIndex (Fin g) r → k} (h : SatisfiesThetaRelations ζ D ⊤ y) :
    SatisfiesThetaRelations (e ζ) D ⊤ fun b => e (y b) := by
  intro l hl x hx
  let _ := e.toAlgebra
  let B := Basis.ofVectorSpace k ℂ
  have R : ∀ (m : Fin l → LayeredIndex (Fin g) r) M, row m (e ζ) M = e (row m ζ M) := fun m M => by
    simp only [row, map_sum, map_zpow₀]
  have L : ∀ (a : (Fin l → LayeredIndex (Fin g) r) → k) i,
      B.repr (∑ m, x m * e (a m)) i = ∑ m, B.repr (x m) i * a m := fun a i => by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, show e (a m) * x m = a m • x m from (Algebra.smul_def _ _).symm, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simp only [← map_prod]
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  rw [L, map_zero]
  refine h l hl _ fun M k => ?_
  have := hx M k
  simp only [R] at this
  rw [← L, this, map_zero, Finsupp.zero_apply]

open MvPolynomial in
theorem eval_eq_zero_of_relations (z : r ≠ 0) {D : ℕ} {y : LayeredIndex (Fin g) r → ℂ} (h : SatisfiesThetaRelations (ex (1 / r ^ 2)) D ⊤ y)
    {Q : MvPolynomial (LayeredIndex (Fin g) r) ℂ} (d : Q.totalDegree ≤ D) (q : ∀ v ∈ thetaNullCone g r, eval v Q = 0) :
    eval y Q = 0 := by
  rw [← sum_homogeneousComponent Q, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨x, hx⟩ := (Model4.H.exists_homogeneous_eval_iff_exists_sum_prod id (fun v => eval v (homogeneousComponent l Q)) l).1
    ⟨_, homogeneousComponent_isHomogeneous l Q, fun _ => rfl⟩
  refine (hx y).trans (h l ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans d) x fun M _ =>
    (sum_theta_eq_zero_iff z x).1 (fun Ω s => (hx (thetaNullVector r Ω)).symm.trans (ThetaFunctions.PolynomialRelations.homogeneous_eval_zero_of_line_zero (fun c => ?_) l)) M)
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (f := fun c : ℂ => eval (c • thetaNullVector r Ω) Q)
    (g := fun _ => 0) ((continuous_eval Q).comp (by fun_prop)) continuous_const fun c k => ?_) c
  exact q _ ⟨Ω, c, s, k, rfl⟩

open MvPolynomial in
theorem mem_cone_of_relations (d : 8 ∣ r) (z : r ≠ 0) {D : ℕ} (D₁ : 1 ≤ D)
    (rel : ∀ L : Fin (finrank ℂ (SymParamSpace g) + 1) → LayeredIndex (Fin g) r → ℂ, ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ D ∧ ∀ v ∈ thetaNullCone g r, eval (fun j => L j ⬝ᵥ v) Q = 0) {y : LayeredIndex (Fin g) r → ℂ}
    (p : HoldsOnEveryCoset (y · ≠ 0)) (h : SatisfiesThetaRelations (ex (1 / r ^ 2)) D ⊤ y) : y ∈ thetaNullCone g r := by
  obtain ⟨o, c, u₀, s₀⟩ := siegel_coords_open_connected (g := g)
  have im := fun u (s : u ∈ {u : SymParamSpace g | CellAssignment (toMatrix3 u)}) => thetaNullMap_fderiv_injective ((by norm_num : 4 ∣ 8).trans d) z s
  have mem : ∀ u ∈ {u : SymParamSpace g | CellAssignment (toMatrix3 u)}, scaledThetaVector r u ∈ thetaNullCone g r := fun u s => image_eq_thetaNullCone ▸ ⟨u, s, rfl⟩
  obtain ⟨I, hIProp, hI⟩ := ThetaFunctions.PolynomialRelations.exists_prime_vanishing_ideal o c ⟨u₀, s₀⟩ (analyticOnNhd_thetaNullMap (r := r))
  obtain ⟨w, hw⟩ := ThetaFunctions.PolynomialRelations.exists_independent_coords_of_injective_fderiv (analyticOnNhd_thetaNullMap u₀ s₀) (im u₀ s₀)
  have a := ThetaFunctions.PolynomialRelations.extend_local_condition hIProp D₁ (X ∘ w) (fun Q q => hw Q (Filter.mem_of_superset (o.mem_nhds s₀) fun u s =>
    (hI _).1 (by rwa [rename_eq_aeval]) u s)) (fun L => by
      obtain ⟨Q, q₀, q₁, q⟩ := rel L
      refine ⟨Q, q₀, q₁, (hI _).2 fun u s => ?_⟩
      rw [eval_aeval_eq_eval2]
      simpa [dotProduct] using q _ (mem u s)) (x := y) fun Q q k => eval_eq_zero_of_relations z h k (by
        rw [← image_eq_thetaNullCone]
        rintro _ ⟨u, s, rfl⟩
        exact (hI _).1 q u s)
  choose b b₁ b₂ using thetaNull_nonvanishing ((by norm_num : 2 ∣ 8).trans d) z s₀
  refine closure_subset2 d z ?_ p
  rw [← image_eq_thetaNullCone]
  refine exists_defining_polynomials o c analyticOnNhd_thetaNullMap im (fun t => ?_) (x := ∏ i, X (b i)) ⟨u₀, s₀, ?_⟩ (fun v k e => ?_)
    fun P k => a P ((hI P).2 k)
  · obtain ⟨Q, q₀, -, q⟩ := rel fun j => Pi.single (t j) 1
    refine ⟨Q, q₀, fun u s => ?_⟩
    rw [eval_rename]
    simpa [Function.comp_def] using q _ (mem u s)
  · simpa [Finset.prod_eq_zero_iff, scaledThetaVector] using b₂
  · rw [image_eq_thetaNullCone] at k ⊢
    refine closure_subset2 d z k fun i => ⟨b i, b₁ i, ?_⟩
    revert i
    simpa [Finset.prod_eq_zero_iff] using e

theorem thetaNull_torsion_nonvanishing {g r : ℕ} (d : 8 ∣ r) (z : r ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (s : CellAssignment Ω) :
    HoldsOnEveryCoset fun b : LayeredIndex (Fin g) r => thetaChar Ω (withTensor (hpq2 b)) ≠ 0 := thetaNull_nonvanishing ((by norm_num : 2 ∣ 8).trans d) z s

open Model4.H in
theorem exists_computable_relation_degree : ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = ex (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : LayeredIndex (Fin g) r → k, HoldsOnEveryCoset (y · ≠ 0) →
      SatisfiesThetaRelations ζ (D (g + r)) ⊤ y → IsThetaNullValues e y := by
  obtain ⟨A, hAProp, hA⟩ := exists_dimension_bound_theta_polys
  obtain ⟨B, hBProp, hB⟩ := exists_computable_monotone_majorant hAProp
  have q := computable_monotone_id.mul computable_monotone_id
  refine ⟨_, ((q.add (computable_monotone_const 2)).mul (((hBProp.toComputableMonotone.mul (q.add (computable_monotone_const 3))).pow (q.add (computable_monotone_const 1))).add
    (computable_monotone_const 1))).1, fun g r k _ e ζ hZeta d z y p h => ?_⟩
  obtain ⟨Ω, c, s, c₀, t⟩ := mem_cone_of_relations d z (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (fun L => by
    obtain ⟨Q, q₀, q₁, q⟩ := ThetaFunctions.PolynomialRelations.exists_relation_of_dimension_growth (fun u : thetaNullCone g r => u.1) (hA g r ((by norm_num : 2 ∣ 8).trans d) z) L
    refine ⟨Q, q₀, q₁.trans ?_, fun v k => q ⟨v, k⟩⟩
    have : finrank ℂ (SymParamSpace g) ≤ (g + r) * (g + r) + 1 := by
      have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
      simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod, Fintype.card_fin] at this ⊢
      nlinarith
    have b := hB _ _ (le_refl (g + r))
    refine Nat.mul_le_mul (by omega) (Nat.succ_le_succ ((Nat.pow_le_pow_left (Nat.le_succ_of_le
      (Nat.mul_le_mul b (by omega))) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) this))))
    (fun b => (p b).imp fun b' k => ⟨k.1, (map_ne_zero e).2 k.2⟩) (hZeta ▸ relations_map_ringHom e h)
  refine ⟨c⁻¹, Ω, inv_ne_zero c₀, s, fun b => ?_⟩
  rw [congrFun t b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c₀, thetaNullVector]

end diagonalEqualizer.K.IsFormulaDefinable

end
