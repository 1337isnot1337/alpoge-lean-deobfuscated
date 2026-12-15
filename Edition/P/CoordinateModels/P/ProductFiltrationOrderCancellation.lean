/- Reading edition
Proves that products preserve equivariance, symmetry and order, then uses stabilizer
projections to recover an order comparison between the first factors.
-/

module

public import P.PrimeCoordinates.G.GrowthLiftFibreInterpolation
import P.PrimeCoordinates.I.IndependenceAndGridBoundaryShifts

@[expose] public section

open Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.LevelFunctionOrder
open MetricCone PrimeCoordinates EquivariantIndependence
variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

def eq_zero_of_zsmul_eq_zero (x : (SampleDomain → Γ) → W.M.F) (y : (SampleDomain → Δ) → W.M.F) (E : SampleDomain → Γ × Δ) : W.M.F :=
  x (fun ω => (E ω).1) ⊞₂ y fun ω => (E ω).2

theorem nondegenerate_pair_interchange {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {A : SampleDomain → Γ} {B : SampleDomain → Δ} {A' : SampleDomain → Γ'} {B' : SampleDomain → Δ'}
    (h : Uniform2 (pair2 (pair2 A B) (pair2 A' B'))) :
    Uniform2 (pair2 (pair2 A A') (pair2 B B')) := h.comp (uniform_fibers_equiv (Equiv.prodProdProdComm _ _ _ _))

variable {x x' : (SampleDomain → Γ) → W.M.F} {y y' : (SampleDomain → Δ) → W.M.F}
theorem eqv_product (hx : Eqv x) (hy : Eqv y) : Eqv (eq_zero_of_zsmul_eq_zero x y) := fun g E hE => by
  have u : Uniform2 (pair2 (fun ω => (E ω).1) fun ω => (E ω).2) := hE
  rw [eq_zero_of_zsmul_eq_zero, smul_box2, hx g _ u.toPaired, hy g _ u.snd]
  rfl

section Limits
variable [AddCommGroup Γ]
theorem le_of_tendsto2 {xs : ℕ → (SampleDomain → Γ) → W.M.F} (h : ∀ n, Le (xs n) x')
    (lim : ∀ E, Uniform2 E → Tendsto (fun n => xs n E) atTop (𝓝 (x E))) : Le x x' := fun E E' hE => by
  have box : ∀ L, Uniform2 L → Tendsto (fun n => xs n L ⊞₂ x' E') atTop (𝓝 (x L ⊞₂ x' E')) := fun L hL => by
    simpa only [Function.comp_def] using
      (continuous_box.tendsto (x L, x' E')).comp ((lim L hL).prodMk_nhds tendsto_const_nhds)
  exact tendsto_nhds_unique (box _ (hE.pair_add_function_of_snd id).toPaired) ((box E hE.toPaired).congr fun n => (h n E E' hE).symm)
theorem le_of_smul_le_smul {c : ℝ≥0} (hc : c ≠ 0) (h : Le (fun E => c • x E) fun E => c • x' E) : Le x x' := by
  simpa only [inv_smul_smul₀ hc] using h.smul c⁻¹
theorem le_congr_right {x'' : (SampleDomain → Γ) → W.M.F} (h : Le x x') (e : ∀ E, Uniform2 E → x' E = x'' E) : Le x x'' :=
  fun E E' hE => e E' hE.snd ▸ h E E' hE
variable [AddCommGroup Δ]
theorem le_comp_addEquiv (e : Δ ≃+ Γ) (h : Le x x') : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E) := fun E E' hE => by
  simpa only [Function.comp_def, map_add] using
    h (e ∘ E) (e ∘ E') (hE.comp (uniform_fibers_equiv (e.toEquiv.prodCongr e.toEquiv)))
theorem le_of_comp_addEquiv (e : Δ ≃+ Γ) (h : Le (fun E => x (e ∘ E)) fun E => x' (e ∘ E)) : Le x x' := by
  simpa only [Function.comp_def, AddEquiv.apply_symm_apply] using le_comp_addEquiv e.symm h
end Limits

variable [W.IsDense]
theorem inFixedPolar_box_of_nondegenerate (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) {A : SampleDomain → Γ} {B : SampleDomain → Δ} (u : Uniform2 (pair2 A B)) : InFixedPolar (x A ⊞₂ y B) :=
  (invariantPart_and_polar_box_of_indep u.linear_independent_of_cover (hx.outputNode _ u.toPaired) (hx.eqv.perm_apply_eq_of_fixes_torsion u.toPaired) (hy.eqv.perm_apply_eq_of_fixes_torsion u.snd)).2 (hy.outputNode _ u.snd)
theorem symmetric_product (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) : EquivariantPolarFamily (eq_zero_of_zsmul_eq_zero x y) :=
  ⟨eqv_product hx.eqv hy.eqv, fun E hE => inFixedPolar_box_of_nondegenerate hx hy (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE⟩

theorem box_interchange_of_nondegenerate (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hx' : Eqv x') (hy' : Eqv y') {A A' : SampleDomain → Γ} {B B' : SampleDomain → Δ}
    (h : Uniform2 (pair2 (pair2 A B) (pair2 A' B'))) :
    (x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B') = (x A ⊞₂ x' A') ⊞₂ (y B ⊞₂ y' B') := by
  obtain ⟨u, u', ind⟩ := nondegenerate_pair_iff.1 h
  exact (indep_product_formulas ind (hx.outputNode _ u.toPaired) (hy.outputNode _ u.snd) (inFixedPolar_box_of_nondegenerate hx hy u)
    ((hx.eqv.perm_apply_eq_of_fixes_torsion u.toPaired).mono (fst_factors_through_pair A B)) ((hy.eqv.perm_apply_eq_of_fixes_torsion u.snd).mono (snd_factors_through_pair A B))
    ((hx'.perm_apply_eq_of_fixes_torsion u'.toPaired).mono (fst_factors_through_pair A' B')) ((hy'.perm_apply_eq_of_fixes_torsion u'.snd).mono (snd_factors_through_pair A' B'))).2.2.symm

variable [AddCommGroup Γ] [AddCommGroup Δ]
theorem product_mono (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hx' : Eqv x') (hy' : Eqv y') (h₁ : Le x x') (h₂ : Le y y') :
    Le (eq_zero_of_zsmul_eq_zero x y) (eq_zero_of_zsmul_eq_zero x' y') := fun E E' hE => by
  have cross := nondegenerate_pair_interchange (A := fun ω => (E ω).1) (B := fun ω => (E ω).2) hE
  refine (box_interchange_of_nondegenerate hx hy hx' hy' (hE.pair_add_function_of_snd id)).trans (.trans ?_ (box_interchange_of_nondegenerate hx hy hx' hy' hE).symm)
  exact congrArg₂ (· ⊞₂ ·) (h₁ _ _ cross.toPaired) (h₂ _ _ cross.snd)

omit [AddCommGroup Γ] [AddCommGroup Δ] in
theorem stabilizerProj_product_box (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hx' : Eqv x') (hy' : EquivariantPolarFamily y') {A A' : SampleDomain → Γ} {B B' : SampleDomain → Δ}
    (h : Uniform2 (pair2 (pair2 A B) (pair2 A' B'))) :
    stabilizerProj (pair2 A A') ((x A ⊞₂ y B) ⊞₂ (x' A' ⊞₂ y' B')) = x A ⊞₂ x' A' := by
  have cross := nondegenerate_pair_interchange h
  have fix : Invariant2 (pair2 A A') (x A ⊞₂ x' A') := (eqv_product hx.eqv hx').perm_apply_eq_of_fixes_torsion cross.toPaired
  have fix' : Invariant2 (pair2 B B') (y B ⊞₂ y' B') := (eqv_product hy.eqv hy'.eqv).perm_apply_eq_of_fixes_torsion cross.snd
  rw [box_interchange_of_nondegenerate hx hy hx' hy'.eqv h, box_comm,
    proj_box_eq_of_indep cross.linear_independent_of_cover.symm (factors_through_self _) (inFixedPolar_box_of_nondegenerate hy hy' cross.snd) fix' fix]
  exact CompleteCATZeroSpace.proj_eq_self ((stabilizer_fixed_closed_subcone _).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2) fix

omit [Fintype Γ] [W.IsDense] in
theorem stabilizerProj_add_left (A A' : SampleDomain → Γ) (u : W.M.F) : stabilizerProj (pair2 (fun ω => A ω + A' ω) A') u = stabilizerProj (pair2 A A') u :=
  stabilizer_proj_eq_of_mutual_dep (determined_comp (fun c : Γ × Γ => (c.1 + c.2, c.2)) (pair2 A A')) (fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ e₂.symm))) e₂) u

theorem le_left_of_product_le (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) (hx' : Eqv x') (hy' : EquivariantPolarFamily y') (h : Le (eq_zero_of_zsmul_eq_zero x y) (eq_zero_of_zsmul_eq_zero x' y')) :
    Le x x' := fun A A' hA => by
  obtain ⟨B, hB, ind⟩ := exists_nondegenerate_indep (Δ × Δ) hA.1
  have all : Uniform2 (pair2 (pair2 A fun ω => (B ω).1) (pair2 A' fun ω => (B ω).2)) :=
    nondegenerate_pair_interchange (nondegenerate_pair_iff.2 ⟨hA, (hB :), ind.symm⟩ : Uniform2 (pair2 (pair2 A A') B))
  have hPairSumProp : Uniform2 (pair2 (pair2 (fun ω => A ω + A' ω) fun ω => (B ω).1 + (B ω).2) (pair2 A' fun ω => (B ω).2)) :=
    all.pair_add_function_of_snd id
  rw [← stabilizerProj_product_box hx hy hx' hy' all, ← stabilizerProj_product_box hx hy hx' hy' hPairSumProp, stabilizerProj_add_left]
  have fixed := h _ _ all
  exact congrArg (stabilizerProj (pair2 A A')) fixed

end AuxiliaryTheory.CoordinateModels.LevelFunctionOrder
