/- Reading edition
Establishes base change for linear solution spans and functoriality of logarithmic form
evaluations, then constructs translated coordinates whose derivations decompose via
logarithmic form linear combinations and independent parameters.
-/

module
public import P.Consequences.L.LogCotangentSpecializationStatements
public import P.Consequences.C.CommonFieldWithIndependentDerivations
public import P.Consequences.E.EvaluationInjectivityFromDualDerivations
public import P.Consequences.S.SpecialisationOfDifferentialRelations
public import P.Consequences.L.LinearEquationsForExtendedSpans
public import P.Consequences.P.ProjectiveSpecialisationAndTranscendence

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferentialRelationSpecialisation
open MvPolynomial

theorem mem_span_baseChange_of_sum_zero {E K : Type} [Field E] [Field K] [Algebra E K] {g m p : ℕ}
    (e : Fin m → Fin g → E) (lam : Fin p → Fin g → E)
    (hKernelSpan2 : ∀ t : Fin g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    (t : Fin g → K) (ht : ∀ i, ∑ a, lam i a • t a = 0) :
    t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := by
  classical
  obtain ⟨p', hpNeZero, alphaCoeff⟩ := DeriveBaseSpanFromDescent.exists_linear_equations_for_base_change_span (K := K) e
  refine (alphaCoeff t).1 fun i' => ?_
  let functionals : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ a, lam i a • LinearMap.proj a
  let coordFunctional : (Fin g → E) →ₗ[E] E := ∑ a, hpNeZero i' a • LinearMap.proj a
  have hKernelEq : ⨅ i, LinearMap.ker (functionals i) ≤ LinearMap.ker coordFunctional := by
    intro s hs
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hs ⊢
    have hs' : ∀ i, ∑ a, lam i a * s a = 0 := fun i => by simpa [functionals] using hs i
    have hK := (alphaCoeff fun a => algebraMap E K (s a)).2 (DeriveBaseSpanFromDescent.algebra_map_mem_span_of_mem_span (hKernelSpan2 s hs')) i'
    simp only [Algebra.smul_def, ← map_mul, ← map_sum] at hK
    simpa [coordFunctional] using (algebraMap E K).injective (hK.trans (map_zero _).symm)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker hKernelEq)
  have hAlphaEq : ∀ a, hpNeZero i' a = ∑ i, μ i * lam i a := by
    intro a
    have := congrArg (fun F : (Fin g → E) →ₗ[E] E => F (Pi.single a 1)) hμ
    simpa [coordFunctional, functionals, Pi.single_apply] using this.symm
  simp_rw [hAlphaEq, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.smul_sum, ht]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}

theorem sum_value_eq_sum_deriv {E L : Type} [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
    [IsScalarTower k E L] (lam : Fin ω.g → E) (o : Fin (r + 1)) (x : Fin (r + 1) → L) (D : L → L) :
    ∑ a, lam a • ω.value2 a o x D = ∑ l, (∑ a, lam a • aeval x (ω.c a o l)) * D (x l) := by
  simp only [importedLogForms.value2, Finset.smul_sum, Finset.sum_mul, smul_mul_assoc]
  exact Finset.sum_comm

theorem in_chart_map2 {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L')
    {o : Fin (r + 1)} {x : Fin (r + 1) → L} (h : ω.InChart2 o x) : ω.InChart2 o fun l => f (x l) :=
  ⟨h.1, show f (x o) = 1 by rw [h.2.1, map_one], fun i => by rw [SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4, h.2.2 i, map_zero]⟩

theorem value_comp_algHom {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L')
    (a : Fin ω.g) (o : Fin (r + 1)) (x : Fin (r + 1) → L) (D : L → L) (D' : L' → L')
    (h : ∀ l, D' (f (x l)) = f (D (x l))) : ω.value2 a o (fun l => f (x l)) D' = f (ω.value2 a o x D) := by
  simp only [importedLogForms.value2, h, SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4, map_sum, map_mul]

def evalDeriv {E L : Type} [Field E] [Field L] [Algebra E L] (x : L) : Derivation E L L →ₗ[L] L where
  toFun D := D x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem evalDeriv_apply {E L : Type} [Field E] [Field L] [Algebra E L] (x : L) (D : Derivation E L L) :
    evalDeriv x D = D x := rfl

theorem sum_smul_derivation_apply {E L : Type} [Field E] [Field L] [Algebra E L] {m : ℕ} (c : Fin m → L)
    (D : Fin m → Derivation E L L) (x : L) : (∑ j, c j • D j) x = ∑ j, c j * D j x := by
  rw [← evalDeriv_apply, map_sum]
  rfl

theorem sum_value_eq_zero_comp_algHom {E K K₂ : Type} [Field E] [CharZero E] [Field K] [Field K₂] [Algebra k E]
    [Algebra E K] [Algebra k K] [IsScalarTower k E K] [Algebra E K₂] [Algebra k K₂] [IsScalarTower k E K₂]
    (i' : K →ₐ[E] K₂) (lam : Fin ω.g → E) {o : Fin (r + 1)} {β : Fin (r + 1) → K}
    (h1 : ∀ D : Derivation E K K, ∑ a, lam a • ω.value2 a o β D = 0) (D : Derivation E K₂ K₂) :
    ∑ a, lam a • ω.value2 a o (fun l => i' (β l)) D = 0 := by
  obtain ⟨h, -, hhSpec⟩ := exists_denominators_for_deriv_relations (E := E) β
  have hAevalComm : ∀ q : MvPolynomial (Fin (r + 1)) k, aeval (fun l => i' (β l)) q = i' (aeval β q) := fun q =>
    SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (i'.restrictScalars k) β q
  let a : Fin (r + 1) → (⊤ : Subalgebra E K) := fun l => ⟨∑ a, lam a • aeval β (ω.c a o l), trivial⟩
  have ha : ∀ D₀ : Derivation E K K, ∑ l, (a l : K) * D₀ (β l) = 0 := fun D₀ =>
    (sum_value_eq_sum_deriv lam o β D₀).symm.trans (h1 D₀)
  have := hhSpec ⊤ (fun _ => trivial) (fun _ => trivial) a ha K₂ (i'.comp Subalgebra.topEquiv.toAlgHom) D
  rw [sum_value_eq_sum_deriv]
  simpa [a, hAevalComm, map_sum] using this

theorem exists_derivation_coord_decomposition {E K₂ : Type} [Field E] [Field K₂] [Algebra k E] [Algebra k K₂] [Algebra E K₂]
    [IsScalarTower k E K₂] {m p m' : ℕ} (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E)
    (hKernelSpan2 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    (o' : Fin (r + 1)) (z' : Fin (r + 1) → K₂) (σ : Fin m' → Fin (r + 1)) (D' : Fin m → Derivation E K₂ K₂)
    (hKernelEq : ∀ D : Derivation E K₂ K₂, (∀ a, ω.value2 a o' z' D = 0) → ∀ l, D (z' l) = 0)
    (hValueEq12 : ∀ j a, ω.value2 a o' z' (D' j) = -algebraMap E K₂ (e j a))
    (hσ : ∀ α : Fin m → K₂, (∀ s, ∑ j, α j * D' j (z' (σ s)) = 0) → ∀ l, ∑ j, α j * D' j (z' l) = 0)
    (l : Fin (r + 1)) :
    ∃ (A : Fin p → K₂) (B : Fin m' → K₂), ∀ D : Derivation E K₂ K₂,
      D (z' l) = ∑ j, A j * ∑ a, lam j a • ω.value2 a o' z' D + ∑ s, B s * D (z' (σ s)) := by
  classical
  let derivForm : Fin ω.g → Derivation E K₂ K₂ →ₗ[K₂] K₂ := fun a => ∑ l, aeval z' (ω.c a o' l) • evalDeriv (z' l)
  have hValueEq5 : ∀ a D, derivForm a D = ω.value2 a o' z' D := fun a D => by
    simp [derivForm, evalDeriv_apply, importedLogForms.value2, smul_eq_mul]
  let θ : Fin p → Derivation E K₂ K₂ →ₗ[K₂] K₂ := fun j => ∑ a, algebraMap E K₂ (lam j a) • derivForm a
  have hθ : ∀ j D, θ j D = ∑ a, lam j a • ω.value2 a o' z' D := fun j D => by
    simp [θ, hValueEq5, Algebra.smul_def]
  let functionals : Fin p ⊕ Fin m' → Derivation E K₂ K₂ →ₗ[K₂] K₂ := Sum.elim θ fun s => evalDeriv (z' (σ s))
  have key : evalDeriv (z' l) ∈ Submodule.span K₂ (Set.range functionals) := by
    refine mem_span_of_iInf_ker_le_ker fun D hD => ?_
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hD
    have hLamValueZero : ∀ j, ∑ a, lam j a • ω.value2 a o' z' D = 0 := fun j => (hθ j D).symm.trans (hD (Sum.inl j))
    obtain ⟨α', hα'⟩ := (Submodule.mem_span_range_iff_exists_fun K₂).1
      (mem_span_baseChange_of_sum_zero e lam hKernelSpan2 (fun a => ω.value2 a o' z' D) hLamValueZero)
    have hDerivRelation : ∀ l, D (z' l) + ∑ j, α' j * D' j (z' l) = 0 := by
      have hk := hKernelEq (D + ∑ j, α' j • D' j) fun a => by
        rw [← hValueEq5 a, map_add, map_sum]
        simp only [map_smul]
        simp only [hValueEq5, hValueEq12, smul_eq_mul, mul_neg, Finset.sum_neg_distrib]
        have h3 := congrFun hα' a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h3
        rw [← h3, add_neg_cancel]
      intro l
      have h := hk l
      rwa [Derivation.add_apply, sum_smul_derivation_apply] at h
    have hs : ∀ s, ∑ j, α' j * D' j (z' (σ s)) = 0 := fun s => by
      have h := hDerivRelation (σ s)
      rwa [show D (z' (σ s)) = 0 from hD (Sum.inr s), zero_add] at h
    rw [LinearMap.mem_ker, evalDeriv_apply]
    have h := hDerivRelation l
    rwa [hσ α' hs l, add_zero] at h
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K₂).1 key
  refine ⟨fun j => c (Sum.inl j), fun s => c (Sum.inr s), fun D => ?_⟩
  have hApplyD := congrArg (fun F : Derivation E K₂ K₂ →ₗ[K₂] K₂ => F D) hc
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, Fintype.sum_sum_type, functionals,
    Sum.elim_inl, Sum.elim_inr, hθ, evalDeriv_apply, smul_eq_mul] at hApplyD
  exact hApplyD.symm

theorem exists_limit_of_approx (hρ : Homogeneous2 ρ) (G : ω.importedGroupLaw) (hStable19 : ω.Spanning2)
    {E K K₀ : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field K] [Field K₀] [Algebra k E] [Algebra E K]
    [Algebra k K] [IsScalarTower k E K] [Algebra E K₀] [Algebra k K₀] [IsScalarTower k E K₀]
    {m p : ℕ} (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E)
    (hKernelSpan2 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e))
    {o : Fin (r + 1)} {β : Fin (r + 1) → K} (hβ : ω.InChart2 o β)
    (h1 : ∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.value2 a o β D = 0)
    (h2 : ∀ j, ∃ D : Derivation E K K, ∀ a, ω.value2 a o β D = algebraMap E K (e j a))
    {chartIndex4 : Fin (r + 1)} {ζ : Fin (r + 1) → K₀} (hζ : ω.InChart2 chartIndex4 ζ) :
    ∃ (K₂ : Type) (_ : Field K₂) (_ : Algebra k K₂) (_ : Algebra E K₂) (_ : IsScalarTower k E K₂)
      (i : K₀ →ₐ[E] K₂) (β₂ z' : Fin (r + 1) → K₂) (o' : Fin (r + 1)) (j₀ : Fin G.n) (m' : ℕ)
      (σ : Fin m' → Fin (r + 1)) (A : Fin (r + 1) → Fin p → K₂) (B : Fin (r + 1) → Fin m' → K₂),
      ω.InChart2 o β₂ ∧ ω.InChart2 o' z' ∧
      (∀ (D : Derivation E K₂ K₂) i, ∑ a, lam i a • ω.value2 a o β₂ D = 0) ∧
      aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ o') ≠ 0 ∧
      (∀ l, z' l * aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ o') =
        aeval (Sum.elim (fun l => i (ζ l)) β₂) (G.law j₀ l)) ∧
      Function.Injective (eval₂Hom (i : K₀ →+* K₂) fun s => z' (σ s)) ∧
      ∀ (D : Derivation E K₂ K₂) l, D (z' l) =
        ∑ i, A l i * ∑ a, lam i a • ω.value2 a o' z' D + ∑ s, B l s * D (z' (σ s)) := by
  classical
  obtain ⟨K₂, _, _, _, _, i, i', hTowerSpec⟩ := exists_common_field_extending_derivs k E K₀ K
  choose baseDeriv2 hDiffAux2 using h2
  choose D' hDAuxiliary hDerivCompat3 using fun j => hTowerSpec (baseDeriv2 j)
  set ζ₂ : Fin (r + 1) → K₂ := fun l => i (ζ l)
  set β₂ : Fin (r + 1) → K₂ := fun l => i' (β l)
  have hζ₂ : ω.InChart2 chartIndex4 ζ₂ := in_chart_map2 (i.restrictScalars k) hζ
  have hInChart2 : ω.InChart2 o β₂ := in_chart_map2 (i'.restrictScalars k) hβ
  have hB : ∀ (D : Derivation E K₂ K₂) j, ∑ a, lam j a • ω.value2 a o β₂ D = 0 := fun D j =>
    sum_value_eq_zero_comp_algHom i' (lam j) (h1 · j) D
  have hint : ∀ {o : Fin (r + 1)} {x : Fin (r + 1) → K₂}, ω.InChart2 o x → Interior2 ω.Λ x :=
    fun h => ⟨_, h.1, by rw [h.2.1]; exact one_ne_zero⟩
  obtain ⟨normalForm, hPCast⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hζ₂.2.2 (hint hζ₂)
  obtain ⟨PB, hPBSpec⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hInChart2.2.2 (hint hInChart2)
  obtain ⟨j₀, l₀, hComplete⟩ := G.complete K₂ normalForm PB ζ₂ β₂ hPCast hPBSpec
  set lv : Fin (r + 1) → K₂ := fun l => aeval (Sum.elim ζ₂ β₂) (G.law j₀ l)
  have hsub : ((G.group K₂).sub normalForm PB).Has2 lv := G.sound K₂ normalForm PB ζ₂ β₂ hPCast hPBSpec j₀ l₀ hComplete
  obtain ⟨o', hChartOpen, ho'⟩ := hsub.has_open_chart
  set z' : Fin (r + 1) → K₂ := (lv o')⁻¹ • lv
  have hSubScaled : ((G.group K₂).sub normalForm PB).Has2 z' := hsub.smul (inv_ne_zero ho')
  have hInChartZ : ω.InChart2 o' z' := ⟨hChartOpen, by simp [z', ho'], hSubScaled.satisfies_equations hρ⟩
  have hinv : ∀ (D : Derivation E K₂ K₂) a, ω.value2 a o' z' D = ω.value2 a chartIndex4 ζ₂ D - ω.value2 a o β₂ D :=
    fun D a => G.invariant K₂ normalForm PB ζ₂ β₂ z' chartIndex4 o o' hPCast hPBSpec hSubScaled hζ₂ hInChart2 hInChartZ a (D.restrictScalars k)
  have hValueEq12 : ∀ j a, ω.value2 a o' z' (D' j) = -algebraMap E K₂ (e j a) := by
    intro j a
    have hDerivEval := value_comp_algHom (ω := ω) (i'.restrictScalars k) a o β (baseDeriv2 j) (D' j) (fun l => hDerivCompat3 j (β l))
    rw [hDiffAux2] at hDerivEval
    rw [hinv, show ω.value2 a o β₂ (D' j) = _ from hDerivEval.trans (i'.commutes _)]
    simp [importedLogForms.value2, ζ₂, hDAuxiliary]
  let derivMatrix : Matrix (Fin m) (Fin (r + 1)) K₂ := fun j l => D' j (z' l)
  obtain ⟨m', ev, σ, hEvSpec, hδ, linear_map_range⟩ :=
    FieldDerivations.exists_coordinate_basis (LinearMap.range (Matrix.vecMulLinear derivMatrix))
  choose α hα using fun s => LinearMap.mem_range.1 (hEvSpec s)
  let D'' : Fin m' → Derivation E K₂ K₂ := fun s => ∑ j, α s j • D' j
  have hDerivCoord : ∀ s l, D'' s (z' l) = ev s l := by
    intro s l
    rw [← hα s, sum_smul_derivation_apply]
    rfl
  have hDerivBaseZero : ∀ s a, D'' s (i a) = 0 := by
    intro s a
    simp [D'', sum_smul_derivation_apply, hDAuxiliary]
  have hinj : Function.Injective (eval₂Hom (i : K₀ →+* K₂) fun s => z' (σ s)) :=
    eval2Hom_injective_of_dual_derivations i _ D'' hDerivBaseZero fun s s' => by rw [hDerivCoord]; exact hδ s s'
  have hσ : ∀ α : Fin m → K₂, (∀ s, ∑ j, α j * D' j (z' (σ s)) = 0) → ∀ l, ∑ j, α j * D' j (z' l) = 0 := by
    intro α hs l
    have h5 := linear_map_range (Matrix.vecMulLinear derivMatrix α) ⟨α, rfl⟩
    have h0 : ∀ s, Matrix.vecMulLinear derivMatrix α (σ s) = 0 := hs
    simp only [h0, zero_smul, Finset.sum_const_zero] at h5
    exact congrFun h5 l
  choose A B hAB using exists_derivation_coord_decomposition e lam hKernelSpan2 o' z' σ D'
    (fun D h l => hStable19 K₂ o' z' hInChartZ (D.restrictScalars k) h l) hValueEq12 hσ
  refine ⟨K₂, inferInstance, inferInstance, inferInstance, inferInstance, i, β₂, z', o', j₀, m', σ,
    A, B, hInChart2, hInChartZ, hB, ho', fun l => ?_, hinj, fun D l => hAB l D⟩
  show (lv o')⁻¹ * lv l * lv o' = lv l
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ ho', one_mul]

end ArithmeticResults.LogCotangent2.DifferentialRelationSpecialisation
