/- Reading edition
Transports ordinary cotangent realizations along a bijection of variables, preserving
equations, ideal membership, separating reductions and coefficient bounds, and builds a
trivial one-variable realization with those properties.
-/

module
public import P.AbelianHeights.S.SeparatingReductionEffectiveBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

theorem abs_coeff_rename_le_of_injective {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ ℤ} {s : ℕ} (h : ∀ a, |p.coeff a| ≤ s) (a : τ →₀ ℕ) :
    |(rename f p).coeff a| ≤ s := by
  classical
  by_cases ha : a ∈ (rename f p).support
  · rw [support_rename_of_injective hf] at ha
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
    rw [coeff_rename_mapDomain f hf]
    exact h b
  · rw [mem_support_iff, not_not] at ha
    rw [ha]
    simp

namespace JacobianPresentation

variable {α β : Type} [DecidableEq α] [DecidableEq β]

omit [DecidableEq β] in
theorem mem_dependent_map_equiv_iff (V : JacobianPresentation α) (e : α ≃ β) (b : β) :
    b ∈ V.dependent.map e.toEmbedding ↔ e.symm b ∈ V.dependent :=
  Finset.mem_map_equiv

def dependentEquiv (V : JacobianPresentation α) (e : α ≃ β) :
    V.dependent.map e.toEmbedding ≃ V.dependent where
  toFun i := ⟨e.symm i, (V.mem_dependent_map_equiv_iff e i).1 i.2⟩
  invFun j := ⟨e j, (V.mem_dependent_map_equiv_iff e _).2 (by simp)⟩
  left_inv i := by ext; simp
  right_inv j := by ext; simp

def renameRealization (V : JacobianPresentation α) (e : α ≃ β) : JacobianPresentation β where
  dependent := V.dependent.map e.toEmbedding
  eqn i := rename e (V.eqn (V.dependentEquiv e i))
  Δ := rename e V.Δ
  dvd2 := by
    have hM : (Matrix.of fun i j : V.dependent.map e.toEmbedding =>
        pderiv (j : β) (rename e (V.eqn (V.dependentEquiv e i)))) =
        (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ).mapMatrix
          ((Matrix.of fun i j : V.dependent => pderiv (j : α) (V.eqn i)).submatrix
            (V.dependentEquiv e) (V.dependentEquiv e)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
      conv_lhs => rw [← e.apply_symm_apply (j : β)]
      exact pderiv_rename (R := ℤ) e.injective _ _
    rw [hM, ← AlgHom.map_det, Matrix.det_submatrix_equiv_self]
    exact map_dvd _ V.dvd2

theorem renameRealization_eqn (V : JacobianPresentation α) (e : α ≃ β) (x : V.dependent) :
    (V.renameRealization e).eqn ⟨e x, (V.mem_dependent_map_equiv_iff e _).2 (by simp)⟩ =
      rename e (V.eqn x) := by
  change (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ) (V.eqn (V.dependentEquiv e _)) = _
  congr 2
  ext
  simp [dependentEquiv]

theorem rename_mem_span_eqn (V : JacobianPresentation α) (e : α ≃ β) {q : MvPolynomial α ℤ}
    (hq : q ∈ Ideal.span (Set.range V.eqn)) :
    rename e q ∈ Ideal.span (Set.range (V.renameRealization e).eqn) := by
  have h := Ideal.mem_map_of_mem (rename e : MvPolynomial α ℤ →ₐ[ℤ] MvPolynomial β ℤ).toRingHom hq
  rw [Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  exact ⟨_, V.renameRealization_eqn e x⟩

omit [DecidableEq α] [DecidableEq β] in
private theorem exists_var_of_mem_vars_rename (e : α ≃ β) {p : MvPolynomial α ℤ} {v : β}
    (hWitness : v ∈ (rename e p).vars) : ∃ u ∈ p.vars, e u = v := by
  classical
  simpa using vars_rename (⇑e) p hWitness

theorem renameRealization_separating (V : JacobianPresentation α) (e : α ≃ β) (hV : V.HasRealization) :
    (V.renameRealization e).HasRealization := by
  obtain ⟨d⟩ := hV
  have hDependentIff : ∀ u, e u ∈ (V.renameRealization e).dependent ↔ u ∈ V.dependent := fun u => by
    change e u ∈ V.dependent.map e.toEmbedding ↔ _
    simp
  have hEmbed := V.renameRealization_eqn e ⟨d.expTower, d.memSupport⟩
  refine ⟨{
    expTower := e d.expTower
    memSupport := (hDependentIff _).2 d.memSupport
    degree := d.degree
    degree_pos := d.degree_pos
    leading := rename e d.leading
    remainder := rename e d.remainder
    hEquationEq := by
      rw [hEmbed, d.hEquationEq]
      simp
    hRemainderDegree := by
      rw [degreeOf_rename_of_injective e.injective]
      exact d.hRemainderDegree
    hEquationVars := by
      intro v hWitness
      rw [hEmbed] at hWitness
      obtain ⟨u, hu, rfl⟩ := exists_var_of_mem_vars_rename e hWitness
      rcases d.hEquationVars u hu with h | h
      · exact Or.inl (by rwa [hDependentIff])
      · exact Or.inr (by rw [h])
    hLeadingVars := by
      intro v hWitness
      obtain ⟨u, hu, rfl⟩ := exists_var_of_mem_vars_rename e hWitness
      rw [hDependentIff]
      exact d.hLeadingVars u hu
    denominator := rename e d.denominator
    hDenominatorVars := by
      intro v hWitness
      obtain ⟨u, hu, rfl⟩ := exists_var_of_mem_vars_rename e hWitness
      rw [hDependentIff]
      exact d.hDenominatorVars u hu
    numerator8 := fun x => rename e (d.numerator8 (e.symm x))
    numeratorVars := by
      intro x hx hNonzero v hWitness
      obtain ⟨u, hu, rfl⟩ := exists_var_of_mem_vars_rename e hWitness
      have hx' : e.symm x ∈ V.dependent := by rwa [← hDependentIff, e.apply_symm_apply]
      have hne' : e.symm x ≠ d.expTower := fun h => hNonzero (by rw [← h, e.apply_symm_apply])
      rcases d.numeratorVars _ hx' hne' u hu with h | h
      · exact Or.inl (by rwa [hDependentIff])
      · exact Or.inr (by rw [h])
    dependentEqn := by
      intro x hNonzero
      have hne' : ((V.dependentEquiv e x : V.dependent) : α) ≠ d.expTower := fun h =>
        hNonzero (by rw [← h]; simp [dependentEquiv])
      change rename e (V.eqn (V.dependentEquiv e x)) = _
      rw [d.dependentEqn _ hne']
      simp [dependentEquiv]
    discriminant := rename e d.discriminant
    hDiscriminantVars := by
      intro v hWitness
      obtain ⟨u, hu, rfl⟩ := exists_var_of_mem_vars_rename e hWitness
      rw [hDependentIff]
      exact d.hDiscriminantVars u hu
    offset21 := rename e d.offset21
    denominator5 := rename e d.denominator5
    derivationLaw := by
      rw [hEmbed, pderiv_rename e.injective, ← map_mul, ← map_mul, ← map_add, d.derivationLaw]
    hLeadingDvdDelta := map_dvd _ d.hLeadingDvdDelta
    hDenominatorDvdDelta := map_dvd _ d.hDenominatorDvdDelta
    hDiscriminantDvdDelta := map_dvd _ d.hDiscriminantDvdDelta }⟩

theorem renameRealization_isBounded [Fintype α] [Fintype β] (V : JacobianPresentation α) (e : α ≃ β) {s : ℕ}
    (h : V.HasComplexityAtMost s) : (V.renameRealization e).HasComplexityAtMost s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(Fintype.card_congr e).symm ▸ h1, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact (totalDegree_rename_le _ _).trans (h2 _).1
  · exact abs_coeff_rename_le_of_injective e.injective (h2 _).2
  · exact (totalDegree_rename_le _ _).trans h3
  · exact abs_coeff_rename_le_of_injective e.injective h4

end JacobianPresentation

def JacobianPresentation.trivialRealization (ι : Type) [DecidableEq ι] : JacobianPresentation (Option ι) where
  dependent := {none}
  eqn _ := X none
  Δ := 0
  dvd2 := dvd_zero _

theorem JacobianPresentation.trivialRealization_separating (ι : Type) [DecidableEq ι] :
    (JacobianPresentation.trivialRealization ι).HasRealization :=
  ⟨{expTower := none
    memSupport := Finset.mem_singleton_self _
    degree := 1
    degree_pos := one_pos
    leading := 1
    remainder := 0
    hEquationEq := by simp [JacobianPresentation.trivialRealization]
    hRemainderDegree := by simp
    hEquationVars := by
      intro v hWitness
      right
      simpa [JacobianPresentation.trivialRealization, vars_X] using hWitness
    hLeadingVars := by simp
    denominator := 1
    hDenominatorVars := by simp
    numerator8 := fun _ => 0
    numeratorVars := by
      intro x hx hNonzero
      exact absurd (Finset.mem_singleton.1 hx) hNonzero
    dependentEqn := by
      rintro ⟨x, hx⟩ hNonzero
      exact absurd (Finset.mem_singleton.1 hx) hNonzero
    discriminant := 1
    hDiscriminantVars := by simp
    offset21 := 0
    denominator5 := 1
    derivationLaw := by simp [JacobianPresentation.trivialRealization]
    hLeadingDvdDelta := dvd_zero _
    hDenominatorDvdDelta := dvd_zero _
    hDiscriminantDvdDelta := dvd_zero _ }⟩

theorem JacobianPresentation.trivialRealization_isBounded (ι : Type) [Fintype ι] [DecidableEq ι] {s : ℕ}
    (hcard : Fintype.card ι + 1 ≤ s) : (JacobianPresentation.trivialRealization ι).HasComplexityAtMost s := by
  classical
  refine ⟨by simpa using hcard, fun _ => ⟨?_, fun a => ?_⟩, by simp [JacobianPresentation.trivialRealization],
    fun a => by simp [JacobianPresentation.trivialRealization]⟩
  · simp only [JacobianPresentation.trivialRealization, totalDegree_X]
    omega
  · simp only [JacobianPresentation.trivialRealization, coeff_X]
    split_ifs
    · simp
      omega
    · simp

end ArithmeticCore.AbelianHeights2
