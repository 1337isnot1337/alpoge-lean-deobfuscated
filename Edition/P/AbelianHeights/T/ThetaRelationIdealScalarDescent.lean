/- Reading edition
Combines local representations of rational functions, scalar basis expansions and analytic
continuation to establish a criterion for defining the theta relation ideal over a
coefficient field.
-/

module
public import P.AbelianHeights.H.HeightBaseChangeAndDiscriminants
public import P.AbelianHeights.T.ThetaFunctionsOnAbelianVarieties
public import P.AbelianHeights.T.ThetaSeriesMeasureTheory
public import P.AbelianHeights.T.ThetaFunctionNonvanishing

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace AbelianVariety2

variable {F : Type} [Field F] (A : AbelianVariety2 F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.points2 σ)

private lemma eval_section_restrict {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U U' : Y.Opens} (hle : U' ≤ U) (s : Γ(Y, U)) (h : ⊤ ≤ P ⁻¹ᵁ U') :
    sectionValue2 P U' (Y.presheaf.map (homOfLE hle).op s) = sectionValue2 P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := h.trans fun x hx => hle hx
  unfold sectionValue2
  simp only [h, h', ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma section_value_mul {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) (s s' : Γ(Y, U)) :
    sectionValue2 P U (s * s') = sectionValue2 P U s * sectionValue2 P U s' := by
  unfold sectionValue2
  split_ifs <;> simp

private lemma section_value_add {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) (s s' : Γ(Y, U)) :
    sectionValue2 P U (s + s') = sectionValue2 P U s + sectionValue2 P U s' := by
  unfold sectionValue2
  split_ifs <;> simp

private lemma eval_section_zero {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) : sectionValue2 P U 0 = 0 := by
  unfold sectionValue2
  split_ifs <;> simp

private lemma nonempty_inf_opens (U U' : A.toOver.left.Opens) [hU : Nonempty U] [hU' : Nonempty U'] :
    Nonempty (U ⊓ U' : A.toOver.left.Opens) := by
  obtain ⟨x, -, hx, hx'⟩ := (PreirreducibleSpace.isPreirreducible_univ (X := A.toOver.left))
    U U' U.isOpen U'.isOpen ⟨hU.some.1, trivial, hU.some.2⟩ ⟨hU'.some.1, trivial, hU'.some.2⟩
  exact ⟨⟨x, hx, hx'⟩⟩

private lemma represents_locally_mul {f f' : A.functionField2} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.representsLocallyOn ψ f h V) (hf' : A.representsLocallyOn ψ f' h' V) :
    A.representsLocallyOn ψ (f * f') (fun z => h z * h' z) V := by
  obtain ⟨U, hU, s, hs, hWitness⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  have := A.nonempty_inf_opens U U'
  refine ⟨U ⊓ U', this, A.toOver.left.presheaf.map (homOfLE inf_le_left).op s *
    A.toOver.left.presheaf.map (homOfLE inf_le_right).op s', ?_, fun z hz => ?_⟩
  · rw [map_mul, ← hs, ← hs']
    simp only [Scheme.germToFunctionField]
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  · have hle : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(hWitness z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨hle, ?_⟩
    show h z * h' z = _
    rw [section_value_mul, eval_section_restrict _ _ _ hle, eval_section_restrict _ _ _ hle, (hWitness z hz).2,
      (hv' z hz).2]

private lemma represents_locally_add {f f' : A.functionField2} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.representsLocallyOn ψ f h V) (hf' : A.representsLocallyOn ψ f' h' V) :
    A.representsLocallyOn ψ (f + f') (fun z => h z + h' z) V := by
  obtain ⟨U, hU, s, hs, hWitness⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  have := A.nonempty_inf_opens U U'
  refine ⟨U ⊓ U', this, A.toOver.left.presheaf.map (homOfLE inf_le_left).op s +
    A.toOver.left.presheaf.map (homOfLE inf_le_right).op s', ?_, fun z hz => ?_⟩
  · rw [map_add, ← hs, ← hs']
    simp only [Scheme.germToFunctionField]
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  · have hle : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(hWitness z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨hle, ?_⟩
    show h z + h' z = _
    rw [section_value_add, eval_section_restrict _ _ _ hle, eval_section_restrict _ _ _ hle, (hWitness z hz).2,
      (hv' z hz).2]

private lemma eval_section_base_scalar (P : Spec (.of ℂ) ⟶ A.toOver.left)
    (hP : P ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom σ)) (a : F) :
    sectionValue2 P ⊤ (A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a)) = σ a := by
  have ht : ⊤ ≤ P ⁻¹ᵁ ⊤ := by simp
  unfold sectionValue2
  simp only [ht, ↓reduceDIte]
  have e : P.appLE ⊤ ⊤ ht = P.appTop := P.appLE_eq_app
  have key : (Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫ P.appTop ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom = CommRingCat.ofHom σ := by
    rw [← Category.assoc A.toOver.hom.appTop, ← Scheme.Hom.comp_appTop, hP,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rw [e]
  have := congrArg (fun φ => φ.hom a) key
  simpa using this

private lemma represents_algebra_map (a : F) (V : Set (Fin n → ℂ)) :
    A.representsLocallyOn ψ (algebraMap F A.functionField2 a) (fun _ => σ a) V := by
  refine ⟨⊤, inferInstance, A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a), rfl,
    fun z _ => ⟨le_top, ?_⟩⟩
  exact (A.eval_section_base_scalar _ (Over.w (Additive.toMul (ψ z))) a).symm

private lemma representsLocallyOn.eq_zero_of_represents_zero2 {h : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.representsLocallyOn ψ 0 h V) : ∀ z ∈ V, h z = 0 := by
  obtain ⟨U, hU, s, hs, hWitness⟩ := hf
  have hs0 : s = 0 := A.toOver.left.germToFunctionField_injective U (by rw [hs, map_zero])
  intro z hz
  rw [(hWitness z hz).2, hs0, eval_section_zero]

end AbelianVariety2

section Combination

variable {F : Type} [Field F] (A : AbelianVariety2 F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.points2 σ) {L : Type} [Field L] [Algebra F L] (i : L →+* ℂ) {d : ℕ}
  (b : Module.Basis (Fin d) F L) (V : Set (Fin n → ℂ))

private def HasLocalBasisExpansion (φ : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ (f : Fin d → A.functionField2) (h : Fin d → (Fin n → ℂ) → ℂ),
    (∀ l, A.representsLocallyOn ψ (f l) (h l) V) ∧ ∀ z ∈ V, φ z = ∑ l, i (b l) * h l z

variable {A ψ i b V}

private lemma HasLocalBasisExpansion.congr {φ φ' : (Fin n → ℂ) → ℂ}
    (hφ : HasLocalBasisExpansion A ψ i b V φ) (he : ∀ z ∈ V, φ z = φ' z) :
    HasLocalBasisExpansion A ψ i b V φ' := by
  obtain ⟨f, h, hf, hφ⟩ := hφ
  exact ⟨f, h, hf, fun z hz => (he z hz).symm.trans (hφ z hz)⟩

private lemma local_basis_expansion_scalar_mul (hσ : i.comp (algebraMap F L) = σ) {f : A.functionField2}
    {h : (Fin n → ℂ) → ℂ} (hf : A.representsLocallyOn ψ f h V) (a : L) :
    HasLocalBasisExpansion A ψ i b V fun z => i a * h z := by
  refine ⟨fun l => algebraMap F _ (b.repr a l) * f, fun l z => σ (b.repr a l) * h z,
    fun l => A.represents_locally_mul ψ (A.represents_algebra_map ψ _ V) hf, fun z _ => ?_⟩
  dsimp only
  conv_lhs => rw [← b.sum_repr a]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, map_mul, ← hσ, RingHom.comp_apply]
  ring

private lemma HasLocalBasisExpansion.add {φ φ' : (Fin n → ℂ) → ℂ}
    (hφ : HasLocalBasisExpansion A ψ i b V φ) (hφ' : HasLocalBasisExpansion A ψ i b V φ') :
    HasLocalBasisExpansion A ψ i b V fun z => φ z + φ' z := by
  obtain ⟨f, h, hf, he⟩ := hφ
  obtain ⟨f', h', hf', hDecomp38⟩ := hφ'
  refine ⟨fun l => f l + f' l, fun l z => h l z + h' l z,
    fun l => A.represents_locally_add ψ (hf l) (hf' l), fun z hz => ?_⟩
  dsimp only
  rw [he z hz, hDecomp38 z hz, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private lemma local_basis_expansion_zero : HasLocalBasisExpansion A ψ i b V fun _ => 0 := by
  have h0 := A.represents_algebra_map ψ (0 : F) V
  rw [map_zero, map_zero] at h0
  exact ⟨fun _ => 0, fun _ _ => 0, fun _ => h0, fun z _ => by simp⟩

private lemma local_basis_expansion_finset_sum {ι : Type} (s : Finset ι) {φ : ι → (Fin n → ℂ) → ℂ}
    (hφ : ∀ k ∈ s, HasLocalBasisExpansion A ψ i b V (φ k)) :
    HasLocalBasisExpansion A ψ i b V fun z => ∑ k ∈ s, φ k z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using local_basis_expansion_zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hφ k (Finset.mem_insert_of_mem hk))

private lemma HasLocalBasisExpansion.mul (hσ : i.comp (algebraMap F L) = σ)
    {φ φ' : (Fin n → ℂ) → ℂ} (hφ : HasLocalBasisExpansion A ψ i b V φ)
    (hφ' : HasLocalBasisExpansion A ψ i b V φ') :
    HasLocalBasisExpansion A ψ i b V fun z => φ z * φ' z := by
  obtain ⟨f, h, hf, he⟩ := hφ
  obtain ⟨f', h', hf', hDecomp38⟩ := hφ'
  have hs : HasLocalBasisExpansion A ψ i b V
      fun z => ∑ l, ∑ l', i (b l * b l') * (h l z * h' l' z) :=
    local_basis_expansion_finset_sum _ fun l _ => local_basis_expansion_finset_sum _ fun l' _ =>
      local_basis_expansion_scalar_mul hσ (A.represents_locally_mul ψ (hf l) (hf' l')) _
  refine hs.congr fun z hz => ?_
  rw [he z hz, hDecomp38 z hz, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by rw [map_mul]; ring

private lemma local_basis_expansion_of_represented (hσ : i.comp (algebraMap F L) = σ)
    {f : A.functionField2} {h : (Fin n → ℂ) → ℂ} (hf : A.representsLocallyOn ψ f h V) :
    HasLocalBasisExpansion A ψ i b V h :=
  (local_basis_expansion_scalar_mul hσ hf 1).congr fun z _ => by simp

private lemma local_basis_expansion_const (hσ : i.comp (algebraMap F L) = σ) (a : L) :
    HasLocalBasisExpansion A ψ i b V fun _ => i a := by
  have h1 := A.represents_algebra_map ψ (1 : F) V
  rw [map_one, map_one] at h1
  exact (local_basis_expansion_scalar_mul hσ h1 a).congr fun z _ => by simp

private lemma local_basis_expansion_eval2 (hσ : i.comp (algebraMap F L) = σ) {ι : Type}
    {r : ι → (Fin n → ℂ) → ℂ} (hr : ∀ c, HasLocalBasisExpansion A ψ i b V (r c))
    (Q : MvPolynomial ι L) :
    HasLocalBasisExpansion A ψ i b V fun z => eval₂ i (fun c => r c z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using local_basis_expansion_const hσ a
  | add p q hp hq => simpa [eval₂_add] using hp.add hq
  | mul_X p c hp => simpa [eval₂_mul] using hp.mul hσ (hr c)

end Combination

section Theta

variable {g M : ℕ}

private lemma theta_eval_two_hom_apply {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => thetaSeries M τ z c) P z =
      eval₂ i (fun c => thetaSeries M τ z c) P := by
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => thetaSeries M τ z c) P
  exact h

private lemma mem_theta_ideal_iff_eval_zero2 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (ThetaCharacteristic g M) L) :
    P ∈ thetaRelationIdeal L i τ M ↔ ∀ z, eval₂ i (fun c => thetaSeries M τ z c) P = 0 := by
  rw [thetaRelationIdeal, RingHom.mem_ker, funext_iff]
  simp only [theta_eval_two_hom_apply, Pi.zero_apply]

private lemma differentiable_eval_two_of_differentiable {ι L : Type} [Field L] (i : L →+* ℂ) {r : ι → ℂ → ℂ}
    (hr : ∀ c, Differentiable ℂ (r c)) (Q : MvPolynomial ι L) :
    Differentiable ℂ fun t => eval₂ i (fun c => r c t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact differentiable_const (i a)
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p c hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hr c)

private lemma theta_eval_zero_of_zero_on_open (hThetaDiff6 : thetaDifferentiableLine) {L : Type} [Field L]
    (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (Q : MvPolynomial (ThetaCharacteristic g M) L) {V : Set (Fin g → ℂ)} (hV : IsOpen V) {z₀ : Fin g → ℂ}
    (hz₀ : z₀ ∈ V) (h0 : ∀ z ∈ V, eval₂ i (fun c => thetaSeries M τ z c) Q = 0)
    (w : Fin g → ℂ) : eval₂ i (fun c => thetaSeries M τ w c) Q = 0 := by
  set φ : ℂ → ℂ := fun t => eval₂ i (fun c => thetaSeries M τ (z₀ + t • (w - z₀)) c) Q
  have hφ : Differentiable ℂ φ :=
    differentiable_eval_two_of_differentiable i (fun c => hThetaDiff6 g M τ hτ c z₀ (w - z₀)) Q
  have hLineTendsto : Filter.Tendsto (fun t : ℂ => z₀ + t • (w - z₀)) (nhds 0) (nhds z₀) := by
    have hc : Continuous fun t : ℂ => z₀ + t • (w - z₀) := by fun_prop
    simpa using hc.tendsto 0
  have hPhiLocZero : φ =ᶠ[nhds 0] 0 :=
    (hLineTendsto.eventually (hV.mem_nhds hz₀)).mono fun t ht => h0 _ ht
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hφ.analyticAt t
  have hon := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) hPhiLocZero (Set.mem_univ 1)
  simpa [φ] using hon

private lemma eval_two_mul_of_is_homogeneous {ι L : Type} [Field L] (i : L →+* ℂ)
    {Q : MvPolynomial ι L} {e : ℕ} (hQ : Q.IsHomogeneous e) (a : ℂ) (x : ι → ℂ) :
    eval₂ i (fun c => a * x c) Q = a ^ e * eval₂ i x Q := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hSumEq : ∑ c ∈ m.support, m c = e := by
    have := hQ (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl fun c _ => mul_pow a (x c) (m c), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hSumEq]
  ring

private lemma theta_series_eq_one_of_genus_zero (hg : g = 0) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : ThetaCharacteristic g M) : thetaSeries M τ z c = 1 := by
  subst hg
  simp [thetaSeries, dotProduct, tsum_fintype]

end Theta

private lemma exists_finite_scalar_decomposition {ι L : Type} [Field L] (i : L →+* ℂ) (P : MvPolynomial ι ℂ) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (Q : Fin m → MvPolynomial ι L),
      (letI := i.toAlgebra; LinearIndependent L c) ∧
      (∀ k α, (Q k).coeff α ≠ 0 → P.coeff α ≠ 0) ∧ P = ∑ k, C (c k) * map i (Q k) := by
  classical
  let _ := i.toAlgebra
  set W : Submodule L ℂ := Submodule.span L ((fun α => P.coeff α) '' (↑P.support : Set (ι →₀ ℕ)))
  have : FiniteDimensional L W :=
    FiniteDimensional.span_of_finite L (P.support.finite_toSet.image _)
  have hmem : ∀ α, P.coeff α ∈ W := by
    intro α
    by_cases h : P.coeff α = 0
    · rw [h]; exact W.zero_mem
    · exact Submodule.subset_span ⟨α, by simpa [mem_support_iff] using h, rfl⟩
  set c := Module.finBasis L W
  set κ : (ι →₀ ℕ) → Fin (Module.finrank L W) → L := fun α => c.repr ⟨P.coeff α, hmem α⟩
  have hκ : ∀ α k, κ α k ≠ 0 → P.coeff α ≠ 0 := by
    intro α k h hc
    apply h
    have h0 : (⟨P.coeff α, hmem α⟩ : W) = 0 := Subtype.ext hc
    simp [κ, h0]
  set Q : Fin (Module.finrank L W) → MvPolynomial ι L :=
    fun k => ∑ α ∈ P.support, monomial α (κ α k)
  have hQ : ∀ k β, (Q k).coeff β = κ β k := by
    intro k β
    simp only [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with h
    · rfl
    · by_contra h'
      exact h (hκ β k (Ne.symm h'))
  refine ⟨Module.finrank L W, fun k => c k, Q, ?_, ?_, ?_⟩
  · exact c.linearIndependent.map' W.subtype W.ker_subtype
  · intro k α h
    rw [hQ] at h
    exact hκ α k h
  · ext α
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map]
    have hs := congrArg Subtype.val (c.sum_repr ⟨P.coeff α, hmem α⟩)
    rw [Submodule.coe_sum] at hs
    refine hs.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Submodule.coe_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm, hQ]

private lemma linear_independent_mul_basis {F L : Type} [Field F] [Field L] [Algebra F L]
    (i : L →+* ℂ) {σ : F →+* ℂ} (hσ : i.comp (algebraMap F L) = σ) {d m : ℕ}
    (b : Module.Basis (Fin d) F L) {c : Fin m → ℂ}
    (hc : letI := i.toAlgebra; LinearIndependent L c) :
    letI := σ.toAlgebra; LinearIndependent F fun p : Fin d × Fin m => i (b p.1) * c p.2 := by
  let _ := i.toAlgebra
  let _ := σ.toAlgebra
  have : IsScalarTower F L ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [RingHom.algebraMap_toAlgebra, ← hσ, RingHom.comp_apply]
  have h := linearIndependent_smul b.linearIndependent hc
  simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h

private lemma AbelianVariety2.representsLocallyOn.mono {F : Type} [Field F] {A : AbelianVariety2 F}
    {σ : F →+* ℂ} {n : ℕ} {ψ : (Fin n → ℂ) → A.points2 σ} {f : A.functionField2}
    {h : (Fin n → ℂ) → ℂ} {V W : Set (Fin n → ℂ)} (hf : A.representsLocallyOn ψ f h V) (hW : W ⊆ V) :
    A.representsLocallyOn ψ f h W := by
  obtain ⟨U, hU, s, hs, hWitness⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => hWitness z (hW hz)⟩

private lemma exists_common_nonempty_open {ι E : Type} [TopologicalSpace E] [Finite ι]
    (D : ι → Set E → Prop) (hmono : ∀ c V W, W ⊆ V → D c V → D c W)
    (hex : ∀ c V₀, IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ D c V)
    {V₀ : Set E} (hOpen24 : IsOpen V₀) (hNonzero : V₀.Nonempty) :
    ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ c, D c V := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ c ∈ s, D c V by
    obtain ⟨V, h1, h2, h3, h4⟩ := h Finset.univ
    exact ⟨V, h1, h2, h3, fun c => h4 c (Finset.mem_univ c)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨V₀, subset_rfl, hOpen24, hNonzero, by simp⟩
  | insert a s ha ih =>
    obtain ⟨V, hV, hVo, hNonempty14, hD⟩ := ih
    obtain ⟨W, hW, hOpenW, hExistsNe, hEvalNe⟩ := hex a V hVo hNonempty14
    refine ⟨W, hW.trans hV, hOpenW, hExistsNe, fun c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hEvalNe
    · exact hmono c V W hW (hD c hc)

private lemma theta_ideal_descent_of_disjointness {F : Type} [Field F] {A : AbelianVariety2 F} {σ : F →+* ℂ}
    {ψ : (Fin A.dim → ℂ) → A.points2 σ} {L : Type} [Field L] [Algebra F L] {i : L →+* ℂ}
    (hσ : i.comp (algebraMap F L) = σ) {d : ℕ} {b : Module.Basis (Fin d) F L} {M : ℕ}
    (hM : 0 < M) {Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ} (hSiegel8 : sourceSiegel Ω)
    (hThetaDiff6 : thetaDifferentiableLine)
    (hdisj : ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.functionField2)
      (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) → (∀ k, A.representsLocallyOn ψ (f k) (h k) V) →
      (∀ z ∈ V, ∑ k, c k * h k z = 0) → ∀ k, f k = 0)
    {V : Set (Fin A.dim → ℂ)} (hVo : IsOpen V) (hNonempty14 : V.Nonempty)
    (hr : ∀ c, HasLocalBasisExpansion A ψ i b V fun z => thetaRatio3 hM Ω c z)
    {P : MvPolynomial (ThetaCharacteristic A.dim M) ℂ} (hP : P ∈ thetaRelationIdeal ℂ (RingHom.id ℂ) Ω M)
    (w : (Fin A.dim → ℂ) → ℂ) (hw : ∀ z ∈ V, w z ≠ 0)
    (hSupportVanish : ∀ Q : MvPolynomial (ThetaCharacteristic A.dim M) L, (∀ α, Q.coeff α ≠ 0 → P.coeff α ≠ 0) →
      ∀ z ∈ V, eval₂ i (fun c => thetaSeries M Ω z c) Q =
        w z * eval₂ i (fun c => thetaRatio3 hM Ω c z) Q) :
    P ∈ Ideal.map (MvPolynomial.map i) (thetaRelationIdeal L i Ω M) := by
  obtain ⟨m, c, Q, hc, hsupp, hQExpand⟩ := exists_finite_scalar_decomposition i P
  have hLocalBasis : ∀ k, HasLocalBasisExpansion A ψ i b V
      fun z => eval₂ i (fun c => thetaRatio3 hM Ω c z) (Q k) :=
    fun k => local_basis_expansion_eval2 hσ hr (Q k)
  choose G H hGH hEvalSum5 using hLocalBasis
  have hEvalSum5 : ∀ k, ∀ z ∈ V, eval₂ i (fun c => thetaRatio3 hM Ω c z) (Q k) =
      ∑ l, i (b l) * H k l z := hEvalSum5
  have hrel : ∀ z, ∑ k, c k * eval₂ i (fun c => thetaSeries M Ω z c) (Q k) = 0 := by
    intro z
    have h := (mem_theta_ideal_iff_eval_zero2 _ _ _).1 hP z
    rw [hQExpand] at h
    simpa [eval₂_sum, eval₂_mul, eval₂_C, eval₂_map] using h
  have hsum : ∀ z ∈ V, ∑ p : Fin d × Fin m, i (b p.1) * c p.2 * H p.2 p.1 z = 0 := by
    intro z hz
    have h1 : ∑ k, c k * (w z * ∑ l, i (b l) * H k l z) = 0 := by
      rw [← hrel z]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hSupportVanish (Q k) (hsupp k) z hz, hEvalSum5 k z hz]
    have h2 : w z * ∑ k, c k * ∑ l, i (b l) * H k l z = 0 := by
      rw [Finset.mul_sum, ← h1]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h3 := (mul_eq_zero.mp h2).resolve_left (hw z hz)
    rw [← h3, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hGZero : ∀ k l, G k l = 0 := by
    intro k l
    let _ := σ.toAlgebra
    have hInj := (linear_independent_mul_basis i hσ b hc).comp _ finProdFinEquiv.symm.injective
    have := hdisj (d * m) (fun j => i (b (finProdFinEquiv.symm j).1) * c (finProdFinEquiv.symm j).2)
      (fun j => G (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1)
      (fun j => H (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1) V hVo hNonempty14 hInj
      (fun j => hGH _ _)
      (fun z hz => (finProdFinEquiv.symm.sum_comp
        (fun p => i (b p.1) * c p.2 * H p.2 p.1 z)).trans (hsum z hz))
      (finProdFinEquiv (l, k))
    simpa using this
  have hEvalZero : ∀ k, ∀ z ∈ V, eval₂ i (fun c => thetaSeries M Ω z c) (Q k) = 0 := by
    intro k z hz
    rw [hSupportVanish (Q k) (hsupp k) z hz, hEvalSum5 k z hz]
    have hH : ∀ l, H k l z = 0 := fun l =>
      AbelianVariety2.representsLocallyOn.eq_zero_of_represents_zero2 A ψ (hGZero k l ▸ hGH k l) z hz
    simp [hH]
  obtain ⟨z₀, hz₀⟩ := hNonempty14
  have hQ : ∀ k, Q k ∈ thetaRelationIdeal L i Ω M := fun k =>
    (mem_theta_ideal_iff_eval_zero2 _ _ _).2 (theta_eval_zero_of_zero_on_open hThetaDiff6 i hSiegel8 (Q k) hVo hz₀ (hEvalZero k))
  rw [hQExpand]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hQ k))

public theorem assemble_theta_ideal_definition : ThetaIdealDefinitionAssembly := by
  intro hThetaDiff6 hhom hcAux hLogHeightLe _ M hM hAuxBound K _ A σ Ω U t u N hSiegel8 hA L _ _ _ j i y hσ hy hTorsion
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap, mem_theta_ideal_iff_eval_zero2]
    rw [mem_theta_ideal_iff_eval_zero2] at hP
    intro z
    simpa [eval₂_map] using hP z
  · intro P hP
    have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    have hcont : Continuous fun z => thetaSeries M Ω z (zeroCharacteristic hM) :=
      (ThetaAnalysis.differentiable_theta_series hSiegel8.2 _).continuous
    obtain ⟨z₁, hz₁⟩ := theta_not_identically_zero A.dim M Ω hSiegel8 (zeroCharacteristic hM)
    have hOpen24 : IsOpen {z | thetaSeries M Ω z (zeroCharacteristic hM) ≠ 0} :=
      isOpen_ne_fun hcont continuous_const
    obtain ⟨V, hVSubset, hVo, hNonempty14, hD⟩ := exists_common_nonempty_open
      (fun c V => ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.functionField2)
        (h : Fin n → (Fin A.dim → ℂ) → ℂ), (∀ k, A.representsLocallyOn (A.scaledMatrixUniformization u N M) (f k) (h k) V) ∧
        ∀ z ∈ V, thetaRatio3 hM Ω c z = ∑ k, i (a k) * h k z)
      (fun c V W hW ⟨n, a, f, h, hf, he⟩ =>
        ⟨n, a, f, h, fun k => (hf k).mono hW, fun z hz => he z (hW hz)⟩)
      (fun c V₀ ho hNonzero => by
        obtain ⟨n, a, f, hLogBound⟩ := hLogHeightLe M hM hAuxBound K A σ Ω U t u N hSiegel8 hA L j i y hσ hy hTorsion c
        obtain ⟨h, V, hV, hVo, hNonempty14, hf, he⟩ := hLogBound V₀ ho hNonzero
        exact ⟨V, hV, hVo, hNonempty14, n, a, f, h, hf, he⟩)
      hOpen24 ⟨z₁, hz₁⟩
    have hr : ∀ c, HasLocalBasisExpansion A (A.scaledMatrixUniformization u N M) i (Module.finBasis K L) V
        fun z => thetaRatio3 hM Ω c z := by
      intro c
      obtain ⟨n, a, f, h, hf, he⟩ := hD c
      exact (local_basis_expansion_finset_sum Finset.univ fun k _ =>
        local_basis_expansion_scalar_mul hσ (hf k) (a k)).congr fun z hz => (he z hz).symm
    have hdisj := (hcAux _ A σ U t u N M hM hA.1 hA.2.1).2.2
    have hθ : ∀ z ∈ V, thetaSeries M Ω z (zeroCharacteristic hM) ≠ 0 := fun z hz => hVSubset hz
    rcases Nat.eq_zero_or_pos A.dim with hg | hg
    · refine theta_ideal_descent_of_disjointness hσ hM hSiegel8 hThetaDiff6 hdisj hVo hNonempty14 hr hP (fun _ => 1)
        (fun _ _ => one_ne_zero) fun Q _ z _ => ?_
      simp only [thetaRatio3, theta_series_eq_one_of_genus_zero hg, div_one, one_mul]
    · rw [← sum_homogeneousComponent P]
      refine Ideal.sum_mem _ fun e _ => ?_
      refine theta_ideal_descent_of_disjointness hσ hM hSiegel8 hThetaDiff6 hdisj hVo hNonempty14 hr
        (hhom A.dim M hg ℂ (RingHom.id ℂ) Ω hSiegel8 P hP e)
        (fun z => thetaSeries M Ω z (zeroCharacteristic hM) ^ e)
        (fun z hz => pow_ne_zero _ (hθ z hz)) fun Q hQ z hz => ?_
      have hQHomog : Q.IsHomogeneous e := fun α hα =>
        homogeneousComponent_isHomogeneous e P (hQ α hα)
      rw [← eval_two_mul_of_is_homogeneous i hQHomog]
      congr 1
      funext c
      rw [thetaRatio3, mul_div_cancel₀ _ (hθ z hz)]

end ArithmeticCore.AbelianHeights2
