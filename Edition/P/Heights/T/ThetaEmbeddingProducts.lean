/- Reading edition
Shows that theta type functions and embedding data are stable under pullback along linear
maps, tensor products and products of lattices. Product vectors are nonzero with
factorwise proportional derivatives.

Warning: `prob` is the product lattice, with no probability. `product_lattice_preserves_unit`
preserves the full lattice property, with no unit. `mem_product_level_iff` contains no
level. The name `hMem116` carries two different membership meanings, so it stays unchanged.
-/

import P.Heights.T.ThetaUniformizationAndHeightStatements
set_option autoImplicit false
set_option linter.all false

noncomputable section
namespace CanonicalHeights2.P.ThetaEmbeddingProducts
open ThetaArithmetic.T Matrix

section
variable {ι κ μ : Type}

theorem product_vector_ne_zero {x : ι → ℂ} {y : κ → ℂ} (σ : μ ≃ ι × κ) (hx : x ≠ 0) (hy : y ≠ 0) :
    (fun k => x (σ k).1 * y (σ k).2) ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  intro h
  have h1 := congrFun h (σ.symm (i, j))
  simp only [Equiv.apply_symm_apply] at h1
  exact mul_ne_zero hi hj h1

theorem factors_proportional_of_product_eq {x x' : ι → ℂ} {y y' : κ → ℂ} {c : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ i j, x i * y j = c * (x' i * y' j)) : (∃ a : ℂ, x = a • x') ∧ ∃ b : ℂ, y = b • y' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  rw [Pi.zero_apply] at hi hj
  refine ⟨⟨c * y' j / y j, funext fun i' => ?_⟩, c * x' i / x i, funext fun j' => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination h i' j
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination h i j'

variable [Fintype ι] [Fintype κ] [Fintype μ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : E → ι → ℂ} {Y : E → κ → ℂ}

theorem differentiable_product_vector (σ : μ ≃ ι × κ) (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y) :
    Differentiable ℂ fun w k => X w (σ k).1 * Y w (σ k).2 :=
  differentiable_pi.2 fun k => (differentiable_pi.1 hX (σ k).1).mul (differentiable_pi.1 hY (σ k).2)

theorem derivative_proportional_factors (σ : μ ≃ ι × κ) (hX : Differentiable ℂ X) (hY : Differentiable ℂ Y) {z t : E} {c : ℂ} (hx : X z ≠ 0)
    (hy : Y z ≠ 0) (h : fderiv ℂ (fun w k => X w (σ k).1 * Y w (σ k).2) z t = c • fun k => X z (σ k).1 * Y z (σ k).2) :
    (∃ a : ℂ, fderiv ℂ X z t = a • X z) ∧ ∃ b : ℂ, fderiv ℂ Y z t = b • Y z := by
  have hLeibniz : ∀ k, X z (σ k).1 * fderiv ℂ Y z t (σ k).2 + Y z (σ k).2 * fderiv ℂ X z t (σ k).1 =
      c * (X z (σ k).1 * Y z (σ k).2) := by
    intro k
    have a1 := hasFDerivAt_pi'.1 (hX z).hasFDerivAt (σ k).1
    have a2 := hasFDerivAt_pi'.1 (hY z).hasFDerivAt (σ k).2
    have a3 := hasFDerivAt_pi'.1 (differentiable_product_vector σ hX hY z).hasFDerivAt k
    have hFderivProd : fderiv ℂ (fun w k => X w (σ k).1 * Y w (σ k).2) z t k =
        X z (σ k).1 * fderiv ℂ Y z t (σ k).2 + Y z (σ k).2 * fderiv ℂ X z t (σ k).1 :=
      DFunLike.congr_fun (a3.unique (a1.mul a2)) t
    rw [← hFderivProd, h]
    rfl
  have key : ∀ i j, X z i * fderiv ℂ Y z t j + Y z j * fderiv ℂ X z t i = c * (X z i * Y z j) := fun i j => by
    have := hLeibniz (σ.symm (i, j))
    simpa only [Equiv.apply_symm_apply] using this
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  rw [Pi.zero_apply] at hi hj
  refine ⟨⟨(c * Y z j - fderiv ℂ Y z t j) / Y z j, funext fun i' => ?_⟩,
    (c * X z i - fderiv ℂ X z t i) / X z i, funext fun j' => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination key i' j
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
    linear_combination key i j'
end

variable {g g' m : ℕ} {I I' : Type} [Fintype I] [Fintype I']

theorem hermForm_pullback (H : Matrix (Fin g') (Fin g') ℂ) (N : Matrix (Fin g') (Fin g) ℂ) (z l : Fin g → ℂ) :
    hermitianForm (Nᴴ * H * N) z l = hermitianForm H (N *ᵥ z) (N *ᵥ l) := by
  unfold hermitianForm
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

theorem hermitian_pair_add_add (H H' : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : hermitianForm (H + H') z l = hermitianForm H z l + hermitianForm H' z l := by
  unfold hermitianForm
  rw [add_mulVec, dotProduct_add]

theorem theta_type_pullback {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)} {H : Matrix (Fin g') (Fin g') ℂ}
    {ϑ : (Fin g' → ℂ) → I → ℂ} (t : AuxIndex2 Λ' H ϑ) (N : Matrix (Fin g') (Fin g) ℂ) (hN : ∀ l ∈ Λ, N *ᵥ l ∈ Λ') :
    AuxIndex2 Λ (Nᴴ * H * N) fun z => ϑ (N *ᵥ z) := by
  refine ⟨isHermitian_conjTranspose_mul_mul N t.hHerm2,
    t.diff.comp (LinearMap.toContinuousLinearMap (Matrix.mulVecLin N)).differentiable, fun l hl => ?_⟩
  obtain ⟨χ, h1, h2⟩ := t.remaining_condition _ (hN l hl)
  refine ⟨χ, h1, fun z => ?_⟩
  rw [hermForm_pullback, hermForm_pullback, mulVec_add]
  exact h2 _

theorem theta_type_mul {Λ : AddSubgroup (Fin g → ℂ)} {H H' : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ}
    {thetaPrime4 : (Fin g → ℂ) → I' → ℂ} (t : AuxIndex2 Λ H ϑ) (t' : AuxIndex2 Λ H' thetaPrime4) :
    AuxIndex2 Λ (H + H') fun z (p : I × I') => ϑ z p.1 * thetaPrime4 z p.2 := by
  refine ⟨t.hHerm2.add t'.hHerm2, differentiable_product_vector (Equiv.refl _) t.diff t'.diff, fun l hl => ?_⟩
  obtain ⟨χ, h1, h2⟩ := t.remaining_condition l hl
  obtain ⟨χ', hNormChi, h2'⟩ := t'.remaining_condition l hl
  refine ⟨χ * χ', by rw [norm_mul, h1, hNormChi, one_mul], fun z => funext fun p => ?_⟩
  have e : (Real.pi : ℂ) * (hermitianForm (H + H') z l + hermitianForm (H + H') l l / 2) =
      Real.pi * (hermitianForm H z l + hermitianForm H l l / 2) + Real.pi * (hermitianForm H' z l + hermitianForm H' l l / 2) := by
    rw [hermitian_pair_add_add, hermitian_pair_add_add]
    ring
  rw [e, Complex.exp_add, h2, h2']
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

variable {G G' : Type} [AddCommGroup G] [AddCommGroup G'] {e : Q →+* ℂ}

theorem embedding_data_tensor {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {H H' : Matrix (Fin g) (Fin g) ℂ}
    {y : G → I → Q} {y' : G → I' → Q} (s : Scheme2 e Λ u H y) (s' : Scheme2 e Λ u H' y') :
    Scheme2 e Λ u (H + H') fun a => toTensor2 (y a) (y' a) := by
  obtain ⟨ϑ, t, n, v⟩ := s.ex
  obtain ⟨thetaPrime4, t', n', v'⟩ := s'.ex
  refine ⟨_, theta_type_mul t t', fun z => product_vector_ne_zero (Equiv.refl _) (n z) (n' z), fun z a h => ?_⟩
  obtain ⟨c, hc⟩ := v z a h
  obtain ⟨c', hc'⟩ := v' z a h
  refine ⟨c * c', funext fun p => ?_⟩
  rw [hc, hc']
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, toTensor2, map_mul]
  ring

theorem embedding_data_pullback {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} {H : Matrix (Fin g') (Fin g') ℂ} {y : G' → I → Q} (s : Scheme2 e Λ' u' H y)
    (N : Matrix (Fin g') (Fin g) ℂ) (hN : ∀ l ∈ Λ, N *ᵥ l ∈ Λ') (f : G → G')
    (hf : ∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u') : Scheme2 e Λ u (Nᴴ * H * N) (y ∘ f) := by
  obtain ⟨ϑ, t, n, v⟩ := s.ex
  exact ⟨_, theta_type_pullback t N hN, fun z => n _, fun z a h => v _ _ (hf z a h)⟩

theorem embedding_data_trivial (Λ : AddSubgroup (Fin g → ℂ)) (u : AddSubgroup ((Fin g → ℂ) × G)) :
    Scheme2 e Λ u 0 fun (_ : G) (_ : Unit) => (1 : Q) := by
  refine ⟨fun _ _ => 1, ⟨isHermitian_zero, differentiable_const _, fun l _ => ⟨1, norm_one, fun z => ?_⟩⟩,
    fun z h => one_ne_zero (congrFun h ()), fun z a _ => ⟨1, funext fun _ => by simp⟩⟩
  simp [hermitianForm]

theorem embedding_data_ne_zero {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {H : Matrix (Fin g) (Fin g) ℂ}
    {y : G → I → Q} (B : Base Λ u) (s : Scheme2 e Λ u H y) (a : G) : y a ≠ 0 := by
  obtain ⟨ϑ, -, n, v⟩ := s.ex
  obtain ⟨z, hz⟩ := B.jet_block_map_eq_top a
  obtain ⟨c, hc⟩ := v z a hz
  intro h
  refine n z (funext fun i => ?_)
  rw [hc, h]
  simp

theorem hom {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} (B : Base Λ u) (B' : Base Λ' u') (N : Matrix (Fin g') (Fin g) ℂ)
    (hN : ∀ l ∈ Λ, N *ᵥ l ∈ Λ') (h : ∀ z a, (z, a) ∈ u → ∃ a', (N *ᵥ z, a') ∈ u') :
    ∃ f : G →+ G', ∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u' := by
  choose ζ hζ using B.jet_block_map_eq_top
  choose f hf using fun a => h _ a (hζ a)
  have key : ∀ z a, (z, a) ∈ u → (N *ᵥ z, f a) ∈ u' := fun z a m => by
    have m1 := sub_mem m (hζ a)
    rw [Prod.mk_sub_mk, sub_self] at m1
    have hMem116 := add_mem ((B'.ker.1 _).2 (hN _ ((B.ker.1 _).1 m1))) (hf a)
    rwa [Prod.mk_add_mk, zero_add, mulVec_sub, sub_add_cancel] at hMem116
  refine ⟨AddMonoidHom.mk' f fun a b => ?_, key⟩
  have m := sub_mem (key _ _ (add_mem (hζ a) (hζ b))) (add_mem (hf a) (hf b))
  have m' : (N *ᵥ (ζ a + ζ b) - (N *ᵥ ζ a + N *ᵥ ζ b), f (a + b) - (f a + f b)) ∈ u' := m
  rw [mulVec_add, sub_self] at m'
  exact sub_eq_zero.1 (B'.ker.2 _ m')

theorem canonical_height_eq_and_tensor_add (hk : ProjectiveHeightLaws) (theta_height_consequence_of_comparison : ThetaCanonicalHeightApproximation) (canonical_height_le_of_form_relation : CanonicalHeightComparisonOfForms) {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)}
    (B : Base Λ u) {H H' : Matrix (Fin g) (Fin g) ℂ} {y : G → I → Q} {y' : G → I' → Q} (s : Scheme2 e Λ u H y)
    (s' : Scheme2 e Λ u H' y') : (H = H' → canonicalHeight3 (ht ∘ y) = canonicalHeight3 (ht ∘ y')) ∧
      ∀ a, canonicalHeight3 (ht ∘ fun a => toTensor2 (y a) (y' a)) a = canonicalHeight3 (ht ∘ y) a + canonicalHeight3 (ht ∘ y') a := by
  refine ⟨fun h => funext fun a => le_antisymm ?_ ?_, fun a => ?_⟩
  · simpa using canonical_height_le_of_form_relation g G e Λ u B I Unit I' H 0 H' y _ y' 1 1 s (embedding_data_trivial Λ u) s' (by rw [add_zero, h]) a
  · simpa using canonical_height_le_of_form_relation g G e Λ u B I' Unit I H' 0 H y' _ y 1 1 s' (embedding_data_trivial Λ u) s (by rw [add_zero, h]) a
  · have t := ((theta_height_consequence_of_comparison g G e Λ u B I H y s).1.1 a).add ((theta_height_consequence_of_comparison g G e Λ u B I' H' y' s').1.1 a)
    refine Filter.Tendsto.limUnder_eq (t.congr fun n => ?_)
    have k := (hk I I' (y (n • a)) (y' (n • a))).2.2.2.1 (embedding_data_ne_zero B s _) (embedding_data_ne_zero B s' _)
    simp only [Function.comp_apply]
    rw [k, add_div]

theorem mem_real_span_of_map (L : (Fin g → ℂ) →L[ℂ] (Fin m → ℂ)) {S : Set (Fin g → ℂ)} {T : Set (Fin m → ℂ)}
    (hS : Submodule.span ℝ S = ⊤) (h : ∀ x ∈ S, L x ∈ T) (z : Fin g → ℂ) : L z ∈ Submodule.span ℝ T := by
  have k : Submodule.span ℝ S ≤ (Submodule.span ℝ T).comap (L.toLinearMap.restrictScalars ℝ) :=
    Submodule.span_le.2 fun x hx => Submodule.subset_span (h x hx)
  rw [hS] at k
  exact k Submodule.mem_top

theorem split (g g' : ℕ) : ∃ Φ : (Fin (g + g') → ℂ) ≃L[ℂ] (Fin g → ℂ) × (Fin g' → ℂ),
    ∀ z z', Φ (Fin.append z z') = (z, z') := by
  let L : (Fin (g + g') → ℂ) →ₗ[ℂ] (Fin g → ℂ) × (Fin g' → ℂ) :=
    (LinearMap.funLeft ℂ ℂ (Fin.castAdd g')).prod (LinearMap.funLeft ℂ ℂ (Fin.natAdd g))
  have e : ∀ z z', L (Fin.append z z') = (z, z') := fun z z' =>
    Prod.ext (funext fun i => Fin.append_left z z' i) (funext fun i => Fin.append_right z z' i)
  refine ⟨(LinearEquiv.ofBijective L ⟨fun w w' h => funext fun i => ?_, fun p => ⟨_, e p.1 p.2⟩⟩).toContinuousLinearEquiv, e⟩
  exact Fin.addCases (fun i => congrFun (congrArg Prod.fst h) i) (fun i => congrFun (congrArg Prod.snd h) i) i

variable (Φ : (Fin m → ℂ) ≃L[ℂ] (Fin g → ℂ) × (Fin g' → ℂ))

def prob (Λ : AddSubgroup (Fin g → ℂ)) (Λ' : AddSubgroup (Fin g' → ℂ)) : AddSubgroup (Fin m → ℂ) :=
  (Λ.prod Λ').comap (Φ : (Fin m → ℂ) →+ (Fin g → ℂ) × (Fin g' → ℂ))

theorem mem_product_lattice_iff {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)} {w : Fin m → ℂ} :
    w ∈ prob Φ Λ Λ' ↔ (Φ w).1 ∈ Λ ∧ (Φ w).2 ∈ Λ' := Iff.rfl

theorem product_lattice_preserves_unit {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)} (h : IsFullLattice2 Λ) (h' : IsFullLattice2 Λ') :
    IsFullLattice2 (prob Φ Λ Λ') := by
  haveI := h.1
  haveI := h'.1
  refine ⟨DiscreteTopology.of_continuous_injective (β := Λ × Λ')
    (f := fun w : prob Φ Λ Λ' => (⟨(Φ w).1, w.2.1⟩, ⟨(Φ w).2, w.2.2⟩)) ?_ fun w w' e => ?_, eq_top_iff.2 fun w _ => ?_⟩
  · have c : Continuous fun w : prob Φ Λ Λ' => Φ w := Φ.continuous.comp continuous_subtype_val
    exact (c.fst.subtype_mk _).prodMk (c.snd.subtype_mk _)
  · exact Subtype.ext (Φ.injective (Prod.ext (congrArg (fun p : Λ × Λ' => p.1.1) e) (congrArg (fun p : Λ × Λ' => p.2.1) e)))
  · have e : w = Φ.symm ((Φ w).1, 0) + Φ.symm (0, (Φ w).2) := by
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, Φ.symm_apply_apply]
    rw [e]
    refine add_mem (mem_real_span_of_map (Φ.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℂ _ _)) h.2 (fun x hx => ?_) (Φ w).1)
      (mem_real_span_of_map (Φ.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℂ _ _)) h'.2 (fun x hx => ?_) (Φ w).2)
    · refine (mem_product_lattice_iff Φ (w := Φ.symm (x, 0))).2 ?_
      rw [Φ.apply_symm_apply]
      exact ⟨hx, zero_mem _⟩
    · refine (mem_product_lattice_iff Φ (w := Φ.symm (0, x))).2 ?_
      rw [Φ.apply_symm_apply]
      exact ⟨zero_mem _, hx⟩

theorem theta_embedding_product {μ : Type} [Fintype μ] (σ : μ ≃ I × I') {Λ : AddSubgroup (Fin g → ℂ)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {X : (Fin g → ℂ) → I → ℂ} {Y : (Fin g' → ℂ) → I' → ℂ} (h : IsProjectiveTorusParametrization (RingHom.id ℂ) Λ X) (h' : IsProjectiveTorusParametrization (RingHom.id ℂ) Λ' Y) :
    IsProjectiveTorusParametrization (RingHom.id ℂ) (prob Φ Λ Λ') fun w k => X (Φ w).1 (σ k).1 * Y (Φ w).2 (σ k).2 := by
  let p1 : (Fin m → ℂ) →L[ℂ] (Fin g → ℂ) := (ContinuousLinearMap.fst ℂ _ _).comp Φ.toContinuousLinearMap
  let p2 : (Fin m → ℂ) →L[ℂ] (Fin g' → ℂ) := (ContinuousLinearMap.snd ℂ _ _).comp Φ.toContinuousLinearMap
  have d1 : ∀ z, HasFDerivAt (fun w => X (Φ w).1) ((fderiv ℂ X (Φ z).1).comp p1) z := fun z =>
    HasFDerivAt.comp (f := p1) z (h.diff (p1 z)).hasFDerivAt p1.hasFDerivAt
  have d2 : ∀ z, HasFDerivAt (fun w => Y (Φ w).2) ((fderiv ℂ Y (Φ z).2).comp p2) z := fun z =>
    HasFDerivAt.comp (f := p2) z (h'.diff (p2 z)).hasFDerivAt p2.hasFDerivAt
  have D1 : Differentiable ℂ fun w => X (Φ w).1 := fun z => (d1 z).differentiableAt
  have D2 : Differentiable ℂ fun w => Y (Φ w).2 := fun z => (d2 z).differentiableAt
  refine ⟨differentiable_product_vector σ D1 D2, fun z => product_vector_ne_zero σ (h.ne _) (h'.ne _), fun z w => ?_, fun z t c k => ?_, ?_,
    fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · rw [mem_product_lattice_iff, map_sub, Prod.fst_sub, Prod.snd_sub, ← h.inj, ← h'.inj]
    constructor
    · rintro ⟨c, hc⟩
      refine factors_proportional_of_product_eq (c := c) (h.ne _) (h'.ne _) fun i j => ?_
      have := congrFun hc (σ.symm (i, j))
      simpa only [Equiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul] using this
    · rintro ⟨⟨a, ha⟩, b, hb⟩
      refine ⟨a * b, funext fun k => ?_⟩
      rw [ha, hb]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  · obtain ⟨⟨a, ha⟩, b, hb⟩ := derivative_proportional_factors σ D1 D2 (h.ne _) (h'.ne _) k
    rw [(d1 z).fderiv] at ha
    rw [(d2 z).fderiv] at hb
    refine Φ.injective ?_
    rw [map_zero]
    exact Prod.ext (h.hFderivInj _ (Φ t).1 a ha) (h'.hFderivInj _ (Φ t).2 b hb)
  · obtain ⟨C, hC, hc⟩ := h.hCompact2
    obtain ⟨C', hC', hc'⟩ := h'.hCompact2
    refine ⟨Φ.symm '' (C ×ˢ C'), (hC.prod hC').image Φ.symm.continuous, fun z => ?_⟩
    obtain ⟨w, m1, l1⟩ := hc (Φ z).1
    obtain ⟨w', hMem116, hwMem⟩ := hc' (Φ z).2
    refine ⟨_, ⟨(w, w'), ⟨m1, hMem116⟩, rfl⟩, ?_⟩
    rw [mem_product_lattice_iff, map_sub, Φ.apply_symm_apply]
    exact ⟨l1, hwMem⟩

def productGraphSubgroup (u : AddSubgroup ((Fin g → ℂ) × G)) (u' : AddSubgroup ((Fin g' → ℂ) × G')) : AddSubgroup ((Fin m → ℂ) × (G × G')) where
  carrier := {p | ((Φ p.1).1, p.2.1) ∈ u ∧ ((Φ p.1).2, p.2.2) ∈ u'}
  add_mem' := fun {p q} hp hq => by
    have e : Φ (p + q).1 = Φ p.1 + Φ q.1 := map_add Φ p.1 q.1
    rw [Set.mem_setOf_eq, e]
    exact ⟨add_mem hp.1 hq.1, add_mem hp.2 hq.2⟩
  zero_mem' := by
    have e : Φ (0 : (Fin m → ℂ) × (G × G')).1 = 0 := map_zero Φ
    rw [Set.mem_setOf_eq, e]
    exact ⟨zero_mem u, zero_mem u'⟩
  neg_mem' := fun {p} hp => by
    have e : Φ (-p).1 = -Φ p.1 := map_neg Φ p.1
    rw [Set.mem_setOf_eq, e]
    exact ⟨neg_mem hp.1, neg_mem hp.2⟩

theorem mem_product_level_iff {u : AddSubgroup ((Fin g → ℂ) × G)} {u' : AddSubgroup ((Fin g' → ℂ) × G')} {w : Fin m → ℂ} {a : G × G'} :
    (w, a) ∈ productGraphSubgroup Φ u u' ↔ ((Φ w).1, a.1) ∈ u ∧ ((Φ w).2, a.2) ∈ u' := Iff.rfl

theorem base_product {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} (B : Base Λ u) (B' : Base Λ' u') : Base (prob Φ Λ Λ') (productGraphSubgroup Φ u u') := by
  refine ⟨product_lattice_preserves_unit Φ B.localShiftPoint B'.localShiftPoint, ?_, fun a => ?_, ⟨fun z => and_congr (B.ker.1 _) (B'.ker.1 _), fun a h => ?_⟩,
    fun z n hn h => ?_⟩
  · obtain ⟨n, Λ₁, f, le, T⟩ := B.consequence_of_common_and_shared
    obtain ⟨n', hnPrime, f', le', T'⟩ := B'.consequence_of_common_and_shared
    exact ⟨n * n', prob Φ Λ₁ hnPrime, _, fun w hw => (mem_product_lattice_iff Φ).2 ⟨le hw.1, le' hw.2⟩, theta_embedding_product Φ finProdFinEquiv.symm T T'⟩
  · obtain ⟨z, hz⟩ := B.jet_block_map_eq_top a.1
    obtain ⟨z', hz'⟩ := B'.jet_block_map_eq_top a.2
    refine ⟨Φ.symm (z, z'), ?_⟩
    rw [mem_product_level_iff, Φ.apply_symm_apply]
    exact ⟨hz, hz'⟩
  · rw [mem_product_level_iff, map_zero] at h
    exact Prod.ext (B.ker.2 _ h.1) (B'.ker.2 _ h.2)
  · rw [mem_product_lattice_iff, map_nsmul] at h
    obtain ⟨a, ha⟩ := B.tor (Φ z).1 n hn h.1
    obtain ⟨a', ha'⟩ := B'.tor (Φ z).2 n hn h.2
    exact ⟨(a, a'), ha, ha'⟩

theorem exists_product_embedding_data {Λ : AddSubgroup (Fin g → ℂ)} {u : AddSubgroup ((Fin g → ℂ) × G)} {Λ' : AddSubgroup (Fin g' → ℂ)}
    {u' : AddSubgroup ((Fin g' → ℂ) × G')} {H : Matrix (Fin g) (Fin g) ℂ} {H' : Matrix (Fin g') (Fin g') ℂ}
    {y : G → I → Q} {y' : G' → I' → Q} (s : Scheme2 e Λ u H y) (s' : Scheme2 e Λ' u' H' y') :
    ∃ H₂, Scheme2 e (prob Φ Λ Λ') (productGraphSubgroup Φ u u') H₂ fun p => toTensor2 (y p.1) (y' p.2) := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin g) (Fin m) ℂ, ∀ w, N *ᵥ w = (Φ w).1 :=
    ⟨LinearMap.toMatrix' ((LinearMap.fst ℂ _ _).comp Φ.toLinearEquiv.toLinearMap), fun w => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N : Matrix (Fin g') (Fin m) ℂ, ∀ w, N *ᵥ w = (Φ w).2 :=
    ⟨LinearMap.toMatrix' ((LinearMap.snd ℂ _ _).comp Φ.toLinearEquiv.toLinearMap), fun w => by
      rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
      rfl⟩
  exact ⟨_, embedding_data_tensor (embedding_data_pullback (Λ := prob Φ Λ Λ') (u := productGraphSubgroup Φ u u') s N (fun l hl => by rw [hN]; exact hl.1) Prod.fst
      fun z a h => by rw [hN]; exact h.1)
    (embedding_data_pullback (Λ := prob Φ Λ Λ') (u := productGraphSubgroup Φ u u') s' N' (fun l hl => by rw [hN']; exact hl.2) Prod.snd
      fun z a h => by rw [hN']; exact h.2)⟩

end CanonicalHeights2.P.ThetaEmbeddingProducts
