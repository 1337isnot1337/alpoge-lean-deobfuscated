/- Reading edition
Transports value groups, spans, lattices and suprema along a field automorphism compatible
with the base, proving that admissibility, vanishing weights, log spans and determinant
bounds are invariant under this modular action.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields ExistsParameterWitness
open scoped NNReal Classical Matrix

namespace labelSymmetryTransport

section Value

variable {F : Type} [Field F] (σ : F ≃+* F) (V : ValuationSubring F)

def valueGroupTransport (γ : (V.comap (σ : F →+* F)).ValueGroup) : V.ValueGroup :=
  V.valuation (σ (Function.surjInv (V.comap (σ : F →+* F)).valuation_surjective γ))

theorem transport_valuation_apply (f : F) : valueGroupTransport σ V ((V.comap (σ : F →+* F)).valuation f) = V.valuation (σ f) :=
  (comap_valuation_eq_iff3 V (σ : F →+* F) _ _).1 (Function.surjInv_eq _ _)

theorem transport_le_iff (a b : (V.comap (σ : F →+* F)).ValueGroup) : valueGroupTransport σ V a ≤ valueGroupTransport σ V b ↔ a ≤ b := by
  obtain ⟨f, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective a
  obtain ⟨g, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective b
  rw [transport_valuation_apply, transport_valuation_apply]
  exact (comap_valuation_le_iff11 V (σ : F →+* F) f g).symm

theorem transport_monotone : Monotone (valueGroupTransport σ V) := fun _ _ h => (transport_le_iff σ V _ _).2 h

theorem transport_inj {a b : (V.comap (σ : F →+* F)).ValueGroup} : valueGroupTransport σ V a = valueGroupTransport σ V b ↔ a = b := by
  simp only [le_antisymm_iff, transport_le_iff]

theorem transport_mul (a b : (V.comap (σ : F →+* F)).ValueGroup) : valueGroupTransport σ V (a * b) = valueGroupTransport σ V a * valueGroupTransport σ V b := by
  obtain ⟨f, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective a
  obtain ⟨g, rfl⟩ := (V.comap (σ : F →+* F)).valuation_surjective b
  rw [← map_mul, transport_valuation_apply, transport_valuation_apply, transport_valuation_apply, map_mul, map_mul]

theorem transport_zero : valueGroupTransport σ V 0 = 0 := by
  rw [← (V.comap (σ : F →+* F)).valuation.map_zero, transport_valuation_apply, map_zero, map_zero]

theorem transport_one : valueGroupTransport σ V 1 = 1 := by
  rw [← (V.comap (σ : F →+* F)).valuation.map_one, transport_valuation_apply, map_one, map_one]

theorem transport_pow (a : (V.comap (σ : F →+* F)).ValueGroup) (n : ℕ) : valueGroupTransport σ V (a ^ n) = valueGroupTransport σ V a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, transport_one]
  | succ n ih => rw [pow_succ, transport_mul, ih, pow_succ]

theorem transport_max (a b : (V.comap (σ : F →+* F)).ValueGroup) :
    valueGroupTransport σ V (max a b) = max (valueGroupTransport σ V a) (valueGroupTransport σ V b) :=
  (transport_monotone σ V).map_max

theorem transport_finset_sup {ι : Type} (s : Finset ι) (g : ι → (V.comap (σ : F →+* F)).ValueGroup) :
    valueGroupTransport σ V (s.sup g) = s.sup fun i => valueGroupTransport σ V (g i) :=
  Finset.apply_sup_eq_sup_comp _ (transport_max σ V) (by simp only [bot_eq_zero, transport_zero])

end Value

section Span

theorem image_span_subset_span_image {R R' M M' : Type} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R' M'] (f : R → R') (T : M →+ M') (hT : ∀ (c : R) m, T (c • m) = f c • T m)
    (A : Set M) : T '' (Submodule.span R A : Set M) ⊆ Submodule.span R' (T '' A) := by
  rintro _ ⟨m, hm, rfl⟩
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [hT]; exact Submodule.smul_mem _ _ hx

theorem span_image_eq_of_span_eq {R R' M M' : Type} [Semiring R] [Semiring R'] [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R' M'] (f : R → R') (T : M →+ M') (hT : ∀ (c : R) m, T (c • m) = f c • T m)
    {A B : Set M} (h : Submodule.span R A = Submodule.span R B) :
    Submodule.span R' (T '' A) = Submodule.span R' (T '' B) := by
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨a, ha, rfl⟩
    exact image_span_subset_span_image f T hT B ⟨a, h ▸ Submodule.subset_span ha, rfl⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact image_span_subset_span_image f T hT A ⟨a, h.symm ▸ Submodule.subset_span ha, rfl⟩

end Span

section Maps

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (j : SemilinearFieldIso Ω F F)

def tensorConjugation (ρ : ℕ) : SubFamily F ρ →+ SubFamily F ρ where
  toFun g := (j.σ ∘ g.1, j.σ g.2)
  map_zero' := by ext <;> simp
  map_add' g g' := by ext <;> simp

def conjProdAddHom : F × F →+ F × F where
  toFun g := (j.σ g.1, j.σ g.2)
  map_zero' := by ext <;> simp
  map_add' g g' := by ext <;> simp

def vectorConjugation (τ : Ω ≃+* Ω) (ρ : ℕ) : (Fin ρ → Ω) →+ (Fin ρ → Ω) where
  toFun v := τ ∘ v
  map_zero' := by ext; simp
  map_add' v v' := by ext; simp

def comapSubringMap (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) : V := ⟨j.σ c, ValuationSubring.mem_comap.1 c.2⟩

theorem tensorConj_smul {ρ : ℕ} (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) (g : SubFamily F ρ) :
    tensorConjugation j ρ (c • g) = comapSubringMap j V c • tensorConjugation j ρ g := by
  ext i <;> simp [tensorConjugation, comapSubringMap, Algebra.smul_def]

theorem pairConj_smul (V : ValuationSubring F) (c : V.comap (j.σ : F →+* F)) (g : F × F) :
    conjProdAddHom j (c • g) = comapSubringMap j V c • conjProdAddHom j g := by
  ext <;> simp [conjProdAddHom, comapSubringMap, Algebra.smul_def]

def integerTransport (τ : Ω ≃+* Ω) {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a)) (c : b'.integer) : b.integer :=
  ⟨τ c, by rw [Valuation.mem_integer_iff, ← h]; exact c.2⟩

theorem vectorConj_smul (τ : Ω ≃+* Ω) {ρ : ℕ} {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a)) (c : b'.integer)
    (v : Fin ρ → Ω) : vectorConjugation τ ρ (c • v) = integerTransport τ h c • vectorConjugation τ ρ v := by
  ext i; simp [vectorConjugation, integerTransport, Subring.smul_def]

theorem mem_span_conj_iff (τ : Ω ≃+* Ω) {ρ : ℕ} {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (τ a))
    (A : Set (Fin ρ → Ω)) (w : Fin ρ → Ω) :
    τ ∘ w ∈ Submodule.span b.integer ((τ ∘ ·) '' A) ↔ w ∈ Submodule.span b'.integer A := by
  constructor
  · intro hw
    have h' : ∀ a, b a = b' (τ.symm a) := fun a => by rw [h, τ.apply_symm_apply]
    have := image_span_subset_span_image (integerTransport τ.symm h') (vectorConjugation τ.symm ρ) (vectorConj_smul τ.symm h') _ ⟨τ ∘ w, hw, rfl⟩
    have e : ∀ v : Fin ρ → Ω, τ.symm ∘ (τ ∘ v) = v := fun v => by ext; simp
    simpa [vectorConjugation, Set.image_image, e] using this
  · intro hw
    exact image_span_subset_span_image (integerTransport τ h) (vectorConjugation τ ρ) (vectorConj_smul τ h) A ⟨w, hw, rfl⟩

end Maps

section ModelIntegral

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}
  {E : Ext Ω F ρ r} {j : SemilinearFieldIso Ω F F}

theorem directions_image_action (d : Finset (GeneratorDatum Ω F ρ)) :
    (hNegS (d.image (GeneratorDatum.mapEmbedding2 j)) : Set (Fin ρ → Ω)) = (j.τ ∘ ·) '' (hNegS d : Set (Fin ρ → Ω)) := by
  simp only [hNegS, Finset.coe_image, Set.image_image]; rfl

theorem tensors_image_action (d : Finset (GeneratorDatum Ω F ρ)) :
    (auxiliaryImage (d.image (GeneratorDatum.mapEmbedding2 j)) : Set (SubFamily F ρ)) = tensorConjugation j ρ '' (auxiliaryImage d : Set (SubFamily F ρ)) := by
  simp only [auxiliaryImage, Finset.coe_image, Set.image_image]; rfl

theorem mem_lattice_action_iff {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) (d : Finset (GeneratorDatum Ω F ρ)) (v : Fin ρ → Ω) :
    j.τ ∘ v ∈ coefficientLattice b (d.image (GeneratorDatum.mapEmbedding2 j)) ↔ v ∈ coefficientLattice b' d := by
  have e : ∀ i : GeneratorDatum Ω F ρ, (GeneratorDatum.mapEmbedding2 j i).c • (j.τ ∘ v) = j.τ ∘ (i.c • v) := fun i => by
    ext; simp [GeneratorDatum.mapEmbedding2]
  simp only [coefficientLattice, Set.mem_ofPred_eq, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, e, directions_image_action, mem_span_conj_iff j.τ h]

theorem lattice_action_eq {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) (d : Finset (GeneratorDatum Ω F ρ)) :
    coefficientLattice b (d.image (GeneratorDatum.mapEmbedding2 j)) = (j.τ ∘ ·) '' coefficientLattice b' d := by
  ext v
  constructor
  · intro hWitness
    have e : j.τ ∘ (j.τ.symm ∘ v) = v := by ext; simp
    refine ⟨j.τ.symm ∘ v, (mem_lattice_action_iff h d _).1 (by rw [e]; exact hWitness), e⟩
  · rintro ⟨v, hWitness, rfl⟩
    exact (mem_lattice_action_iff h d v).2 hWitness

theorem dotProduct_conj_fixed (τ : Ω ≃+* Ω) {ι : Type} [Fintype ι] (κ v : ι → Ω) (hκ : ∀ i, τ (κ i) = κ i) :
    κ ⬝ᵥ (τ ∘ v) = τ (κ ⬝ᵥ v) := by
  simp [dotProduct, map_sum, map_mul, hκ]

theorem mulVec_conj_fixed (τ : Ω ≃+* Ω) (Ξ : Matrix (Fin r) (Fin ρ) Ω) (hFixed68 : ∀ a i, τ (Ξ a i) = Ξ a i)
    (w : Fin ρ → Ω) (a : Fin r) : (Ξ *ᵥ (τ ∘ w)) a = τ ((Ξ *ᵥ w) a) := by
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul, hFixed68]

variable (j) in
theorem sMax_action_eq (V : ValuationSubring F) (d : Finset (GeneratorDatum Ω F ρ)) :
    supScalarValuation (d.image (GeneratorDatum.mapEmbedding2 j)) V = valueGroupTransport j.σ V (supScalarValuation d (V.comap (j.σ : F →+* F))) := by
  rw [supScalarValuation, supScalarValuation, transport_finset_sup, Finset.sup_image]
  exact Finset.sup_congr rfl fun i _ => (transport_valuation_apply _ _ _).symm

variable (j) in
theorem secondSup_action_eq (V : ValuationSubring F) (d : Finset (GeneratorDatum Ω F ρ)) :
    supSecondValuation (d.image (GeneratorDatum.mapEmbedding2 j)) V = valueGroupTransport j.σ V (supSecondValuation d (V.comap (j.σ : F →+* F))) := by
  rw [supSecondValuation, supSecondValuation, transport_finset_sup, Finset.sup_image]
  exact Finset.sup_congr rfl fun i _ => (transport_valuation_apply _ _ _).symm

theorem slotDegree_comap_conj (hj : E.PreservesExtension L t j) (V : ValuationSubring F) :
    baseValuationPower t E V = valueGroupTransport j.σ V (baseValuationPower t E (V.comap (j.σ : F →+* F))) := by
  rw [baseValuationPower, baseValuationPower, transport_pow, transport_max, transport_one, transport_valuation_apply, j.comm, hj.base]

theorem sup_l_action_eq (hj : E.PreservesExtension L t j) (V : ValuationSubring F) :
    E.l.sup V.valuation = valueGroupTransport j.σ V (E.l.sup (V.comap (j.σ : F →+* F)).valuation) := by
  rw [transport_finset_sup]
  exact Finset.sup_congr rfl fun q hq => by rw [transport_valuation_apply, hj.l q hq]

theorem logHeight_comap_conj (hj : E.PreservesExtension L t j) (V : ValuationSubring F) (i : Fin ρ) :
    E.localCorrection2 V i = j.σ (E.localCorrection2 (V.comap (j.σ : F →+* F)) i) := by
  simp only [Ext.localCorrection2, ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, hj.x]
  split_ifs <;> simp [hj.h]

theorem gradeExposed_comap {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a)) {V : ValuationSubring F}
    (hV : IsUnitBounded b V) : IsUnitBounded b' (V.comap (j.σ : F →+* F)) := fun a ha => by
  rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
  exact hV _ (h a ▸ ha)

end ModelIntegral

section ModelTransport

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}
  {E : Ext Ω F ρ r} {j : SemilinearFieldIso Ω F F}

theorem tensorConj_smul_up {ρ : ℕ} (a : F) (e : Fin ρ → Ω) : tensorConjugation j ρ (a • up F e) = j.σ a • up F (j.τ ∘ e) := by
  ext i <;> simp [tensorConjugation, up, j.comm]

theorem isAdmissible_image_modularAction (hj : E.PreservesExtension L t j) {n : ℕ} {d : Finset (GeneratorDatum Ω F ρ)} (h : PreservesConstantsAndValuation E n d) :
    PreservesConstantsAndValuation E n (d.image (GeneratorDatum.mapEmbedding2 j)) := by
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, hc⟩ := h.base.1
    exact ⟨_, Finset.mem_image_of_mem _ hi, by simpa [GeneratorDatum.mapEmbedding2] using hc⟩
  · rw [directions_image_action, eq_top_iff]
    intro v _
    have hT : ∀ (c : Ω) (m : Fin ρ → Ω), vectorConjugation j.τ ρ (c • m) = j.τ c • vectorConjugation j.τ ρ m := fun c m => by
      ext; simp [vectorConjugation]
    have e : vectorConjugation j.τ ρ (j.τ.symm ∘ v) = v := by ext; simp [vectorConjugation]
    exact image_span_subset_span_image (fun c : Ω => j.τ c) (vectorConjugation j.τ ρ) hT (hNegS d : Set (Fin ρ → Ω))
      ⟨j.τ.symm ∘ v, by rw [h.base.2]; trivial, e⟩
  · have hV' : ∀ a, algebraMap Ω F a ∈ V.comap (j.σ : F →+* F) := fun a => by
      rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
      exact hV _
    obtain ⟨h1, h2, h3⟩ := h.sec _ hV'
    refine ⟨?_, ?_, ?_⟩
    · rw [sMax_action_eq, sup_l_action_eq hj, ← transport_pow, ← transport_pow, h1]
    · rw [secondSup_action_eq, sup_l_action_eq hj, ← transport_pow, ← transport_pow, h2]
    · intro i hi k
      obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hi
      have := (transport_le_iff j.σ V _ _).2 (h3 i₀ hi₀ k)
      rw [transport_valuation_apply, ← sMax_action_eq] at this
      simpa [GeneratorDatum.mapEmbedding2, logHeight_comap_conj hj V k, map_sub, map_mul] using this

theorem vanishingWeights_action (hj : E.PreservesExtension L t j) {b b' : Valuation Ω ℝ≥0} (h : ∀ a, b' a = b (j.τ a))
    {d : Finset (GeneratorDatum Ω F ρ)} {V : ValuationSubring F} (hF : LocalSpanValuationCondition t E b' d (V.comap (j.σ : F →+* F))) :
    LocalSpanValuationCondition t E b (d.image (GeneratorDatum.mapEmbedding2 j)) V := by
  obtain ⟨u, x, s, hu, hx, hs, hvu, hxV, ⟨p, hp, ⟨c, p₀, hp₀, rfl⟩, w, hwSpec⟩, heq⟩ := hF
  refine ⟨j.σ u, j.σ x, j.σ s, by simpa using hu, by simpa using hx, by simpa using hs, ?_,
    ValuationSubring.mem_comap.1 hxV, ⟨j.τ ∘ (c • p₀), (mem_lattice_action_iff h d _).2 hp,
      ⟨j.τ c, j.τ ∘ p₀, by rw [directions_image_action]; exact ⟨p₀, hp₀, rfl⟩, by ext; simp⟩, j.σ ∘ w, ?_⟩, ?_⟩
  · rw [← transport_valuation_apply, hvu, sMax_action_eq]
  · rw [tensors_image_action, span_image_eq_of_span_eq (comapSubringMap j V) (tensorConjugation j ρ) (tensorConj_smul j V) hwSpec, Set.image_union, Set.image_insert_eq,
      Set.image_singleton, Set.image_image, lattice_action_eq h d, Set.image_image]
    simp only [tensorConj_smul_up, map_div₀]
    rfl
  · have := congrArg (valueGroupTransport j.σ V) heq
    rw [transport_mul, transport_mul, transport_pow, transport_pow, transport_valuation_apply, transport_valuation_apply, ← slotDegree_comap_conj hj, ← sup_l_action_eq hj, map_mul] at this
    exact this

theorem rho_tensorConj (hj : E.PreservesExtension L t j) (g : SubFamily F ρ) : contractPair E.κ (tensorConjugation j ρ g) = conjProdAddHom j (contractPair E.κ g) := by
  ext <;> simp [contractPair, tensorConjugation, conjProdAddHom, map_sum, Algebra.smul_def, j.comm, hj.κ]

theorem pairConj_generatorPencil (hj : E.PreservesExtension L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) (s f : F) :
    conjProdAddHom j (s • logDerivativePair E.a E.X.D f) = j.σ s • logDerivativePair E.a E.X.D (j.σ f) := by
  ext <;> simp [conjProdAddHom, logDerivativePair, hj.a, hD, map_div₀]

theorem logSpan_action (hj : E.PreservesExtension L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) {d : Finset (GeneratorDatum Ω F ρ)}
    {V : ValuationSubring F} (hL : logFormSpanCondition E d (V.comap (j.σ : F →+* F))) : logFormSpanCondition E (d.image (GeneratorDatum.mapEmbedding2 j)) V := by
  intro i hi
  obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.1 hi
  have h1 := image_span_subset_span_image (comapSubringMap j V) (conjProdAddHom j) (pairConj_smul j V) _ ⟨_, hL i₀ hi₀, rfl⟩
  have e : (GeneratorDatum.mapEmbedding2 j i₀).g = tensorConjugation j ρ i₀.g := rfl
  rw [e, rho_tensorConj hj]
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨ω, ⟨i', hi', i'', hi'', rfl⟩, rfl⟩
  exact ⟨_, Finset.mem_image_of_mem _ hi', _, Finset.mem_image_of_mem _ hi'', pairConj_generatorPencil hj hD _ _⟩

theorem coordDual_action (hj : E.PreservesExtension L t j) (hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f)) {b b' : NormalizedPlace L t}
    (hm : b.IsPullbackBy j.τ b') {n : ℕ} {d : Finset (GeneratorDatum Ω F ρ)} (hF : AdmissibleLocalExtensionData L t E n b'.1 d) :
    AdmissibleLocalExtensionData L t E n b.1 (d.image (GeneratorDatum.mapEmbedding2 j)) := by
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  refine ⟨isAdmissible_image_modularAction hj hF.adm, fun V hV => vanishingWeights_action hj h (hF.span5 _ (gradeExposed_comap h hV)),
    fun V hV => logSpan_action hj hD (hF.log _ (gradeExposed_comap h hV)), ?_⟩
  obtain ⟨c, hc⟩ := hF.hPreserved3
  refine ⟨c, ?_⟩
  rw [lattice_action_eq h]
  rintro _ ⟨v, hWitness, rfl⟩
  have := hc v hWitness
  rw [h, map_mul, map_sub, hj.base, hj.const, ← dotProduct_conj_fixed j.τ _ _ hj.κ] at this
  exact this

theorem detBound_action (hj : E.PreservesExtension L t j) {b b' : NormalizedPlace L t} (hm : b.IsPullbackBy j.τ b') {d : Finset (GeneratorDatum Ω F ρ)}
    {z y : ℝ} (hP : determinantDropBound E b'.1 d z y) : determinantDropBound E b.1 (d.image (GeneratorDatum.mapEmbedding2 j)) z y := by
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  obtain ⟨m, m', h1, h2, h3, h4⟩ := hP
  have hDetMap : ∀ M : Matrix (Fin ρ) (Fin ρ) Ω, (M.map j.τ).det = j.τ M.det := fun M => by
    rw [RingEquiv.map_det]; rfl
  refine ⟨m.map j.τ, m'.map j.τ, ?_, fun k => ⟨(mem_lattice_action_iff h d _).2 (h2 k).1, fun a => ?_⟩, ?_, ?_⟩
  · rw [lattice_action_eq h]
    rintro _ ⟨v, hWitness, rfl⟩
    have : Set.range (m.map j.τ) = (j.τ ∘ ·) '' Set.range m := by
      ext w
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨m k, ⟨k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
    rw [this, mem_span_conj_iff j.τ h]
    exact h1 v hWitness
  · have e : m'.map j.τ k = j.τ ∘ m' k := rfl
    rw [e, mulVec_conj_fixed j.τ E.Ξ hj.Ξ, ← h]
    exact (h2 k).2 a
  · rw [hDetMap]
    exact (map_ne_zero _).2 h3
  · rw [hDetMap, hDetMap, ← h, ← h]
    exact h4

end ModelTransport

end labelSymmetryTransport

open labelSymmetryTransport in
theorem modular_action_invariance_proof : labelSymmetryReduction := by
  intro k L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ j hj b b' n d hm
  have hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f) := (k.form.commutesD Ω F E.X j hj.x).1
  exact ⟨coordDual_action hj hD hm, fun z y hP => detBound_action hj hm hP⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
