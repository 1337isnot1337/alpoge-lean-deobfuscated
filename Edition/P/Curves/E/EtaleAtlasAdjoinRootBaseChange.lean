/- Reading edition
Proves that adjoining a root of a monic polynomial preserves an étale atlas by
transporting chart coordinates, valuation conditions, and étaleness through base change.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

open Polynomial

namespace atlas_adjoin_root_base_change

lemma valuation_eq_one_iff_mem_inv {L : Type} [Field L] (A : ValuationSubring L) (x : L) :
    A.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀]
  constructor
  · intro hx
    refine ⟨fun h0 => ?_, hx.le, by simp [hx]⟩
    simp [h0] at hx
  · rintro ⟨h0, h1, h2⟩
    have hWitness : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr h0
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr hWitness)).mp h2)

lemma comap_valuation_eq_one_iff2 {L M : Type} [Field L] [Field M] (W : ValuationSubring M)
    (φ : L →+* M) (x : L) : (W.comap φ).valuation x = 1 ↔ W.valuation (φ x) = 1 := by
  rw [valuation_eq_one_iff_mem_inv, valuation_eq_one_iff_mem_inv, ValuationSubring.mem_comap, ValuationSubring.mem_comap,
    map_inv₀, _root_.map_ne_zero]

section pushout

variable {R R' B T : Type} [CommRing R] [CommRing R'] [CommRing B] [CommRing T] [Algebra R R']
  [Algebra R B] [Algebra R T] [Algebra R' T] [Algebra B T] [IsScalarTower R R' T]
  [IsScalarTower R B T]

lemma is_pushout_of_compatible_bases {ι : Type} [Fintype ι] (b : Module.Basis ι R R')
    (c : Module.Basis ι B T) (hc : ∀ j, c j = algebraMap R' T (b j)) :
    Algebra.IsPushout R B R' T := by
  refine ⟨?_⟩
  have h1 := IsBaseChange.comp_equiv b.equivFun _ (IsBaseChange.of_fintype_basis R c)
  convert h1 using 1
  refine b.ext fun j => ?_
  classical
  simp [hc, Fintype.linearCombination_apply, Finsupp.single_apply]

lemma etale_aeval_of_pushout [Algebra.IsPushout R B R' T] (z : B)
    (hz : (aeval z : R[X] →ₐ[R] B).toRingHom.Etale) :
    (aeval (algebraMap B T z) : R'[X] →ₐ[R'] T).toRingHom.Etale := by
  let _ : Algebra R[X] R'[X] := Polynomial.algebra R R'
  let _ : Algebra R[X] B := (aeval z).toRingHom.toAlgebra
  let _ : Algebra R'[X] T := (aeval (algebraMap B T z)).toRingHom.toAlgebra
  let _ : Algebra R[X] T :=
    ((aeval (algebraMap B T z)).toRingHom.comp (mapRingHom (algebraMap R R'))).toAlgebra
  have _ : IsScalarTower R[X] R'[X] T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower R R[X] B := IsScalarTower.of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra]
  have _ : IsScalarTower R R'[X] T := IsScalarTower.of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
  have _ : IsScalarTower R' R'[X] T := IsScalarTower.of_algebraMap_eq fun r => by
    simp [RingHom.algebraMap_toAlgebra]
  have _ : IsScalarTower R[X] B T := IsScalarTower.of_algebraMap_eq' <| by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [RingHom.algebraMap_toAlgebra, ← IsScalarTower.algebraMap_apply]
    · simp [RingHom.algebraMap_toAlgebra]
  have _ : Algebra.IsPushout R[X] B R'[X] T :=
    (Algebra.IsPushout.comp_iff R R[X] R' R'[X] (T := B) (T' := T)).mp inferInstance
  exact RingHom.Etale.isStableUnderBaseChange R[X] B R'[X] T hz

end pushout

section chart2

variable {R K K' : Type} [CommRing R] [Field K] [Algebra R K] [Field K'] {h : R[X]}
  [Algebra (AdjoinRoot h) K'] (i : AdjoinRoot (h.map (algebraMap R K)) ≃+* K')

def copyIndex : K →+* K' := i.toRingHom.comp (AdjoinRoot.of _)

omit [Algebra (AdjoinRoot h) K'] in
@[simp] lemma copy_index_apply2 (f : K) : copyIndex i f = i (AdjoinRoot.of _ f) := rfl

abbrev baseChangeSubalgebra (B : Subalgebra R K) : Subalgebra (AdjoinRoot h) K' :=
  Algebra.adjoin (AdjoinRoot h) ((fun f => i (AdjoinRoot.of _ f)) '' (B : Set K))

lemma symm_map_adjoin_root_mk
    (hOfComm : ∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a)))
    (hRootComm : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) (p : R[X]) :
    i.symm (algebraMap _ K' (AdjoinRoot.mk h p)) = AdjoinRoot.mk _ (p.map (algebraMap R K)) := by
  induction p using Polynomial.induction_on with
  | C a => simp [hOfComm]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a _ => simp [hOfComm, hRootComm]

lemma mapped_mk_mem_base_changed_chart (B : Subalgebra R K)
    (hRootComm : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) (q : B[X]) :
    i (AdjoinRoot.mk _ (q.map (algebraMap B K))) ∈ baseChangeSubalgebra i B := by
  have hr : i (AdjoinRoot.root _) ∈ baseChangeSubalgebra i B := hRootComm ▸ Subalgebra.algebraMap_mem _ _
  have ha : ∀ a : B, i (AdjoinRoot.of _ (a : K)) ∈ baseChangeSubalgebra i B :=
    fun a => Algebra.subset_adjoin ⟨(a : K), a.2, rfl⟩
  induction q using Polynomial.induction_on with
  | C a => simpa using ha a
  | add p q hp hq => simpa only [Polynomial.map_add, map_add] using add_mem hp hq
  | monomial n a _ => simpa using mul_mem (ha a) (pow_mem hr (n + 1))

lemma exists_polynomial_repr_of_mem_base_change (B : Subalgebra R K)
    (hOfComm : ∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a)))
    (hRootComm : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) {y : K'}
    (hy : y ∈ baseChangeSubalgebra i B) : ∃ q : B[X], i.symm y = AdjoinRoot.mk _ (q.map (algebraMap B K)) := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact ⟨C ⟨f, hf⟩, by simp⟩
  | algebraMap r =>
    obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective r
    refine ⟨p.map (algebraMap R B), ?_⟩
    rw [symm_map_adjoin_root_mk i hOfComm hRootComm, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, by simp [hp, hq]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p * q, by simp [hp, hq]⟩

lemma chart2 (B : Subalgebra R K) (hm : h.Monic)
    (hOfComm : ∀ a, algebraMap _ K' (AdjoinRoot.of h a) = i (AdjoinRoot.of _ (algebraMap R K a)))
    (hRootComm : algebraMap _ K' (AdjoinRoot.root h) = i (AdjoinRoot.root _)) (z : K)
    (hc : IsAffineChart B z) : IsAffineChart (baseChangeSubalgebra i B) (i (AdjoinRoot.of _ z)) := by
  obtain ⟨hfr, hz, het⟩ := hc
  have hOfMem : ∀ f ∈ B, i (AdjoinRoot.of _ f) ∈ baseChangeSubalgebra i B :=
    fun f hf => Algebra.subset_adjoin ⟨f, hf, rfl⟩
  have hFracRing : IsFractionRing (baseChangeSubalgebra i B) K' := by
    have := hfr
    refine IsFractionRing.of_field _ _ fun y => ?_
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (i.symm y)
    obtain ⟨d, hdMem, hd⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) p
    have hdNe : i (AdjoinRoot.of _ (d : K)) ≠ 0 := by
      rw [← copy_index_apply2, _root_.map_ne_zero]
      exact_mod_cast nonZeroDivisors.ne_zero hdMem
    refine ⟨⟨_, mapped_mk_mem_base_changed_chart i B hRootComm (IsLocalization.integerNormalization (nonZeroDivisors B) p)⟩,
      ⟨_, hOfMem _ d.2⟩, ?_⟩
    show y = i (AdjoinRoot.mk _ _) / i (AdjoinRoot.of _ (d : K))
    rw [eq_div_iff hdNe, hd]
    simp [Algebra.smul_def, hp, mul_comm]
  let g : B →+* baseChangeSubalgebra i B :=
    ((copyIndex i).comp (algebraMap B K)).codRestrict (baseChangeSubalgebra i B) fun x => hOfMem x.1 x.2
  let _ : Algebra B (baseChangeSubalgebra i B) := g.toAlgebra
  let _ : Algebra R (baseChangeSubalgebra i B) :=
    ((algebraMap (AdjoinRoot h) (baseChangeSubalgebra i B)).comp (algebraMap R (AdjoinRoot h))).toAlgebra
  have _ : IsScalarTower R (AdjoinRoot h) (baseChangeSubalgebra i B) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower R B (baseChangeSubalgebra i B) := IsScalarTower.of_algebraMap_eq fun r => Subtype.ext <| by
    show algebraMap (AdjoinRoot h) K' (algebraMap R (AdjoinRoot h) r) =
      i (AdjoinRoot.of _ (algebraMap R K r))
    rw [AdjoinRoot.algebraMap_eq]
    exact hOfComm r
  have hdim : h.natDegree = (h.map (algebraMap R K)).natDegree := (hm.natDegree_map _).symm
  let rootPowerBasis := AdjoinRoot.powerBasis' (hm.map (algebraMap R K))
  let b : Module.Basis (Fin rootPowerBasis.dim) R (AdjoinRoot h) :=
    (AdjoinRoot.powerBasis' hm).basis.reindex (finCongr hdim)
  have hb : ∀ j, b j = AdjoinRoot.root h ^ (j : ℕ) := by
    intro j
    simp [b, PowerBasis.coe_basis]
    all_goals rfl
  let c : Fin rootPowerBasis.dim → baseChangeSubalgebra i B := fun j => algebraMap (AdjoinRoot h) (baseChangeSubalgebra i B) (b j)
  have hsum : ∀ w : Fin rootPowerBasis.dim → B, ((∑ j, w j • c j : baseChangeSubalgebra i B) : K') =
      i (∑ j, ((w j : B) : K) • rootPowerBasis.basis j) := by
    intro w
    simp [c, hb, Algebra.smul_def, g, RingHom.algebraMap_toAlgebra, hRootComm, map_sum,
      AdjoinRoot.algebraMap_eq, rootPowerBasis, PowerBasis.coe_basis]
    all_goals rfl
  have li : LinearIndependent B c := by
    rw [Fintype.linearIndependent_iff]
    intro w hw j
    have h0 : ∑ k, ((w k : B) : K) • rootPowerBasis.basis k = 0 := by
      have := congrArg Subtype.val hw
      rw [hsum, ZeroMemClass.coe_zero] at this
      exact (map_eq_zero_iff i i.injective).mp this
    have := Fintype.linearIndependent_iff.mp rootPowerBasis.basis.linearIndependent _ h0 j
    exact Subtype.ext (by simpa using this)
  have sp : ⊤ ≤ Submodule.span B (Set.range c) := by
    rintro ⟨y, hy⟩ -
    obtain ⟨q, hq⟩ := exists_polynomial_repr_of_mem_base_change i B hOfComm hRootComm hy
    have hMonicMap : (h.map (algebraMap R B)).Monic := hm.map _
    let w : Fin rootPowerBasis.dim → B := fun j => (q %ₘ h.map (algebraMap R B)).coeff j
    have e : q.map (algebraMap B K) %ₘ h.map (algebraMap R K) =
        (q %ₘ h.map (algebraMap R B)).map (algebraMap B K) := by
      rw [Polynomial.map_modByMonic _ hMonicMap, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    have hr : i.symm y = ∑ j, ((w j : B) : K) • rootPowerBasis.basis j := by
      rw [hq]
      conv_lhs => rw [← rootPowerBasis.basis.sum_repr (AdjoinRoot.mk _ (q.map (algebraMap B K)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      have hj := AdjoinRoot.powerBasisAux'_repr_apply_to_fun (hm.map (algebraMap R K))
        (AdjoinRoot.mk _ (q.map (algebraMap B K))) j
      rw [AdjoinRoot.modByMonicHom_mk, e, Polynomial.coeff_map] at hj
      exact hj
    have hw : (⟨y, hy⟩ : baseChangeSubalgebra i B) = ∑ j, w j • c j := by
      apply Subtype.ext
      rw [hsum, ← hr, i.apply_symm_apply]
    rw [hw]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  let basisSegre : Module.Basis (Fin rootPowerBasis.dim) B (baseChangeSubalgebra i B) := Module.Basis.mk li sp
  have _ : Algebra.IsPushout R B (AdjoinRoot h) (baseChangeSubalgebra i B) :=
    is_pushout_of_compatible_bases b basisSegre fun j => by simp [basisSegre, c]
  have hIntegral :=
    etale_aeval_of_pushout (R := R) (R' := AdjoinRoot h) (B := B) (T := baseChangeSubalgebra i B) ⟨z, hz⟩ het
  exact ⟨hFracRing, hOfMem z hz, hIntegral⟩

end chart2

end atlas_adjoin_root_base_change

theorem atlas_adjoin_root_base_change : AtlasAdjoinRootBaseChange := by
  intro R K K' _ _ _ _ h _ i 𝒜 hm hOfComm hRootComm hA
  have hOver : ∀ W : ValuationSubring K', Over (AdjoinRoot h) W →
      Over R (W.comap (atlas_adjoin_root_base_change.copyIndex i)) := by
    intro W hW r
    rw [ValuationSubring.mem_comap, atlas_adjoin_root_base_change.copy_index_apply2, ← hOfComm]
    exact hW _
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    exact atlas_adjoin_root_base_change.chart2 i c.1 hm hOfComm hRootComm c.2 (hA.chart2 c hc)
  · intro W hW
    obtain ⟨c, hc, hsub⟩ := hA.cover _ (hOver W hW)
    refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
    intro x hx
    dsimp only at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      exact hsub hf
    | algebraMap r => exact hW r
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · rintro W _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h1 h2 b hb
    dsimp only at h1 h2 hb ⊢
    have s1 : (c.1 : Set K) ⊆ W.comap (atlas_adjoin_root_base_change.copyIndex i) :=
      fun f hf => h1 (Algebra.subset_adjoin ⟨f, hf, rfl⟩)
    have s2 : (c'.1 : Set K) ⊆ W.comap (atlas_adjoin_root_base_change.copyIndex i) :=
      fun f hf => h2 (Algebra.subset_adjoin ⟨f, hf, rfl⟩)
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      obtain ⟨s, hs, hWitness, hSep⟩ := hA.separated _ c hc c' hc' s1 s2 f hf
      refine ⟨i (AdjoinRoot.of _ s), Algebra.subset_adjoin ⟨s, hs, rfl⟩,
        (atlas_adjoin_root_base_change.comap_valuation_eq_one_iff2 W _ s).mp hWitness, ?_⟩
      rw [← map_mul, ← map_mul]
      exact Algebra.subset_adjoin ⟨_, hSep, rfl⟩
    | algebraMap r =>
      exact ⟨1, one_mem _, by simp, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, hs, hWitness, hsx⟩ := hx
      obtain ⟨t, ht, hw, hMem169⟩ := hy
      refine ⟨s * t, mul_mem hs ht, by rw [map_mul, hWitness, hw, one_mul], ?_⟩
      have e : s * t * (x + y) = t * (s * x) + s * (t * y) := by ring
      rw [e]
      exact add_mem (mul_mem ht hsx) (mul_mem hs hMem169)
    | mul x y _ _ hx hy =>
      obtain ⟨s, hs, hWitness, hsx⟩ := hx
      obtain ⟨t, ht, hw, hMem169⟩ := hy
      refine ⟨s * t, mul_mem hs ht, by rw [map_mul, hWitness, hw, one_mul], ?_⟩
      have e : s * t * (x * y) = (s * x) * (t * y) := by ring
      rw [e]
      exact mul_mem hsx hMem169

end ArithmeticCore.SmoothCurveData
