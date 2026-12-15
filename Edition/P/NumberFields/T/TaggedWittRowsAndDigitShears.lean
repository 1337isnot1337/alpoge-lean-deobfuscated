/- Reading edition
Combines finitary basis transport, shifted digit inequalities, and congruence properties
of tagged Witt rows to establish compatibility results for frame combinations.
-/

import P.NumberFields.W.WittFrameGradingsFromOrbitLines

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (LevelVector LinearGroup basisVector)

theorem rename_tagged_basis_coord : TaggedCoordinateRenaming := by
  intro p _ _ m A _ _ Z hDataZ
  have names : PrimeCoordinates.Uniform2 fun ω k =>
      coordForm (Function.Embedding.refl ℕ) (basisVector (positiveIndex A k) : LevelVector p m) ω :=
    PrimeCoordinates.ShearSymmetry.nondegenerate_coord_forms_of_embedding (Function.Embedding.refl ℕ) (1 : LinearGroup p m) (positiveIndex A)
  obtain ⟨g, hg⟩ := PrimeCoordinates.conj' names.1 hDataZ.1
      (PrimeCoordinates.Locality.same_law_of_nondegenerate names hDataZ)
  have ex : ∃ g : finiteRenamingGroup, ∀ k, rename2 g (coordForm (Function.Embedding.refl ℕ)
      (basisVector (positiveIndex A k) : LevelVector p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold chooseBasisRenaming
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

section

open scoped BigOperators
open Filter
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory.PrimeCoordinates (finitaryLinearGroup Uniform2 SampleDomain LinearGroup basisVector LevelVector)

namespace TaggedBasisTransport

variable {R : Type} [CommRing R] {A : Type} [Fintype A]

def idAddRankOneSum (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  LinearMap.id + ∑ k, (f k).smulRight (a k)

theorem shearForward_apply (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) :
    idAddRankOneSum a f x = x + ∑ k, f k x • a k := by
  simp [idAddRankOneSum]

theorem shearForward_comp_apply {a b : A → (ℕ →₀ R)} {f : A → Module.Dual R (ℕ →₀ R)}
    (h : ∀ j k, f j (b k) = 0)
    (x : ℕ →₀ R) : idAddRankOneSum a f (idAddRankOneSum b f x) = idAddRankOneSum (a + b) f x := by
  simp only [shearForward_apply, map_add, map_sum, map_smul, h, zero_smul, Finset.sum_const_zero,
      add_zero, Pi.add_apply,
    smul_add, Finset.sum_add_distrib]
  abel

theorem shearForward_zero_apply (f : A → Module.Dual R (ℕ →₀ R)) (x : ℕ →₀ R) : idAddRankOneSum 0 f x = x := by
  simp [shearForward_apply]

def shearMatrix (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0) :
    (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R) :=
  LinearEquiv.ofLinearMap (idAddRankOneSum a f) (idAddRankOneSum (-a) f)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, shearForward_comp_apply (fun j k => by simp [h]), add_neg_cancel,
          shearForward_zero_apply]; rfl)
    (LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, shearForward_comp_apply h, neg_add_cancel, shearForward_zero_apply]; rfl)

def finitaryShear (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) : finitaryLinearGroup R :=
  ⟨shearMatrix a f h, hf.mono fun n hn => by simp [shearMatrix, shearForward_apply, hn]⟩

theorem finitaryShear_apply (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (x : ℕ →₀ R) :
    (finitaryShear a f h hf).1 x = x + ∑ k, f k x • a k :=
  shearForward_apply a f x

theorem finitaryShear_apply_zero (a : A → (ℕ →₀ R)) (f : A → Module.Dual R (ℕ →₀ R)) (h : ∀ j k, f j (a k) = 0)
    (hf : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0) (ha : ∀ k, a k 0 = 0) (x : ℕ →₀ R) :
    (finitaryShear a f h hf).1 x 0 = x 0 := by
  rw [finitaryShear_apply]
  simp [ha]

theorem exists_disjoint_uniform_copy [DecidableEq A] (v : A → (ℕ →₀ R)) (ψ : A → Module.Dual R (ℕ →₀ R)) (c : A → ℕ)
    (hc : Function.Injective c) (hc0 : ∀ k, c k ≠ 0) (hZeroAt : ∀ k, v k 0 = 0)
    (hPsiZero2 : ∀ j, ψ j (Finsupp.single 0 1) = 0) (hvc : ∀ j k, v j (c k) = 0)
    (hPsiC3 : ∀ j k, ψ j (Finsupp.single (c k) 1) = 0) (hd : ∀ j k, ψ j (v k) = if j = k then 1 else 0)
    (hfin : ∀ᶠ n in atTop, ∀ k, ψ k (Finsupp.single n 1) = 0) :
    ∃ g : finitaryLinearGroup R, (∀ x, g.1 x 0 = x 0) ∧ g.1 (Finsupp.single 0 1) = Finsupp.single 0 1 ∧
      ∀ k, g.1 (Finsupp.single (c k) 1) = v k := by
  let f : A → Module.Dual R (ℕ →₀ R) := fun k => Finsupp.lapply (c k)
  have h1 : ∀ j k, f j (v k) = 0 := fun j k => by simp [f, hvc]
  have hf1 : ∀ᶠ n in atTop, ∀ k, f k (Finsupp.single n 1) = 0 :=
    eventually_all.2 fun k => (eventually_ne_atTop (c k)).mono fun n hn => by
      simp [f, Ne.symm hn]
  have h2 : ∀ j k, ψ j ((fun k => -Finsupp.single (c k) (1 : R)) k) = 0 := fun j k => by simp [hPsiC3]
  let E₁ := finitaryShear v f h1 hf1
  let E₂ := finitaryShear (fun k => -Finsupp.single (c k) (1 : R)) ψ h2 hfin
  have hmul : ∀ x, (E₂ * E₁).1 x = E₂.1 (E₁.1 x) := fun x => rfl
  refine ⟨E₂ * E₁, fun x => ?_, ?_, fun k => ?_⟩
  · rw [hmul, finitaryShear_apply_zero _ _ _ _ (fun k => by simp [hc0 k]),
      finitaryShear_apply_zero _ _ _ _ hZeroAt]
  · rw [hmul, finitaryShear_apply, finitaryShear_apply]
    simp [f, hPsiZero2, hc0]
  · rw [hmul, finitaryShear_apply, finitaryShear_apply]
    simp [f, Finsupp.single_apply, hc.eq_iff, hPsiC3, hd]

theorem exists_preimage_of_nondegenerate {Γ : Type} [Fintype Γ] {E : SampleDomain → Γ} (h : Uniform2 E) (c : Γ) : ∃ ω,
    E ω = c := by
  by_contra hNonzero
  push Not at hNonzero
  have hs : {ω | E ω = c} = ∅ := Set.eq_empty_of_forall_notMem fun ω => hNonzero ω
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨c⟩)
  have h2 := h.2 c
  simp only [AuxiliaryTheory.PrimeCoordinates.prob, hs, MeasureTheory.measureReal_empty] at h2
  exact one_div_ne_zero hpos.ne' h2.symm

theorem tagNode_pos_le_card (A : Type) [Fintype A] (k : A) : 0 < positiveIndex A k ∧ positiveIndex A k ≤
    Fintype.card A := by
  have := (Fintype.equivFin A k).isLt
  change 0 < (Fintype.equivFin A k : ℕ) + 1 ∧ (Fintype.equivFin A k : ℕ) + 1 ≤ Fintype.card A
  omega

theorem mem_identity_hyp_iff_coord_zero {p m : ℕ} (x : LevelVector p m) : x ∈ AuxiliaryTheory.CoordinateModels.hyp (1 : LinearGroup p m) 0 ↔ x 0 = 0 := by
  have : AuxiliaryTheory.CoordinateModels.hyp (1 : LinearGroup p m) 0 = Finsupp.supported _ _ ({0}ᶜ : Set ℕ) := by
    rw [Finsupp.supported_eq_span_single]
    rfl
  rw [this, Finsupp.mem_supported]
  simp only [Set.subset_def, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_compl_iff,
      Set.mem_singleton_iff]
  exact ⟨fun h => by_contra fun h0 => h 0 h0 rfl, fun h0 l hl hEqZero => hl (hEqZero ▸ h0)⟩

end TaggedBasisTransport

theorem tagged_basis_transport : TaggedBasisTransport := by
  intro p _ m A A' _ _ _ _ Z L _ hZL
  classical
  have hy : ∀ j : A, ∃ y : A' → ZMod (p ^ (m + 1)),
      ∀ k, ∑ β, (L k β : ZMod (p ^ (m + 1))) * y β = if k = j then 1 else 0 := fun j => by
    obtain ⟨ω, hω⟩ := TaggedBasisTransport.exists_preimage_of_nondegenerate hZL (fun k => if k = j then 1 else 0)
    exact ⟨fun β => Z β ω, fun k => congrFun hω k⟩
  choose y hy using hy
  let c : A → ℕ := fun k => positiveIndex A k + (Fintype.card A + Fintype.card A')
  have hc : Function.Injective c := fun a b h => (positiveIndex A).injective (by simpa [c] using h)
  have hA := TaggedBasisTransport.tagNode_pos_le_card A
  have hA' := TaggedBasisTransport.tagNode_pos_le_card A'
  have hTagNeCopy : ∀ j k, positiveIndex A j ≠ c k := fun j k => by
    obtain ⟨-, h⟩ := hA j; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  have hAvoidsColors : ∀ β k, positiveIndex A' β ≠ c k := fun β k => by
    obtain ⟨-, h⟩ := hA' β; obtain ⟨h', -⟩ := hA k; simp only [c]; omega
  obtain ⟨S, hS0, hSDisjoint, hS⟩ := TaggedBasisTransport.exists_disjoint_uniform_copy (R := ZMod (p ^ (m + 1)))
    (fun k => Finsupp.single (positiveIndex A k) 1) (fun j => Finsupp.lapply (positiveIndex A j)) c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => by simp [(hA k).1.ne'])
    (fun j => by simp [(hA j).1.ne]) (fun j k => by simp [hTagNeCopy j k])
        (fun j k => by simp [Ne.symm (hTagNeCopy j k)])
    (fun j k => by simp [Finsupp.single_apply, (positiveIndex A).injective.eq_iff, eq_comm])
    ((eventually_gt_atTop (Fintype.card A)).mono fun n hn k => by
      obtain ⟨-, h⟩ := hA k; simp [Finsupp.single_apply]; omega)
  let v : A → (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun k => ∑ β, (L k β : ZMod (p ^ (m + 1))) • Finsupp.single (positiveIndex A' β) 1
  let ψ : A → Module.Dual (ZMod (p ^ (m + 1))) (ℕ →₀ ZMod (p ^ (m + 1))) :=
    fun j => ∑ β, y j β • Finsupp.lapply (positiveIndex A' β)
  have hVZeroOffTags : ∀ k l, (∀ β, positiveIndex A' β ≠ l) → v k l = 0 := fun k l hl => by
    simp [v, hl]
  have hψ : ∀ j x, ψ j x = ∑ β, y j β * x (positiveIndex A' β) := fun j x => by simp [ψ]
  have hVAtTag : ∀ k β, v k (positiveIndex A' β) = L k β := fun k β => by
    simp [v, Finsupp.single_apply, (positiveIndex A').injective.eq_iff]
  have hOtherTagNeZero : ∀ β, positiveIndex A' β ≠ 0 := fun β => (hA' β).1.ne'
  obtain ⟨T, hTFixesZero, hTDisjoint, hT⟩ := TaggedBasisTransport.exists_disjoint_uniform_copy v ψ c hc
    (fun k => by obtain ⟨h, -⟩ := hA k; simp only [c]; omega) (fun k => hVZeroOffTags k 0 hOtherTagNeZero)
    (fun j => by simp [hψ, hOtherTagNeZero])
    (fun j k => hVZeroOffTags j _ fun β => hAvoidsColors β k)
    (fun j k => by simp [hψ, fun β => Ne.symm (hAvoidsColors β k)])
    (fun j k => by
      rw [hψ]
      simp only [hVAtTag, mul_comm (y j _)]
      rw [hy j k]
      by_cases h : j = k
      · subst h; simp
      · simp [h, Ne.symm h])
    ((eventually_gt_atTop (Fintype.card A')).mono fun n hn k => by
      have : ∀ β, n ≠ positiveIndex A' β := fun β => by obtain ⟨-, h⟩ := hA' β; omega
      simp [hψ, this])
  have hSymmSingle : ∀ k, S.1.symm (Finsupp.single (positiveIndex A k) 1) = Finsupp.single (c k) 1 := fun k =>
    (LinearEquiv.symm_apply_eq _).2 (hS k).symm
  have hSymmAtZero : ∀ x, S.1.symm x 0 = x 0 := fun x => by
    conv_rhs => rw [← LinearEquiv.apply_symm_apply S.1 x]
    exact (hS0 _).symm
  have hg : ∀ x, (T * S⁻¹).1 x = T.1 (S.1.symm x) := fun x => rfl
  have hg0 : ∀ x, (T * S⁻¹).1 x 0 = x 0 := fun x => by rw [hg, hTFixesZero, hSymmAtZero]
  refine ⟨T * S⁻¹, ?_, ?_, fun k => ?_⟩
  · refine (hg _).trans ?_
    rw [(LinearEquiv.symm_apply_eq _).2 hSDisjoint.symm, hTDisjoint]
  · ext x
    simp only [AuxiliaryTheory.CoordinateModels.modularAction, Submodule.mem_map, TaggedBasisTransport.mem_identity_hyp_iff_coord_zero]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hg0 z).trans hz
    · intro hx
      refine ⟨(T * S⁻¹).1.symm x, ?_, LinearEquiv.apply_symm_apply (T * S⁻¹).1 x⟩
      rw [← hg0, LinearEquiv.apply_symm_apply]
      exact hx
  · refine (hg _).trans ?_
    rw [hSymmSingle, hT]

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels AuxiliaryTheory.PrimeCoordinates

namespace DigitShearCompatibility

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {γ : ℝ → ℝ≥0} {n : ℕ}

theorem box_translation_interchange {E E' : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.coneGenerators n E) x) (hx' : Cone (S.coneGenerators n E) x') (hy : Cone (S.coneGenerators n E') y)
    (hy' : Cone (S.coneGenerators n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := nondegenerate_pair_iff.1 hE
  have sub := (S.generator_cone_flat_polar_fixed h₁).2
  have sub' := (S.generator_cone_flat_polar_fixed h₂).2
  exact (indep_product_formulas ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

theorem shift_shift_equiv_shift_add (hγ : isWindowWeight p γ) {κ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : DigitCombination.TaggedSlotIndex κ (S.joinedRays γ n a) (S.joinedRays γ n b))
    (s' : DigitCombination.TaggedSlotIndex κ (S.joinedRays γ n a') (S.joinedRays γ n b')) :
    DigitCombination.TaggedSlotIndex κ (S.joinedRays γ n (a + a')) (S.joinedRays γ n (b + b')) := fun E E' hE => by
  have hScaled := DigitCombination.nondegenerate_shear2 hE κ
  obtain ⟨h₁, h₂, -⟩ := nondegenerate_pair_iff.1 hE
  have h₃ := (nondegenerate_pair_iff.1 hScaled).1
  have m := fun {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) => S.line_family_mem_cone hγ hE
  rw [S.line_family_add hγ h₃, S.line_family_add hγ h₁, S.line_family_add hγ h₂,
      box_translation_interchange S hScaled (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    box_translation_interchange S hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem joinedRays_shift_of_tail_le (hγ : isWindowWeight p γ) (i : ℕ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ k, level2 a (k + i) ≤ level2 b k) :
    DigitCombination.TaggedSlotIndex ((p : ZMod (p ^ n)) ^ i * χ) (S.joinedRays γ n a) (S.joinedRays γ n b) := by
  have single : ∀ (j : Fin n) t E, Uniform2 E →
      S.joinedRays γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
          t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.line_family_single_support hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine DigitCombination.tail_dominance_induction (ι := Unit) i
    (P := fun A B => DigitCombination.TaggedSlotIndex ((p : ZMod (p ^ n)) ^ i * χ) (S.joinedRays γ n fun k => A ((), k))
      (S.joinedRays γ n fun k => B ((), k)))
    (fun A B A' B' s s' => shift_shift_equiv_shift_add S hγ s s') (fun B E E' _ => ?_) (fun _ j t hj => ?_)
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ k => hab k
  · exact congrArg (· ⊞₂ _) ((S.line_family_zero γ _).trans (S.line_family_zero γ _).symm)
  · have gen := (S.generator_digit_relation_pow_mul hγ j.2 (Nat.zero_le n) (by omega : (j : ℕ) + 1 ≤ 0 + i) χ).smul t
    refine gen.congr (single j t) fun E hE => ?_
    rw [S.generator_zero_level hγ hE]
    exact (S.line_family_zero γ E).trans (MetricCone.smul_zero2 t).symm
  · exact ((S.generator_digit_relation_pow_mul hγ j.2 j'.2 (by omega) χ).smul t).congr (single j t) (single j' t)

theorem combination_eq_two_joined_rays_box_sum (hγ : isWindowWeight p γ) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) {α β : σ} (e : α ≠ β) (a : σ × Fin n → ℝ≥0) :
    S.trivial_of_quartic_vanish γ n E a = (S.joinedRays γ n (fun j => a (α, j)) (E α) ⊞₂ S.joinedRays γ n (fun j => a (β, j))
        (E β)) ⊞₂
      coneSum ((Finset.univ.erase α).erase β) fun δ => S.joinedRays γ n (fun j => a (δ, j)) (E δ) :=
  let ⟨_, flat, mem, _⟩ := S.exists_common_flat_orthogonal_cone hE
  flat.finsetBoxSum_split_pair (u := fun δ => S.joinedRays γ n (fun j => a (δ, j)) (E δ)) e fun δ =>
    mem δ _ (S.line_family_mem_cone hγ ((nondegenerate_family_iff.1 hE).1 δ) _)

end DigitShearCompatibility

theorem digit_shear_compatibility : DigitShearCompatibility := by
  intro p _ _ W _ D S U lam m hU hI _ σ _ _ E a α γ i χ e hE hl
  have hγ := isWindowWeight_identityIndicator (p := p) hU.measurableSet hI
  have hNondegUpdate : Uniform2 fun ω δ => Function.update E α
      (fun ω => E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) δ ω := by
    simpa using DigitCombination.nondegenerate_update_of_injective hE e 1 ((p : ZMod (p ^ (m + 1))) ^ i * χ)
  rw [DigitShearCompatibility.combination_eq_two_joined_rays_box_sum S hγ hNondegUpdate e, DigitShearCompatibility.combination_eq_two_joined_rays_box_sum S hγ hE e, Function.update_self,
    Function.update_of_ne e.symm, DigitShearCompatibility.joinedRays_shift_of_tail_le S hγ i χ hl _ _ (DigitCombination.nondegenerate_fin_two_iff_pair hE e)]
  refine congrArg _ (finsetBoxSum_congr fun δ hδ => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hδ))]

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels

namespace FrameCombinationCongruence

variable {p : ℕ} [Fact p.Prime]

theorem taggedRow_apply {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) (l : ℕ) :
    taggedWittRow r l = ∑ k, if positiveIndex A k = l then r k else 0 := by
  unfold taggedWittRow
  rw [Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finsupp.single_apply]

theorem taggedRow_zero {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) : taggedWittRow r 0 = 0 := by
  rw [taggedRow_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : positiveIndex A k ≠ 0 := by simp [positiveIndex]
  simp [this]

theorem taggedRow_tagNode {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) (k : A) : taggedWittRow r (positiveIndex A k) =
    r k := by
  rw [taggedRow_apply, Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [(positiveIndex A).injective.ne hb]
  · simp

theorem taggedRow_congrMod {A : Type} [Fintype A] (n : ℕ) (r r' : A → ResidueClosureWittVectors p)
    (h : ∀ k, (p : ResidueClosureWittVectors p) ^ n ∣ r k - r' k) : (taggedWittRow r).CompatibleOrder n (taggedWittRow r') := by
  intro l
  rw [taggedRow_apply, taggedRow_apply, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ => ?_
  split_ifs
  · exact h k
  · simp

theorem taggedRow_primitive_of_isFrame {A σ : Type} [Fintype A] {w : Matrix σ A (ResidueClosureWittVectors p)} (hw : IsFrame2 w)
    (α : σ) :
    (taggedWittRow (w α)).IsPrimitive3 := by
  have hNonzero : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ := Function.ne_iff.mp hNonzero
  exact ⟨positiveIndex A l, by rw [taggedRow_tagNode]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end FrameCombinationCongruence

open FrameCombinationCongruence in
theorem frame_combination_congrMod : FrameCombinationCongruence := by
  intro p _ _ _ _ _ S U lam m _ _ _ R A σ _ _ _ Z w w' a _ hw hc
  have hLineSuccEq : ∀ α (j : Fin (m + 1)), R.Λ.line (taggedWittRow (w α)) ((j : ℕ) + 1) =
      R.Λ.line (taggedWittRow (w' α)) ((j : ℕ) + 1) := fun α j =>
    R.Λ.congr _ _ _ (taggedRow_zero _) (taggedRow_zero _) (taggedRow_primitive_of_isFrame hw α) (by omega)
      (taggedRow_congrMod _ _ _ (hc α))
  unfold orbitFrameCombination
  simp only [hLineSuccEq]

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace FrameCombinationRenaming

variable {p : ℕ} [Fact p.Prime]

theorem rename_mul {Γ : Type} (a b : finiteRenamingGroup) (Z : SampleDomain → Γ) : rename2 (a * b) Z = rename2 a (rename2 b Z) :=
  rfl

theorem liftedGeneratorAction_one {m : ℕ} (v : WittCoordinates3 p) : liftedGeneratorAction (1 : LinearGroup p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : ResidueClosureWittVectors p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold liftedGeneratorAction
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [liftLevelVector, basisVector, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem taggedRow_zero {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) : taggedWittRow r 0 = 0 := by
  simp [taggedWittRow, Finsupp.finsetSum_apply, positiveIndex]

theorem taggedRow_tagNode {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) (k : A) : taggedWittRow r (positiveIndex A k) =
    r k := by
  simp only [taggedWittRow, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((positiveIndex A).injective.ne hb)) (by simp),
      ite_eq_left rfl]

theorem exists_tagNode_of_taggedRow_ne_zero {A : Type} [Fintype A] (r : A → ResidueClosureWittVectors p) (l : ℕ)
    (h : taggedWittRow r l ≠ 0) :
    ∃ k, positiveIndex A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [taggedWittRow, Finsupp.finsetSum_apply, hl]

theorem taggedRow_primitive_of_isFrame {A σ : Type} [Fintype A] {w : Matrix σ A (ResidueClosureWittVectors p)} (hw : IsFrame2 w)
    (α : σ) :
    (taggedWittRow (w α)).IsPrimitive3 := by
  have hNonzero : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hNonzero (funext h)
  exact ⟨positiveIndex A l, by rw [taggedRow_tagNode]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end FrameCombinationRenaming

open FrameCombinationRenaming in
theorem frame_combination_rename : FrameCombinationRenaming := by
  intro hC hM p _ _ W _ D S U lam m hU hUI hUAux R A σ _ _ _ Z w a g hDataZ hw
  have hZ' : Uniform2 (fun ω α => rename2 g (fun ω α => Z α ω) ω α) := hDataZ.rename2 g
  have line : ∀ α (j : Fin (m + 1)), (g * chooseBasisRenaming m Z) • mapFilt R.hφ
      (R.Λ.line (taggedWittRow (w α)) ((j : ℕ) + 1)) =
      chooseBasisRenaming m (fun α => rename2 g (Z α)) • mapFilt R.hφ (R.Λ.line (taggedWittRow (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI hUAux R (chooseBasisRenaming m fun α => rename2 g (Z α)) (g * chooseBasisRenaming m Z) 1
        (taggedWittRow (w α))
      ((j : ℕ) + 1) (taggedRow_zero _) (taggedRow_primitive_of_isFrame hw α) (by omega) rfl (actOn_one _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := exists_tagNode_of_taggedRow_ne_zero _ l hl
        rw [rename_mul, hC p m Z hDataZ k]
        exact (hC p m (fun α => rename2 g (Z α)) hZ' k).symm)
    rwa [liftedGeneratorAction_one] at key
  unfold orbitFrameCombination
  rw [smul_smul, PrimeCoordinates.smul_finset_box_sum, PrimeCoordinates.smul_finset_box_sum]
  congr 1
  funext α
  rw [PrimeCoordinates.smul_finset_box_sum, PrimeCoordinates.smul_finset_box_sum]
  congr 1
  funext j
  rw [smul_comm (g * chooseBasisRenaming m Z), smul_comm (chooseBasisRenaming m _), line α j]

end ArithmeticCore.NumberFields.AuxiliaryEstimates

end

end
