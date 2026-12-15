/- Reading edition
Constructs the induced representation on H-equivariant functions via right translation and
an averaging projection, computes its character by a block trace formula, and identifies
its invariants with the original invariants.
-/

module

public import P.Zeta.I.InducedCharacterStatements

@[expose] public section

namespace ZetaTheory

open scoped Classical

open Module

namespace InducedRepresentation

theorem trace_pi_eq_sum {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] (T : (ι → W) →ₗ[ℂ] ι → W) :
    LinearMap.trace ℂ (ι → W) T =
      ∑ i, LinearMap.trace ℂ W
        (LinearMap.proj i ∘ₗ T ∘ₗ LinearMap.single ℂ (fun _ : ι => W) i) := by
  have hT : T = ∑ i, LinearMap.single ℂ (fun _ : ι => W) i ∘ₗ (LinearMap.proj i ∘ₗ T) := by
    refine LinearMap.ext fun v => funext fun j => ?_
    simp [LinearMap.sum_apply, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hT]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc]

theorem trace_restrict_eq_trace_comp_proj {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (S : Submodule ℂ M) (T : M →ₗ[ℂ] M) (hT : ∀ x ∈ S, T x ∈ S)
    (P : M →ₗ[ℂ] M) (hP : ∀ x, P x ∈ S) (hFixesS : ∀ x ∈ S, P x = x) :
    LinearMap.trace ℂ S (T.restrict hT) = LinearMap.trace ℂ M (T ∘ₗ P) := by
  have h1 : T.restrict hT = P.codRestrict S hP ∘ₗ (T ∘ₗ S.subtype) := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    simp [hFixesS _ (hT x x.2)]
  rw [h1, LinearMap.trace_comp_comm']
  congr 1

theorem sum_ite_eq_mem {G : Type*} [Group G] (H : Subgroup G) [Fintype H] (a : G)
    (F : H → ℂ) :
    (∑ h : H, if (h : G) = a then F h else 0) = if ha : a ∈ H then F ⟨a, ha⟩ else 0 := by
  split_ifs with ha
  · rw [Fintype.sum_eq_single ⟨a, ha⟩]
    · simp
    · intro h hCase
      rw [if_neg]
      exact fun e => hCase (Subtype.ext e)
  · refine Finset.sum_eq_zero fun h _ => ?_
    rw [if_neg]
    rintro rfl
    exact ha h.2

theorem conj_eq_inv_iff {G : Type*} [Group G] (h y g : G) :
    h⁻¹ * (y⁻¹ * g) = y⁻¹ ↔ h = y⁻¹ * g * y := by
  constructor
  · intro e
    calc h = h * y⁻¹ * y := by group
      _ = h * (h⁻¹ * (y⁻¹ * g)) * y := by rw [e]
      _ = y⁻¹ * g * y := by group
  · rintro rfl
    group

variable {G : Type*} [Group G] [Fintype G] (H : Subgroup G) {W : Type*} [AddCommGroup W]
  [Module ℂ W] (τ : Representation ℂ H W)

def equivariantSpace : Submodule ℂ (G → W) where
  carrier := {f | ∀ (h : H) (x : G), f (h * x) = τ h (f x)}
  add_mem' := by
    intro f g hf hg h x
    simp [hf h x, hg h x]
  zero_mem' := by
    intro h x
    simp
  smul_mem' := by
    intro c f hf h x
    simp [hf h x]

def rightTranslate (g : G) : (G → W) →ₗ[ℂ] G → W where
  toFun f x := f (x * g)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def subgroupEquivariantAverage : (G → W) →ₗ[ℂ] G → W where
  toFun f x := (Nat.card H : ℂ)⁻¹ • ∑ h : H, τ h⁻¹ (f (h * x))
  map_add' f g := by
    funext x
    simp [Finset.sum_add_distrib, smul_add]
  map_smul' c f := by
    funext x
    simp [Finset.smul_sum, smul_comm c]

theorem mem_equivariantSpace {f : G → W} :
    f ∈ equivariantSpace H τ ↔ ∀ (h : H) (x : G), f (h * x) = τ h (f x) := Iff.rfl

theorem averageProj_mem (f : G → W) : subgroupEquivariantAverage H τ f ∈ equivariantSpace H τ := by
  refine (mem_equivariantSpace H τ).2 fun k x => ?_
  simp only [subgroupEquivariantAverage, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.mulRight k⁻¹)]
  refine Finset.sum_congr rfl fun h _ => ?_
  simp [mul_assoc, map_mul]

theorem averageProj_of_mem {f : G → W} (hf : f ∈ equivariantSpace H τ) : subgroupEquivariantAverage H τ f = f := by
  funext x
  have hτ : ∀ h : H, τ h⁻¹ (f (h * x)) = f x := fun h => by
    rw [(mem_equivariantSpace H τ).1 hf h x, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel,
      map_one, Module.End.one_apply]
  simp only [subgroupEquivariantAverage, LinearMap.coe_mk, AddHom.coe_mk, hτ, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.card_pos.ne'), one_smul]

theorem rightTranslate_mem (g : G) :
    ∀ f ∈ equivariantSpace H τ, rightTranslate (W := W) g f ∈ equivariantSpace H τ := by
  intro f hf
  refine (mem_equivariantSpace H τ).2 fun h x => ?_
  show f (h * x * g) = τ h (f (x * g))
  rw [mul_assoc]
  exact (mem_equivariantSpace H τ).1 hf h (x * g)

noncomputable def inducedRep : Representation ℂ G (equivariantSpace H τ) where
  toFun g := (rightTranslate (W := W) g).restrict (rightTranslate_mem H τ g)
  map_one' := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    show f.1 (x * 1) = f.1 x
    rw [mul_one]
  map_mul' g₁ g₂ := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun x => ?_)
    show f.1 (x * (g₁ * g₂)) = f.1 (x * g₁ * g₂)
    rw [mul_assoc]

theorem diag_block_translate_proj (g x : G) :
    LinearMap.proj x ∘ₗ (rightTranslate g ∘ₗ subgroupEquivariantAverage H τ) ∘ₗ LinearMap.single ℂ (fun _ : G => W) x =
      (Nat.card H : ℂ)⁻¹ • ∑ h : H, if (h : G) * (x * g) = x then τ h⁻¹ else 0 := by
  refine LinearMap.ext fun w => ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
    LinearMap.smul_apply, LinearMap.sum_apply]
  show (Nat.card H : ℂ)⁻¹ • ∑ h : H, τ h⁻¹ ((Pi.single x w : G → W) (h * (x * g))) = _
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem inducedRep_character [FiniteDimensional ℂ W] (g : G) :
    (inducedRep H τ).character g = inducedFunction2 H τ.character g := by
  show LinearMap.trace ℂ _ ((rightTranslate (W := W) g).restrict (rightTranslate_mem H τ g)) = _
  rw [trace_restrict_eq_trace_comp_proj _ _ _ (subgroupEquivariantAverage H τ) (averageProj_mem H τ)
    (fun f hf => averageProj_of_mem H τ hf), trace_pi_eq_sum]
  simp only [diag_block_translate_proj, map_smul, map_sum, apply_ite (LinearMap.trace ℂ W), map_zero,
    smul_eq_mul]
  rw [inducedFunction2, ← Finset.mul_sum]
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv G)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Equiv.sum_comp (Equiv.inv H)]
  simp only [Equiv.inv_apply, inv_inv, Subgroup.coe_inv, conj_eq_inv_iff]
  exact sum_ite_eq_mem H _ (fun h => τ.character h)

theorem invariant_right_translate {f : equivariantSpace H τ} (hf : f ∈ (inducedRep H τ).invariants)
    (x g : G) : f.1 (x * g) = f.1 x := by
  have := congrArg (fun u : equivariantSpace H τ => u.1 x) ((Representation.mem_invariants _ f).1 hf g)
  exact this

noncomputable def invariantsEquiv : (inducedRep H τ).invariants ≃ₗ[ℂ] τ.invariants where
  toFun f := ⟨f.1.1 1, (Representation.mem_invariants _ _).2 fun h => by
    rw [← (mem_equivariantSpace H τ).1 f.1.2 h 1, mul_one]
    simpa using invariant_right_translate H τ f.2 1 h⟩
  invFun w := ⟨⟨fun _ => w.1, (mem_equivariantSpace H τ).2 fun h _ =>
      ((Representation.mem_invariants _ _).1 w.2 h).symm⟩,
    (Representation.mem_invariants _ _).2 fun _ => rfl⟩
  left_inv f := Subtype.ext (Subtype.ext (funext fun x => by
    show f.1.1 1 = f.1.1 x
    simpa using (invariant_right_translate H τ f.2 1 x).symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end InducedRepresentation

theorem inducedRepresentationExists_holds : inducedRepresentationExists := by
  intro G _ _ H W _ _ _ τ
  exact ⟨InducedRepresentation.equivariantSpace H τ, inferInstance, inferInstance, inferInstance,
    InducedRepresentation.inducedRep H τ, InducedRepresentation.inducedRep_character H τ,
    LinearEquiv.finrank_eq (InducedRepresentation.invariantsEquiv H τ)⟩

end ZetaTheory
