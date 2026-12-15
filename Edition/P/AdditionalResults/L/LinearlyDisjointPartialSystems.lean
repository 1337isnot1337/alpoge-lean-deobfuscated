/- Reading edition
Defines linear disjointness and countable partial isomorphism systems between two
valued-subfield structures, builds systems from linearly independent bases, and proves
conservative extensions absorbing base-field elements, generated-field elements, and
polynomials.
-/

import P.AdditionalResults.P.PadicBackAndForthExtension

namespace Computable2.BackAndForth

open Polynomial Module IntermediateField
open scoped TensorProduct

variable {Ω Ω' : Type} [Field Ω] [Field Ω']

def PreservesLinearIndependence (k : Type) [Field k] (P : Subfield Ω) {T : Type} [CommRing T] [Algebra k T]
    (τ : T →+* Ω) : Prop :=
  ∀ (ι : Type) (s : ι → T), LinearIndependent k s → LinearIndependent P fun i => τ (s i)

theorem linearIndependent_of_eq {R M ι : Type} [Ring R] [AddCommGroup M] [Module R M] {v w : ι → M}
    (h : LinearIndependent R v) (e : ∀ i, v i = w i) : LinearIndependent R w := funext e ▸ h

section
variable {k T : Type} [Field k] [CommRing T] [Algebra k T] {P : Subfield Ω} {τ : T →+* Ω}

theorem linear_disjoint_of_basis (f : k →+* P) (h : ∀ c, τ (algebraMap k T c) = f c) {ι : Type}
    (b : Basis ι k T) (hb : LinearIndependent P fun i => τ (b i)) : PreservesLinearIndependence k P τ := by
  let _ : Algebra k P := f.toAlgebra
  let _ : Algebra k Ω := (P.subtype.comp f).toAlgebra
  have : IsScalarTower k P Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let σ : T →ₐ[k] Ω := { τ with commutes' := h }
  have h1 : Function.Injective (σ.toLinearMap.liftBaseChange P) :=
    LinearMap.injective_of_linearIndependent (Algebra.TensorProduct.basis P b).span_eq
      (linearIndependent_of_eq hb fun i => by
        rw [Function.comp_apply, Algebra.TensorProduct.basis_apply,
          LinearMap.liftBaseChange_one_tmul]
        rfl)
  intro κ s hs
  exact linearIndependent_of_eq ((Module.Flat.linearIndependent_one_tmul (S := P) hs).map' _
    (LinearMap.ker_eq_bot.2 h1)) fun i => LinearMap.liftBaseChange_one_tmul _ _ _

theorem PreservesLinearIndependence.injective7 (h : PreservesLinearIndependence k P τ) : Function.Injective τ :=
  (injective_iff_map_eq_zero τ).2 fun t ht => by_contra fun h0 =>
    (h Unit (fun _ => t) (linearIndependent_unique_iff.2 h0)).ne_zero () ht

theorem PreservesLinearIndependence.fractionRingLift [IsDomain T] (h : PreservesLinearIndependence k P τ) :
    PreservesLinearIndependence k P (IsFractionRing.lift (K := FractionRing T) h.injective7) := by
  intro ι s hs
  rw [linearIndependent_iff_finset_linearIndependent] at hs ⊢
  intro F
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors T)
    fun i : F => s i
  choose t ht using hd
  have h0 : algebraMap T (FractionRing T) d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  have h1 : LinearIndependent k t := by
    refine LinearIndependent.of_comp (IsScalarTower.toAlgHom k T (FractionRing T)).toLinearMap ?_
    refine linearIndependent_of_eq ((hs F).map' (LinearMap.mulLeft k (algebraMap T (FractionRing T) d))
      (LinearMap.ker_eq_bot.2 (mul_right_injective₀ h0))) fun i => ?_
    simpa [Algebra.smul_def] using (ht i).symm
  refine LinearIndependent.of_comp (LinearMap.mulLeft P (τ d)) ?_
  refine linearIndependent_of_eq (h F t h1) fun i => ?_
  have h2 := congrArg (IsFractionRing.lift (K := FractionRing T) h.injective7) (ht i)
  simpa [Algebra.smul_def] using h2

theorem PreservesLinearIndependence.mem_hom_iff_intertwines {A : Type} [Field A] [Algebra k A] {a : A →+* Ω} (h : PreservesLinearIndependence k P a) {t : A}
    (ht : a t ∈ P) : ∃ c, algebraMap k A c = t := by
  by_contra h1
  have h2 := h (Fin 2) ![1, t] ((LinearIndependent.pair_iff' one_ne_zero).2 fun c hc =>
    h1 ⟨c, by rwa [Algebra.algebraMap_eq_smul_one]⟩)
  have h3 : LinearIndependent P ![1, a t] := by
    convert h2 using 1
    funext i
    fin_cases i <;> simp
  exact (LinearIndependent.pair_iff' one_ne_zero).1 h3 ⟨_, ht⟩ (by simp [Subfield.smul_def])

end

variable {P : Subfield Ω} {P' : Subfield Ω'}

structure PartialIsomorphism (O : ValuationSubring P) (O' : ValuationSubring P') where
  k : Type
  A : Type
  [fieldK : Field k]
  [fieldA : Field A]
  [countableK : Countable k]
  [countableA : Countable A]
  [alg : Algebra k A]
  f : k →+* P
  f' : k →+* P'
  a : A →+* Ω
  a' : A →+* Ω'
  comm : ∀ c, a (algebraMap k A c) = f c
  comm' : ∀ c, a' (algebraMap k A c) = f' c
  mat : PreservesValuationAndPowers O O' f f'
  leftUnit : PreservesLinearIndependence k P a
  rightUnit : PreservesLinearIndependence k P' a'

attribute [instance] PartialIsomorphism.fieldK PartialIsomorphism.fieldA PartialIsomorphism.countableK PartialIsomorphism.countableA PartialIsomorphism.alg

variable {O : ValuationSubring P} {O' : ValuationSubring P'}

def PartialIsomorphism.symm (S : PartialIsomorphism O O') : PartialIsomorphism O' O :=
  { k := S.k, A := S.A, f := S.f', f' := S.f, a := S.a', a' := S.a, comm := S.comm',
    comm' := S.comm, mat := ⟨fun x => (S.mat.int x).symm, fun n x => (S.mat.pow n x).symm⟩,
    leftUnit := S.rightUnit, rightUnit := S.leftUnit }

structure Le (S S₁ : PartialIsomorphism O O') (φ : S.A →+* S₁.A) : Prop where
  left : ∀ y, S₁.a (φ y) = S.a y
  right : ∀ y, S₁.a' (φ y) = S.a' y

theorem Le.symm {S S₁ : PartialIsomorphism O O'} {φ : S.A →+* S₁.A} (h : Le S S₁ φ) : Le S.symm S₁.symm φ :=
  ⟨h.2, h.1⟩

theorem Le.trans {S S₁ S₂ : PartialIsomorphism O O'} {φ : S.A →+* S₁.A} {ψ : S₁.A →+* S₂.A} (h : Le S S₁ φ)
    (h' : Le S₁ S₂ ψ) : Le S S₂ (ψ.comp φ) :=
  ⟨fun y => (h'.1 _).trans (h.1 y), fun y => (h'.2 _).trans (h.2 y)⟩

theorem exists_system_of_basis {k T ι : Type} [Field k] [Countable k] [CommRing T] [Algebra k T] [Countable ι]
    {f : k →+* P} {f' : k →+* P'} (hm : PreservesValuationAndPowers O O' f f') {τ : T →+* Ω} {τ' : T →+* Ω'}
    (h : ∀ c, τ (algebraMap k T c) = f c) (h' : ∀ c, τ' (algebraMap k T c) = f' c)
    (b : Basis ι k T) (hb : LinearIndependent P fun i => τ (b i))
    (hb' : LinearIndependent P' fun i => τ' (b i)) :
    ∃ (S : PartialIsomorphism O O') (ψ : T →+* S.A), (∀ t, S.a (ψ t) = τ t) ∧ (∀ t, S.a' (ψ t) = τ' t) ∧
      (∀ y, ∃ t u, y = ψ t / ψ u) := by
  have d := linear_disjoint_of_basis f h b hb
  have d' := linear_disjoint_of_basis f' h' b hb'
  have : IsDomain T := d.injective7.isDomain
  have : Countable T := b.repr.injective.countable
  have hs : ∀ y : FractionRing T, ∃ t u, y = algebraMap T _ t / algebraMap T _ u := fun y =>
    let ⟨t, u, _, e⟩ := IsFractionRing.div_surjective (A := T) y
    ⟨t, u, e.symm⟩
  have : Countable (FractionRing T) := Function.Surjective.countable
    (f := fun x : T × T => algebraMap T (FractionRing T) x.1 / algebraMap T _ x.2) fun y =>
      let ⟨t, u, e⟩ := hs y
      ⟨(t, u), e.symm⟩
  refine ⟨{ k := k, A := FractionRing T, f := f, f' := f', a := _, a' := _, comm := fun c => ?_,
            comm' := fun c => ?_, mat := hm, leftUnit := d.fractionRingLift, rightUnit := d'.fractionRingLift },
    algebraMap T (FractionRing T), IsFractionRing.lift_algebraMap d.injective7,
    IsFractionRing.lift_algebraMap d'.injective7, hs⟩
  · rw [IsScalarTower.algebraMap_apply k T, IsFractionRing.lift_algebraMap, h]
  · rw [IsScalarTower.algebraMap_apply k T, IsFractionRing.lift_algebraMap, h']

def PartialIsomorphism.K (S : PartialIsomorphism O O') : IntermediateField P Ω := adjoin P (Set.range S.a)

theorem PartialIsomorphism.map_mem_K (S : PartialIsomorphism O O') (y : S.A) : S.a y ∈ S.K := subset_adjoin _ _ ⟨y, rfl⟩

structure ExtendsWithin (S S₁ : PartialIsomorphism O O') (φ : S.A →+* S₁.A) : Prop extends Le S S₁ φ where
  mem : ∀ y, S₁.a y ∈ S.K
  mem' : ∀ y, S₁.a' y ∈ S.symm.K

theorem ExtendsWithin.K {S S₁ : PartialIsomorphism O O'} {φ : S.A →+* S₁.A} (h : ExtendsWithin S S₁ φ) : S₁.K = S.K :=
  le_antisymm (adjoin_le_iff.2 (Set.range_subset_iff.2 h.mem))
    (adjoin.mono _ _ _ (Set.range_subset_iff.2 fun y => ⟨_, h.left y⟩))

theorem ExtendsWithin.symm {S S₁ : PartialIsomorphism O O'} {φ : S.A →+* S₁.A} (h : ExtendsWithin S S₁ φ) : ExtendsWithin S.symm S₁.symm φ :=
  ⟨h.toLe.symm, h.mem', h.mem⟩

theorem ExtendsWithin.extends_refl (S : PartialIsomorphism O O') : ExtendsWithin S S (RingHom.id _) :=
  ⟨⟨fun _ => rfl, fun _ => rfl⟩, S.map_mem_K, S.symm.map_mem_K⟩

theorem ExtendsWithin.trans {S S₁ S₂ : PartialIsomorphism O O'} {φ : S.A →+* S₁.A} {ψ : S₁.A →+* S₂.A} (h : ExtendsWithin S S₁ φ)
    (h' : ExtendsWithin S₁ S₂ ψ) : ExtendsWithin S S₂ (ψ.comp φ) :=
  ⟨h.toLe.trans h'.toLe, fun y => h.K ▸ h'.mem y, fun y => h.symm.K ▸ h'.mem' y⟩

theorem exists_tensor_lift_into_adjoin {k k₁ A : Type} [Field k] [Field k₁] [Field A] [Algebra k A] [Algebra k k₁]
    (g : k₁ →+* P) (a : A →+* Ω) (h : ∀ c, a (algebraMap k A c) = g (algebraMap k k₁ c)) :
    ∃ τ : k₁ ⊗[k] A →+* Ω, (∀ c y, τ (c ⊗ₜ y) = g c * a y) ∧
      ∀ t, τ t ∈ adjoin P (Set.range a) := by
  let _ : Algebra k Ω := (a.comp (algebraMap k A)).toAlgebra
  let σ := Algebra.TensorProduct.productMap (R := k)
    { P.subtype.comp g with commutes' := fun c => (h c).symm } { a with commutes' := fun _ => rfl }
  refine ⟨σ.toRingHom, fun _ _ => rfl, fun t => ?_⟩
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul c y =>
    exact mul_mem (IntermediateField.algebraMap_mem _ (g c)) (subset_adjoin _ _ ⟨y, rfl⟩)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

variable {p : ℕ} [Fact p.Prime] (h : PadicValuationAxioms p O) (h' : PadicValuationAxioms p O') (hr : IsCountablySaturated O')
include h h' hr

theorem exists_same_field_ext_base (S : PartialIsomorphism O O') (x : P) : ∃ S₁ φ, ExtendsWithin S S₁ φ ∧ (x : Ω) ∈ Set.range S₁.a := by
  obtain ⟨k₁, _, _, j, g, g', e, e', hm, c, rfl⟩ := partialMatch_extend h h' hr S.mat x
  let _ := j.toAlgebra
  obtain ⟨τ, h1, h2⟩ := exists_tensor_lift_into_adjoin g S.a fun c => (S.comm c).trans (by rw [← e]; rfl)
  obtain ⟨τ', hTauSpec, h2'⟩ := exists_tensor_lift_into_adjoin g' S.a' fun c => (S.comm' c).trans (by rw [← e']; rfl)
  let b := Basis.ofVectorSpace S.k S.A
  obtain ⟨S₁, ψ, h3, h4, h5⟩ := exists_system_of_basis hm (τ := τ) (τ' := τ')
    (fun c => (h1 c 1).trans (by simp)) (fun c => (hTauSpec c 1).trans (by simp))
    (Algebra.TensorProduct.basis k₁ b)
    (by simpa [Algebra.TensorProduct.basis_apply, h1] using S.leftUnit _ _ b.linearIndependent)
    (by simpa [Algebra.TensorProduct.basis_apply, hTauSpec] using S.rightUnit _ _ b.linearIndependent)
  refine ⟨S₁, ψ.comp (Algebra.TensorProduct.includeRight (R := S.k) (A := k₁)).toRingHom,
    ⟨⟨fun y => (h3 _).trans ((h1 1 y).trans (by simp)),
      fun y => (h4 _).trans ((hTauSpec 1 y).trans (by simp))⟩, fun y => ?_, fun y => ?_⟩,
    ψ (c ⊗ₜ 1), by simp [h3, h1]⟩
  · obtain ⟨t, u, rfl⟩ := h5 y
    rw [map_div₀, h3, h3]
    exact div_mem (h2 t) (h2 u)
  · obtain ⟨t, u, rfl⟩ := h5 y
    rw [map_div₀, h4, h4]
    exact div_mem (h2' t) (h2' u)

theorem exists_extension_mem_range (S : PartialIsomorphism O O') {x : Ω} (hx : x ∈ S.K) :
    ∃ S₁ φ, ExtendsWithin S S₁ φ ∧ x ∈ Set.range S₁.a := by
  suffices ∀ S₁ φ, ExtendsWithin S S₁ φ → ∃ S₂ ψ, ExtendsWithin S₁ S₂ ψ ∧ x ∈ Set.range S₂.a from
    this S _ (ExtendsWithin.extends_refl S)
  induction hx using adjoin_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    exact fun S₁ φ h1 => ⟨S₁, _, ExtendsWithin.extends_refl S₁, φ y, h1.left y⟩
  | algebraMap x => exact fun S₁ _ _ => exists_same_field_ext_base h h' hr S₁ x
  | add x y _ _ hx hy =>
    intro S₁ φ h1
    obtain ⟨S₂, ψ, h2, u, rfl⟩ := hx S₁ φ h1
    obtain ⟨S₃, χ, h3, v, rfl⟩ := hy S₂ _ (h1.trans h2)
    exact ⟨S₃, _, h2.trans h3, χ u + v, by rw [map_add, h3.left]⟩
  | inv x _ hx =>
    intro S₁ φ h1
    obtain ⟨S₂, ψ, h2, u, rfl⟩ := hx S₁ φ h1
    exact ⟨S₂, _, h2, u⁻¹, map_inv₀ _ _⟩
  | mul x y _ _ hx hy =>
    intro S₁ φ h1
    obtain ⟨S₂, ψ, h2, u, rfl⟩ := hx S₁ φ h1
    obtain ⟨S₃, χ, h3, v, rfl⟩ := hy S₂ _ (h1.trans h2)
    exact ⟨S₃, _, h2.trans h3, χ u * v, by rw [map_mul, h3.left]⟩

theorem exists_same_field_ext_poly (S : PartialIsomorphism O O') (g : Polynomial Ω) (hg : ∀ n, g.coeff n ∈ S.K) :
    ∃ S₁ φ, ExtendsWithin S S₁ φ ∧ ∃ g₀ : S₁.A[X], g₀.map S₁.a = g := by
  have key : ∀ s : Finset ℕ, ∃ S₁ φ, ExtendsWithin S S₁ φ ∧ ∀ n ∈ s, g.coeff n ∈ Set.range S₁.a := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨S, _, ExtendsWithin.extends_refl S, by simp⟩
    | insert n s _ ih =>
      obtain ⟨S₁, φ, h1, h2⟩ := ih
      obtain ⟨S₂, ψ, h3, h4⟩ := exists_extension_mem_range h h' hr S₁ (h1.K ▸ hg n)
      refine ⟨S₂, _, h1.trans h3, Finset.forall_mem_insert .. |>.2 ⟨h4, fun m hm => ?_⟩⟩
      obtain ⟨y, hy⟩ := h2 m hm
      exact ⟨ψ y, (h3.left y).trans hy⟩
  obtain ⟨S₁, φ, h1, h2⟩ := key g.support
  refine ⟨S₁, φ, h1, (mem_lifts g).1 ((lifts_iff_coeff_lifts g).2 fun n => ?_)⟩
  by_cases hn : n ∈ g.support
  · exact h2 n hn
  · exact ⟨0, by rw [map_zero, notMem_support_iff.1 hn]⟩

end Computable2.BackAndForth
