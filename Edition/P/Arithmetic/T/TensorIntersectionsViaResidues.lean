/- Reading edition
Uses additive inverses to residue maps on tensor products to show that two extended
subalgebras intersect only in common scalars under suitable hypotheses.
-/

import P.Arithmetic.T.TensorExtensionOfScalarsLemmas
import P.Arithmetic.R.ResidueTensorGluingMaps

namespace ArithmeticCore.Pipeline.TensorGluing
open coordinateData.V IsLocalRing Polynomial ChartIntegrality TensorProduct
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem exists_tensor_residue_retraction {R : Subring K} (hR : R ≤ W.toSubring) {Ω : Type} [Field Ω] [Algebra R Ω]
    [Algebra (ResidueField W) Ω]
    (c : ∀ a : R, algebraMap (ResidueField W) Ω (residue W ⟨a, hR a.2⟩) = algebraMap R Ω a)
    (S : Set (ResidualTranscendentalValuation L W)) (s : Set L) (h : ∀ V ∈ S, ∀ x ∈ gen W.toSubring s, x ∈ V.V)
    (h0 : ∀ x ∈ gen W.toSubring s, (∀ V ∈ S, V.reduce2 x = 0) →
      ∃ a : W, residue W a = 0 ∧ ∃ y ∈ gen W.toSubring s, x = algebraMap K L a * y)
    [Algebra R W.toSubring] (ha : ∀ a : R, (algebraMap R W.toSubring a : K) = a)
    (e : W.toSubring ⊗[R] gen R s ≃+* gen W.toSubring s) (he : ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y) :
    ∃ Ψ : (Ω ⊗[ResidueField W] ∀ V : S, V.1.residueField4) →+ Ω ⊗[R] gen R s,
      ∀ ω (x : gen R s), Ψ (ω ⊗ₜ fun V => V.1.reduce2 x) = ω ⊗ₜ x := by
  let ψ : W.toSubring →ₐ[R] Ω := { (algebraMap (ResidueField W) Ω).comp (residue W) with
    commutes' := fun a => (congrArg (fun b : W => algebraMap (ResidueField W) Ω (residue W b))
      (Subtype.ext (ha a))).trans (c a) }
  let τ : gen W.toSubring s →+* Ω ⊗[R] gen R s :=
    (Algebra.TensorProduct.map ψ (AlgHom.id R (gen R s))).toRingHom.comp e.symm.toRingHom
  have t : ∀ a y, τ (e (a ⊗ₜ y)) = ψ a ⊗ₜ y := fun a y => by simp [τ]
  have t' : ∀ (a : W) (x : gen W.toSubring s), τ ⟨_, mul_mem (algebraMap_mem_gen a.2) x.2⟩ =
      algebraMap (ResidueField W) Ω (residue W a) • τ x := fun a x => by
    have : (⟨_, mul_mem (algebraMap_mem_gen a.2) x.2⟩ : gen W.toSubring s) = e ((⟨a, a.2⟩ : W.toSubring) ⊗ₜ 1) * x :=
      Subtype.ext (by rw [Subring.coe_mul, he]; simp)
    rw [this, map_mul, t, Algebra.smul_def]
    rfl
  obtain ⟨Ψ, hΨ⟩ := exists_tensor_add_hom_of_ker_le (k := ResidueField W) (Ω := Ω) (residueFamily S _ h) τ.toAddMonoidHom (fun c x => by
    obtain ⟨a, rfl⟩ := residue_surjective c
    exact ⟨⟨_, mul_mem (algebraMap_mem_gen a.2) x.2⟩, funext fun V => residue_algebra_map_mul V.1 a (h _ V.2 _ x.2), t' a x⟩) (by
    rintro ⟨x, hx⟩ r
    obtain ⟨a, a0, y, hy, rfl⟩ := h0 x hx fun V hV => congrFun r ⟨V, hV⟩
    exact (t' a ⟨y, hy⟩).trans (by rw [a0, map_zero, zero_smul]))
  refine ⟨Ψ, fun ω x => ?_⟩
  have := hΨ ω (e (1 ⊗ₜ x))
  change Ψ (ω ⊗ₜ fun V => V.1.reduce2 (e (1 ⊗ₜ x))) = ω • τ _ at this
  rw [t, he] at this
  simpa [smul_tmul'] using this

theorem exists_common_scalar_of_tensor_maps_eq {R k Ω P : Type} [CommRing R] [Field k] [Field Ω] [Algebra k Ω] [Algebra R Ω] [AddCommGroup P]
    [Module k P] {A : Bool → Type} [∀ b, CommRing (A b)] [∀ b, Algebra R (A b)] {B : Type} [CommRing B] [Algebra R B]
    (ι : ∀ b, A b →ₐ[R] B) (ρ : B → P) (o : ρ 1 ≠ 0) (Φ : Ω ⊗[R] B →+ Ω ⊗[k] P) (hΦ : ∀ ω x, Φ (ω ⊗ₜ x) = ω ⊗ₜ ρ x)
    (hΨ : ∀ b, ∃ Ψ : Ω ⊗[k] P →+ Ω ⊗[R] A b, ∀ ω x, Ψ (ω ⊗ₜ ρ (ι b x)) = ω ⊗ₜ x) (S : Bool → Submodule k P)
    (hS : ∀ b x, ρ (ι b x) ∈ S b) (h : ∀ x ∈ S false, x ∈ S true → ∃ c : k, x = c • ρ 1) :
    Nontrivial (Ω ⊗[R] A false) ∧
    ∀ ε : ∀ b, Ω ⊗[R] A b, Algebra.TensorProduct.map (AlgHom.id R Ω) (ι false) (ε false) =
      Algebra.TensorProduct.map (AlgHom.id R Ω) (ι true) (ε true) → ∃ ω : Ω, ∀ b, ε b = ω ⊗ₜ 1 := by
  refine ⟨⟨1 ⊗ₜ 1, 0, fun e => one_tmul_ne_zero_of_ne_zero (k := k) (Ω := Ω) o ?_⟩, fun ε hε => ?_⟩
  · have := congrArg (fun x => Φ (Algebra.TensorProduct.map (AlgHom.id R Ω) (ι false) x)) e
    simpa only [Algebra.TensorProduct.map_tmul, hΦ, map_zero, map_one] using this
  have z : ∀ b x, (S b).mkQ.lTensor Ω (Φ (Algebra.TensorProduct.map (AlgHom.id R Ω) (ι b) x)) = 0 := fun b x => by
    induction x with
    | tmul ω x =>
      rw [Algebra.TensorProduct.map_tmul, hΦ, LinearMap.lTensor_tmul, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).2 (hS b x), tmul_zero]
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  obtain ⟨ω, hω⟩ := exists_tmul_of_quotient_maps_eq_zero o _ _ h _ (z false (ε false)) (hε ▸ z true (ε true))
  refine ⟨ω, fun b => ?_⟩
  obtain ⟨Ψ, hΨ⟩ := hΨ b
  have i : ∀ x, Ψ (Φ (Algebra.TensorProduct.map (AlgHom.id R Ω) (ι b) x)) = x := fun x => by
    induction x with
    | tmul ω x => rw [Algebra.TensorProduct.map_tmul, hΦ]; exact hΨ ω x
    | add x y hx hy => simp only [map_add, hx, hy]
  refine (i _).symm.trans (.trans (congrArg Ψ ?_) (hΨ ω 1))
  rw [map_one]
  cases b
  exacts [hω, hε ▸ hω]

theorem coe_subring_inclusion {A B : Subring L} (h : A ≤ B) (x : A) : (Subring.inclusion h x : L) = x := rfl

theorem coe_generated_ring_inclusion {R : Subring K} {s t : Set L} (h : gen R s ≤ gen R t) (x : gen R s) : (genInclusion h x : L) = x :=
  (congrArg Subtype.val (show genInclusion h x = Subring.inclusion h x from rfl)).trans (coe_subring_inclusion h x)

theorem exists_residue_algebra_of_vanishes {Ω : Type} [Field Ω] (ψ : W →+* Ω) (h : ∀ a : W, W.valuation (a : K) < 1 → ψ a = 0) :
    ∃ _ : Algebra (ResidueField W) Ω, ∀ a : W, algebraMap (ResidueField W) Ω (residue W a) = ψ a :=
  ⟨(Ideal.Quotient.lift (maximalIdeal W) ψ fun a ha => h a ((W.valuation_lt_one_iff a).1 ha)).toAlgebra,
    fun _ => rfl⟩

theorem exists_algebra_of_subring_le {R R' : Subring K} (hR : R ≤ R') : ∃ _ : Algebra R R', ∀ a : R, (algebraMap R R' a : K) = a :=
  ⟨(Subring.inclusion hR).toAlgebra, fun _ => rfl⟩

theorem mid {R : Subring K} (hR : R ≤ W.toSubring) {Ω : Type} [Field Ω] [Algebra R Ω]
    [Algebra (ResidueField W) Ω]
    (c : ∀ a : R, algebraMap (ResidueField W) Ω (residue W ⟨a, hR a.2⟩) = algebraMap R Ω a)
    (S : Set (ResidualTranscendentalValuation L W)) (ne : S.Nonempty) (s : Bool → Set L) (t : Set L) (le : ∀ b, gen R (s b) ≤ gen R t)
    (hV : ∀ b, ∀ V ∈ S, ∀ x ∈ gen W.toSubring (s b), x ∈ V.V) (ht : ∀ V ∈ S, ∀ x ∈ gen R t, x ∈ V.V)
    (hΨ : ∀ b, ∃ Ψ : (Ω ⊗[ResidueField W] ∀ V : S, V.1.residueField4) →+ Ω ⊗[R] gen R (s b),
      ∀ ω (x : gen R (s b)), Ψ (ω ⊗ₜ fun V => V.1.reduce2 x) = ω ⊗ₜ x)
    (hc : ∀ x ∈ gen W.toSubring (s false), ∀ y ∈ gen W.toSubring (s true), (∀ V ∈ S, V.reduce2 x = V.reduce2 y) →
      ∃ c, ∀ V ∈ S, V.reduce2 x = algebraMap (ResidueField W) V.residueField4 c) :
    Nontrivial (Ω ⊗[R] gen R (s false)) ∧
    ∀ ε : ∀ b, Ω ⊗[R] gen R (s b), Algebra.TensorProduct.map (AlgHom.id R Ω) (genInclusion (le false)) (ε false) =
      Algebra.TensorProduct.map (AlgHom.id R Ω) (genInclusion (le true)) (ε true) → ∃ ω : Ω, ∀ b, ε b = ω ⊗ₜ 1 := by
  obtain ⟨V₀, h₀⟩ := ne
  obtain ⟨Φ, hΦ⟩ := exists_tensor_residue_map hR c S t ht
  obtain ⟨ρ, hρ⟩ : ∃ ρ : gen R t → ∀ V : S, V.1.residueField4, ∀ x, ρ x = fun V => V.1.reduce2 x := ⟨_, fun _ => rfl⟩
  have one : ∀ V, ρ 1 V = 1 := fun V => by rw [hρ, OneMemClass.coe_one]; exact ResidualTranscendentalValuation.reduce_one4 _
  refine exists_common_scalar_of_tensor_maps_eq (A := fun b => gen R (s b)) (fun b => genInclusion (le b)) ρ
    (fun e => ?_) Φ (fun ω x => by rw [hρ]; exact hΦ ω x) (fun b => ?_) (fun b => residueImageSubmodule _ _ (hV b))
    (fun b x => ?_) ?_
  · exact one_ne_zero ((one ⟨V₀, h₀⟩).symm.trans (congrFun e _))
  · obtain ⟨Ψ, h⟩ := hΨ b
    exact ⟨Ψ, fun ω x => by rw [hρ, coe_generated_ring_inclusion]; exact h ω x⟩
  · rw [hρ, coe_generated_ring_inclusion]
    exact mem_residue_image_submodule_iff.2 ⟨x, gen_mono hR subset_rfl x.2, fun _ => rfl⟩
  · intro z hx hy
    obtain ⟨x, hx, e⟩ := mem_residue_image_submodule_iff.1 hx
    obtain ⟨y, hy, e'⟩ := mem_residue_image_submodule_iff.1 hy
    obtain ⟨c, hc⟩ := hc x hx y hy fun V v => (e ⟨V, v⟩).trans (e' ⟨V, v⟩).symm
    refine ⟨c, funext fun V => ?_⟩
    rw [← e, hc V V.2, Pi.smul_apply, one, Algebra.algebraMap_eq_smul_one]

end ArithmeticCore.Pipeline.TensorGluing
