/- Reading edition
Proves basic lemmas for valuation-ring spans of scaled sets, covering monotonicity in the
scale, insertion, rescaling membership, and transport of local packages along semilinear
maps.
-/

import P.SurfaceInequalities.W.WideScaleStepStatements

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

section

variable {F F' W W' : Type} [Field F] [Field F'] [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F' W']
  {V : ValuationSubring F} {V' : ValuationSubring F'} {S S' : Set W} {a a' c : F} {s w : W}

theorem smul_mem_scaled_span (a : F) (h : s ∈ S) : a • s ∈ scaledSpan V a S := Submodule.subset_span ⟨s, h, rfl⟩

theorem smul_mem_of_div_mem {U : Submodule V W} (ha : a ≠ 0) (hc : c / a ∈ V) (h : a • s ∈ U) : c • s ∈ U := by
  have := smul_mem_of_mem_integer hc h
  rwa [smul_smul, div_mul_cancel₀ _ ha] at this

theorem smul_mem_toFamily_of_div (ha : a ≠ 0) (hc : c / a ∈ V) (h : s ∈ S) : c • s ∈ scaledSpan V a S := smul_mem_of_div_mem ha hc (smul_mem_scaled_span a h)

theorem scaled_span_le {U : Submodule V W} (h : ∀ s ∈ S, a • s ∈ U) : scaledSpan V a S ≤ U :=
  Submodule.span_le.2 <| by
    rintro _ ⟨s, hs, rfl⟩
    exact h s hs

theorem scaled_span_mono (h : S ⊆ S') : scaledSpan V a S ≤ scaledSpan V a S' := scaled_span_le fun _ hs => smul_mem_scaled_span a (h hs)

theorem toFamily_mono_scale (ha : a' ≠ 0) (hc : a / a' ∈ V) : scaledSpan V a S ≤ scaledSpan V a' S := scaled_span_le fun _ hs => smul_mem_toFamily_of_div ha hc hs

theorem scaled_span_one : scaledSpan V 1 S = .span V S := by simp [scaledSpan]

theorem toFamily_insert : scaledSpan V a (insert s S) = scaledSpan V a {s} ⊔ scaledSpan V a S := by
  rw [scaledSpan, scaledSpan, scaledSpan, ← Submodule.span_union, ← Set.image_union, Set.singleton_union]

theorem semilinear_map_mem_of_mem_span (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : W →+ W') (hT : ∀ (a : F) w, T (a • w) = σ a • T w)
    {U : Submodule V' W'} (h : ∀ s ∈ S, T s ∈ U) (hw : w ∈ Submodule.span V S) : T w ∈ U := by
  induction hw using Submodule.span_induction with
  | mem s hs => exact h s hs
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
  | smul e x _ hx => exact (hT e x).symm ▸ smul_mem_of_mem_integer (hV e e.2) hx

theorem linear_map_mem_of_mem_span [Module F W'] (T : W →ₗ[F] W') {U : Submodule V W'} (h : ∀ s ∈ S, T s ∈ U)
    (hw : w ∈ Submodule.span V S) : T w ∈ U :=
  semilinear_map_mem_of_mem_span (RingHom.id F) (fun _ h => h) T.toAddMonoidHom T.map_smul h hw

theorem map_mem_of_scaled_images [Module F W'] (T : W →ₗ[F] W') {U : Submodule V W'} (h : ∀ s ∈ S, a • T s ∈ U)
    (hw : w ∈ scaledSpan V a S) : T w ∈ U :=
  linear_map_mem_of_mem_span T (by rintro _ ⟨s, hs, rfl⟩; exact (T.map_smul a s).symm ▸ h s hs) hw

theorem smul_mem_of_span_mem {U : Submodule V W} (c : F) (h : ∀ s ∈ S, c • s ∈ U) (hw : w ∈ Submodule.span V S) : c • w ∈ U :=
  linear_map_mem_of_mem_span (c • (LinearMap.id : W →ₗ[F] W)) h hw

theorem smul_mem_of_toFamily_mem {U : Submodule V W} (c : F) (h : ∀ s ∈ S, (c * a) • s ∈ U) (hw : w ∈ scaledSpan V a S) : c • w ∈ U :=
  smul_mem_of_span_mem c (by rintro _ ⟨s, hs, rfl⟩; exact (smul_smul c a s).symm ▸ h s hs) hw

theorem smul_semilinear_map_mem_scaled_span (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : W →+ W') (hT : ∀ (a : F) w, T (a • w) = σ a • T w)
    (c : F') {S' : Set W'} (h : ∀ s ∈ S, T s ∈ S') (hw : w ∈ scaledSpan V a S) : c • T w ∈ scaledSpan V' (c * σ a) S' :=
  smul_mem_of_toFamily_mem c (a := σ a) (fun _ hs => smul_mem_scaled_span _ hs) <| semilinear_map_mem_of_mem_span σ hV T hT
    (by rintro _ ⟨s, hs, rfl⟩; exact (hT a s).symm ▸ smul_mem_scaled_span _ (h s hs)) hw

end

theorem Loc.map {Ω F F' : Type} [Field Ω] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F'] {ρ ρ' N : ℕ}
    {V : ValuationSubring F} {V' : ValuationSubring F'} {κ : Fin ρ → Ω} {κ' : Fin ρ' → Ω} {E G G' : Set (SubFamily F ρ)}
    {E₁ H H' : Set (SubFamily F' ρ')} {Λ : Set (F × F)} {Λ' : Set (F' × F')} {p l : SubFamily F ρ} {u ξ z m : F}
    (h : Loc V N κ E G G' Λ p l u ξ z m) (σ : F →+* F') (hV : ∀ a ∈ V, σ a ∈ V') (T : SubFamily F ρ →+ SubFamily F' ρ')
    (hT : ∀ (a : F) w, T (a • w) = σ a • T w) (h2 : ∀ g, (T g).2 = σ g.2)
    (hκ : ∀ g, contractPair κ' (T g) = Prod.map σ σ (contractPair κ g)) (c : F') (hE : ∀ e ∈ E, T e ∈ E₁)
    (hΛ : ∀ ω ∈ Λ, Prod.map σ σ ω ∈ Λ') (hG : ∀ g ∈ H, g ∈ scaledSpan V' c (T '' G))
    (hG' : Submodule.span V' H' = scaledSpan V' c (T '' G')) :
    Loc V' N κ' E₁ H H' Λ' (T p) (T l) (c * σ u) (σ ξ) (σ z) (σ m) := by
  have pr : ∀ (c : F') (a : F) ω, ω ∈ scaledSpan V a Λ → c • Prod.map σ σ ω ∈ scaledSpan V' (c * σ a) Λ' := fun c a ω hω =>
    smul_semilinear_map_mem_scaled_span σ hV (σ.toAddMonoidHom.prodMap σ.toAddMonoidHom) (fun a w => by ext <;> simp) c hΛ hω
  have e : c * σ u * σ ξ = c * σ (u * ξ) := by rw [map_mul, mul_assoc]
  refine ⟨hV _ h.mem7, by simpa using hV _ h.sqMem, by simpa using hV _ h.mm, by rw [h2, h.one, map_one],
    fun g hg => ?_, fun g hg => ?_, by simpa [hκ] using pr 1 _ _ h.hLogP5, fun v hv => ?_, ?_⟩
  · refine map_mem_of_scaled_images (LinearMap.id - (LinearMap.snd F' _ _).smulRight (T l)) ?_ (hG g hg)
    rintro _ ⟨g, hg, rfl⟩
    have := smul_semilinear_map_mem_scaled_span σ hV T hT c (S' := insert (σ z • T p) E₁) ?_ (h.sec g hg)
    · simpa [e, hT, h2] using this
    · rintro _ (rfl | hs)
      · exact Or.inl (hT _ _)
      · exact Or.inr (hE _ hs)
  · refine map_mem_of_scaled_images (rhoLinear2 κ') ?_ (hG g hg)
    rintro _ ⟨g, hg, rfl⟩
    rw [rhoLinear_apply, hκ, e]
    exact pr _ _ _ (h.log g hg)
  · refine scaled_span_le ?_ (hG' ▸ Submodule.subset_span hv)
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (h.sub g hg)
    rw [map_add, smul_add, e]
    exact Submodule.add_mem_sup (smul_semilinear_map_mem_scaled_span σ hV T hT c (by simp) hy) (smul_semilinear_map_mem_scaled_span σ hV T hT c hE hy')
  · obtain ⟨y, hy, y', hy', hp⟩ := Submodule.mem_sup.1 h.gen
    rw [mul_smul, ← hT, ← hp, map_add, smul_add, e, hG']
    refine Submodule.add_mem_sup ?_ (smul_semilinear_map_mem_scaled_span σ hV T hT c hE hy')
    simpa using smul_semilinear_map_mem_scaled_span σ hV T hT c (a := 1) (fun s hs => Set.mem_image_of_mem T hs) (scaled_span_one.ge hy)

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.IsAdmissible9
