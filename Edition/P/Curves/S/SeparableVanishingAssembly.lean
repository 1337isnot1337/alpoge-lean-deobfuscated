/- Reading edition
Notes that subalgebras of a field act faithfully on it and assembles a separable vanishing
polynomial result from genus zero and residue prerequisites.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace separable_vanishing_assembly
theorem faithfulSMul_subalgebra {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K) :
    FaithfulSMul A K :=
  (faithfulSMul_iff_algebraMap_injective A K).2 Subtype.val_injective

end separable_vanishing_assembly

theorem separable_vanishing_assembly : StageComparisonOfPoleAndResidue := by
  classical
  intro b sd va F _ _ C x j I hj hI ht2
  obtain ⟨-, -, hgen, -⟩ := b.words' F C
  have ht : ∃ t, (j t).order = 1 := hj.1
  obtain ⟨hClosureBase, hClosureAux3, hClosureSpec⟩ := b.closureBound F C.field C.genus2 j hgen ht
  set n : ℕ := (-(j hClosureBase).order).toNat with hn
  have hOrderEq : (j hClosureBase).order = -(n : ℤ) := by omega
  have hnPos : 0 < n := by omega
  obtain ⟨hTraceHeight, hfin, hCriterion⟩ := sd F C.field C.genus2 j hgen ht hClosureBase n hClosureAux3 hOrderEq hnPos
  have hfd : FiniteDimensional (IntermediateField.adjoin F {hClosureBase}) C.field :=
    Module.finite_of_finrank_pos (by omega)
  obtain ⟨-, hClosureMem, hden, -⟩ := b.closure F C.field hClosureBase hTraceHeight hfd
  set A := integralClosure (Algebra.adjoin F {hClosureBase}) C.field with hADef
  have hA : ∀ f, f ∈ A ↔ Field.IsRegularAwayFromCenter j f := fun f => hCriterion f
  have : IsDedekindDomain A := hClosureMem
  have : FaithfulSMul A C.field := separable_vanishing_assembly.faithfulSMul_subalgebra A
  have hfr : IsFractionRing A C.field := by
    refine IsFractionRing.of_field (R := A) (K := C.field) (surj := fun z => ?_)
    obtain ⟨c, hc, hc0, hcz⟩ := hden z
    have hcMemA : c ∈ A := isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin F {hClosureBase}))
    refine ⟨⟨c * z, hcz⟩, ⟨c, hcMemA⟩, ?_⟩
    change z = c * z / c
    field_simp
  have hGenSpec := (b.place_properties F C.field C.genus2 j hgen ht).1
  have hjInjective : Function.Injective j := j.toRingHom.injective
  have hsRegular : ∀ s : A, j s.1 ∈ regularOff2 j := fun s => (hGenSpec _).2 ⟨s.1, (hA _).1 s.2, rfl⟩
  let φ : A →+* regularOff2 j :=
    { toFun := fun s => ⟨j s.1, hsRegular s⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun s s' => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun s s' => Subtype.ext (by simp) }
  have hφ : ∀ s : A, (φ s).1 = j s.1 := fun s => rfl
  have hsurj : ∀ f (a : regularOff2 j), j f = a.1 → ∃ s : A, s.1 = f ∧ φ s = a := by
    intro f a h
    obtain ⟨f', hf', hfEq⟩ := (hGenSpec a.1).1 a.2
    have : f' = f := hjInjective (hfEq.trans h.symm)
    subst this
    exact ⟨⟨f', (hA _).2 hf'⟩, rfl, Subtype.ext hfEq⟩
  set J : Ideal A := I.comap φ with hJDef2
  have hJNeBot : J ≠ ⊥ := by
    intro hJEqBot
    apply hI
    rw [Submodule.eq_bot_iff] at hJEqBot ⊢
    intro a ha
    obtain ⟨f, hf, hjfEq⟩ := (hGenSpec a.1).1 a.2
    obtain ⟨s, hs, hsa⟩ := hsurj f a hjfEq
    have : s ∈ J := by rw [hJDef2, Ideal.mem_comap, hsa]; exact ha
    rw [hJEqBot s this, map_zero] at hsa
    exact hsa.symm
  have hJRadical : J.IsRadical := by
    intro s ⟨m, hm⟩
    rw [hJDef2, Ideal.mem_comap] at hm ⊢
    exact ht2 ⟨m, by simpa [map_pow] using hm⟩
  have hMemJIff : ∀ s : A, s ∈ J ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum A, J ≤ v.asIdeal → s ∈ v.asIdeal := by
    intro s
    refine ⟨fun hs v hWitness => hWitness hs, fun H => hJRadical ?_⟩
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro p ⟨hpLe, hp⟩
    have hp0 : p ≠ ⊥ := fun e => hJNeBot (le_bot_iff.1 (e ▸ hpLe))
    exact H ⟨p, hp, hp0⟩ hpLe
  have hTfin : {v : IsDedekindDomain.HeightOneSpectrum A | J ≤ v.asIdeal}.Finite := by
    have := Ideal.finite_factors hJNeBot
    simpa only [Ideal.dvd_iff_le] using this
  let W : IsDedekindDomain.HeightOneSpectrum A → ValuationSubring C.field :=
    fun v => (v.valuation C.field).valuationSubring
  have hsMemW : ∀ v s, (s : A).1 ∈ W v := fun v s => v.valuation_le_one (K := C.field) s
  have hOverW : ∀ v, Over F (W v) := fun v c => by
    have : algebraMap F C.field c ∈ A := (hA _).2 (fun P hP _ => hP c)
    exact hsMemW v ⟨_, this⟩
  have hlt : ∀ v (f : C.field), (W v).valuation f < 1 ↔ v.valuation C.field f < 1 := fun v f =>
    ((Valuation.isEquiv_valuation_valuationSubring (v.valuation C.field)).lt_one_iff_lt_one).symm
  have hWNeTop : ∀ v, W v ≠ ⊤ := by
    intro v hWitness
    obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have h1 : v.valuation C.field s.1 < 1 := (v.valuation_lt_one_iff_mem (K := C.field) s).2 hs
    have hsNeZero : s.1 ≠ 0 := fun e => hs0 (Subtype.ext e)
    have h2 : s.1⁻¹ ∈ W v := hWitness ▸ ValuationSubring.mem_top _
    rw [Valuation.val_lt_one_iff _ hsNeZero] at h1
    exact absurd h2 (not_le.2 h1)
  obtain ⟨-, e, he⟩ := b.hKernelInput F C
  let z : IsDedekindDomain.HeightOneSpectrum A → C.X := fun v => e.symm ⟨W v, hOverW v⟩
  have hloc : ∀ v, (W v).toSubring = localRing2 (z v) := by
    intro v
    have := (he (z v)).1
    simp only [z, Equiv.apply_symm_apply] at this
    exact this
  have hVanishIff : ∀ v f, VanishesAt2 (z v) f ↔ v.valuation C.field f < 1 := fun v f =>
    ((va F C (z v) (W v) (hloc v)).1 f).trans (hlt v f)
  have hclosed : ∀ v, IsClosed {z v} := fun v => (va F C (z v) (W v) (hloc v)).2.1.2 (hWNeTop v)
  have hzNeBase : ∀ v, z v ≠ x.centre2 := by
    intro v hWitness
    have h1 : hClosureBase ∈ localRing2 (z v) := by
      rw [← hloc v]
      exact hsMemW v ⟨hClosureBase, (hA _).2 hClosureAux3⟩
    rw [hWitness, ← hj.2] at h1
    omega
  have hMemIIff : ∀ f (a : regularOff2 j), j f = a.1 →
      (a ∈ I ↔ ∀ y ∈ hTfin.toFinset.image z, VanishesAt2 y f) := by
    intro f a h
    obtain ⟨s, hsMem, hsa⟩ := hsurj f a h
    have key : a ∈ I ↔ s ∈ J := by rw [hJDef2, Ideal.mem_comap, hsa]
    rw [key, hMemJIff, Finset.forall_mem_image]
    refine forall_congr' fun v => ?_
    rw [Set.Finite.mem_toFinset, hVanishIff, ← hsMem]
    exact imp_congr_right fun _ => (v.valuation_lt_one_iff_mem (K := C.field) s).symm
  refine ⟨hTfin.toFinset.image z, ?_, ?_, hMemIIff⟩
  · intro y hy
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
    exact hclosed v
  · intro hx
    obtain ⟨v, -, hWitness⟩ := Finset.mem_image.1 hx
    exact hzNeBase v hWitness

end ArithmeticCore.SmoothCurveData
