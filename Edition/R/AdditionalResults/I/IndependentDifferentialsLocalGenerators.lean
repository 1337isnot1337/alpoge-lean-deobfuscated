/- Reading edition
Uses formal smoothness of a local quotient to obtain ideal generators with independent
residue differentials and extends finitely generated ideal equalities to principal
neighborhoods.
-/

import Mathlib
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.E.EtaleCoordinatesFromDifferentialsPart2
import R.AdditionalResults.E.EtaleCoordinatesFromDifferentials
import R.AdditionalResults.P.PrimeSpanProductRadicality

open scoped TensorProduct

namespace SchemeGeometry
namespace CoordinateDerivations2

section MultCoords

private theorem mem_smul_top_of_mem_ideal_mul {A : Type*} [CommRing A] (I J : Ideal A) (u : A)
    (hu : u ∈ I * J) (huMemJ : u ∈ J) :
    (⟨u, huMemJ⟩ : (J : Submodule A A)) ∈ I • (⊤ : Submodule A (J : Submodule A A)) := by
  classical
  have key : ∀ a ∈ I * J, a ∈ J ∧ ∀ h : a ∈ J,
      (⟨a, h⟩ : (J : Submodule A A)) ∈ I • (⊤ : Submodule A (J : Submodule A A)) := by
    intro a ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro c hc y hy
      refine ⟨Ideal.mul_mem_left _ _ hy, fun h => ?_⟩
      have heq : (⟨c * y, h⟩ : (J : Submodule A A)) = c • (⟨y, hy⟩ : (J : Submodule A A)) := by
        apply Subtype.ext
        simp only [Submodule.coe_smul, smul_eq_mul]
      rw [heq]
      exact Submodule.smul_mem_smul hc Submodule.mem_top
    · rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
      refine ⟨Ideal.add_mem _ hx1 hy1, fun h => ?_⟩
      have heq : (⟨x + y, h⟩ : (J : Submodule A A))
          = (⟨x, hx1⟩ : (J : Submodule A A)) + ⟨y, hy1⟩ := by
        apply Subtype.ext
        simp only [Submodule.coe_add]
      rw [heq]
      exact Submodule.add_mem _ (hx2 hx1) (hy2 hy1)
  exact (key u hu).2 huMemJ

private theorem residue_tensor_zero_of_mem_max_mul {A : Type*} [CommRing A] [IsLocalRing A]
    (J : Ideal A) (u : (J : Submodule A A))
    (hu : (u : A) ∈ IsLocalRing.maximalIdeal A * J) :
    (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] u = 0 := by
  classical
  have huMemMaxSmul : u ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A (J : Submodule A A)) := by
    have := mem_smul_top_of_mem_ideal_mul (IsLocalRing.maximalIdeal A) J (u : A) hu u.2
    simpa using this
  refine Submodule.smul_induction_on huMemMaxSmul ?_ ?_
  · intro c hc t _
    have hc0 : c • (1 : IsLocalRing.ResidueField A) = 0 := by
      rw [Algebra.smul_def, mul_one, IsLocalRing.ResidueField.algebraMap_eq,
        IsLocalRing.residue_eq_zero_iff]
      exact hc
    rw [← TensorProduct.smul_tmul, hc0, TensorProduct.zero_tmul]
  · intro x y hx hy
    rw [TensorProduct.tmul_add, hx, hy, add_zero]

private theorem mem_max_mul_of_residue_tensor_zero {A : Type*} [CommRing A] [IsLocalRing A]
    (J : Ideal A) (j : (J : Submodule A A))
    (h : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] j = 0) :
    (j : A) ∈ IsLocalRing.maximalIdeal A * J := by
  classical
  let P : Submodule A (J : Submodule A A) :=
    IsLocalRing.maximalIdeal A • (⊤ : Submodule A (J : Submodule A A))
  let g : A →ₗ[A] ((J : Submodule A A) →ₗ[A] ((J : Submodule A A) ⧸ P)) :=
    { toFun := fun a => a • P.mkQ
      map_add' := fun a b => by rw [add_smul]
      map_smul' := fun c a => by
        show (c * a) • P.mkQ = c • (a • P.mkQ)
        rw [mul_smul] }
  have hg0 : ∀ a ∈ IsLocalRing.maximalIdeal A, g a = 0 := by
    intro a ha
    ext u
    show (a • P.mkQ) u = 0
    rw [LinearMap.smul_apply, ← map_smul, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.smul_mem_smul ha Submodule.mem_top)
  have hMkMaxEq : ∀ a b : A,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) a
        = Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) b → g a = g b := by
    intro a b hab
    have hmem : a - b ∈ IsLocalRing.maximalIdeal A := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hab, sub_self]
    have h0 := hg0 _ hmem
    rw [map_sub, sub_eq_zero] at h0
    exact h0
  let inv : IsLocalRing.ResidueField A → A :=
    Function.surjInv (Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal A))
  have hinv : ∀ c : IsLocalRing.ResidueField A,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (inv c) = c :=
    fun c => Function.surjInv_eq
      (Ideal.Quotient.mk_surjective (I := IsLocalRing.maximalIdeal A)) c
  let resActionMap : IsLocalRing.ResidueField A →ₗ[A]
      ((J : Submodule A A) →ₗ[A] ((J : Submodule A A) ⧸ P)) :=
    { toFun := fun c => g (inv c)
      map_add' := by
        intro c d
        have hh : Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (inv (c + d))
            = Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (inv c + inv d) := by
          rw [hinv, map_add, hinv, hinv]
          rfl
        rw [hMkMaxEq _ _ hh, map_add]
      map_smul' := by
        intro a c
        have hh : Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (inv (a • c))
            = Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (a * inv c) := by
          rw [hinv, map_mul, hinv, Algebra.smul_def,
            IsLocalRing.ResidueField.algebraMap_eq]
          rfl
        show g (inv (a • c)) = a • g (inv c)
        rw [hMkMaxEq _ _ hh, ← smul_eq_mul, map_smul] }
  have hT : (TensorProduct.lift resActionMap) ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] j) = P.mkQ j := by
    show g (inv 1) j = P.mkQ j
    have hh : Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (inv 1)
        = Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) (1 : A) := by
      rw [hinv, map_one]
      rfl
    rw [hMkMaxEq _ _ hh]
    show ((1 : A) • P.mkQ) j = P.mkQ j
    rw [one_smul]
  have hMkQZero : P.mkQ j = 0 := by
    rw [← hT, h, map_zero]
  have hjMemP : j ∈ P := by
    have := hMkQZero
    rw [Submodule.mkQ_apply] at this
    exact (Submodule.Quotient.mk_eq_zero _).mp this
  refine Submodule.smul_induction_on hjMemP ?_ ?_
  · intro c hc t _
    show ((c • t : (J : Submodule A A)) : A) ∈ _
    rw [Submodule.coe_smul, smul_eq_mul]
    exact Ideal.mul_mem_mul hc t.2
  · intro x y hx hy
    show ((x + y : (J : Submodule A A)) : A) ∈ _
    rw [Submodule.coe_add]
    exact Ideal.add_mem _ hx hy

private theorem exists_lift_mod_max_mul (k : Type*) [CommRing k] (A : Type*)
    [CommRing A] [Algebra k A] [IsLocalRing A] (J : Ideal A)
    (hMapLeMax2 : J ≤ IsLocalRing.maximalIdeal A) [Algebra.FormallySmooth k (A ⧸ J)] :
    ∃ w : A → A,
      (∀ a : A, a - w a ∈ J) ∧
      (∀ a b : A, w a + w b - w (a + b) ∈ IsLocalRing.maximalIdeal A * J) ∧
      (∀ (c : k) (a : A), c • w a - w (c • a) ∈ IsLocalRing.maximalIdeal A * J) ∧
      (∀ a b : A, w a * w b - w (a * b) ∈ IsLocalRing.maximalIdeal A * J) ∧
      (∀ a : A, a ∈ J → w a ∈ IsLocalRing.maximalIdeal A * J) := by
  classical
  have hCardSmall : IsLocalRing.maximalIdeal A * J ≤ J := Ideal.mul_le_right
  have hsq : ∀ a ∈ IsLocalRing.maximalIdeal A * J, (Ideal.Quotient.mkₐ k J) a = 0 := by
    intro a ha
    rw [Ideal.Quotient.mkₐ_eq_mk]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hCardSmall ha)
  obtain ⟨ρ, hRhoMk⟩ : ∃ ρ : (A ⧸ IsLocalRing.maximalIdeal A * J) →ₐ[k] (A ⧸ J),
      ∀ a : A, ρ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A * J) a)
        = Ideal.Quotient.mk J a := by
    refine ⟨Ideal.Quotient.liftₐ (IsLocalRing.maximalIdeal A * J)
      (Ideal.Quotient.mkₐ k J) hsq, fun a => ?_⟩
    show (Ideal.Quotient.mkₐ k J) a = Ideal.Quotient.mk J a
    rw [Ideal.Quotient.mkₐ_eq_mk]
  have hSurj : Function.Surjective ρ := by
    intro c
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := J) c
    exact ⟨Ideal.Quotient.mk _ a, by rw [hRhoMk a]; exact ha⟩
  have hKerSqBot : RingHom.ker (ρ : (A ⧸ IsLocalRing.maximalIdeal A * J) →+* (A ⧸ J)) ^ 2 = ⊥ := by
    have hKerSqLe : RingHom.ker (ρ : (A ⧸ IsLocalRing.maximalIdeal A * J) →+* (A ⧸ J)) ^ 2
        = RingHom.ker (ρ : (A ⧸ IsLocalRing.maximalIdeal A * J) →+* (A ⧸ J))
          * RingHom.ker (ρ : (A ⧸ IsLocalRing.maximalIdeal A * J) →+* (A ⧸ J)) := pow_two _
    rw [hKerSqLe]
    refine le_antisymm ?_ bot_le
    rw [Ideal.mul_le]
    intro u hu v hWitness
    have hu' : ρ u = 0 := RingHom.mem_ker.mp hu
    have hv' : ρ v = 0 := RingHom.mem_ker.mp hWitness
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective u
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective v
    have ha : a ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hRhoMk a]
      exact hu'
    have hb : b ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← hRhoMk b]
      exact hv'
    refine (Submodule.mem_bot _).mpr ?_
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact (Ideal.mul_mono hMapLeMax2 (le_refl J)) (Ideal.mul_mem_mul ha hb)
  obtain ⟨σ, hσ⟩ : ∃ σ : (A ⧸ J) →ₐ[k] (A ⧸ IsLocalRing.maximalIdeal A * J),
      ∀ c, ρ (σ c) = c := by
    refine ⟨Algebra.FormallySmooth.liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ hSurj ⟨2, hKerSqBot⟩, fun c => ?_⟩
    have h := Algebra.FormallySmooth.comp_liftOfSurjective
      (AlgHom.id k (A ⧸ J)) ρ hSurj ⟨2, hKerSqBot⟩
    have h2 := DFunLike.congr_fun h c
    simpa using h2
  obtain ⟨w, hw⟩ : ∃ w : A → A, ∀ a : A,
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal A * J) (w a)
        = σ (Ideal.Quotient.mk J a) := by
    refine ⟨fun a => Function.surjInv Ideal.Quotient.mk_surjective
      (σ (Ideal.Quotient.mk J a)), fun a => ?_⟩
    exact Function.surjInv_eq Ideal.Quotient.mk_surjective _
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← hRhoMk (w a), hw a,
      hσ (Ideal.Quotient.mk J a)]
  · intro a b
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, hw a, hw b, hw (a + b), map_add,
      map_add, sub_self]
  · intro c a
    have hres : Ideal.Quotient.mk J (c • a) = c • Ideal.Quotient.mk J a := by
      rw [← Ideal.Quotient.mkₐ_eq_mk k J, map_smul]
    have hMkSmulW : Ideal.Quotient.mk (IsLocalRing.maximalIdeal A * J) (c • w a)
        = c • Ideal.Quotient.mk (IsLocalRing.maximalIdeal A * J) (w a) := by
      rw [← Ideal.Quotient.mkₐ_eq_mk k (IsLocalRing.maximalIdeal A * J), map_smul]
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hw (c • a), hMkSmulW, hres, map_smul, hw a,
      sub_self]
  · intro a b
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hw a, hw b, hw (a * b), map_mul,
      map_mul, sub_self]
  · intro a ha
    have hres : Ideal.Quotient.mk J a = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr ha
    rw [← Ideal.Quotient.eq_zero_iff_mem, hw a, hres, map_zero]

private theorem mem_max_mul_of_residue_diff_zero (k : Type*) [CommRing k] (A : Type*)
    [CommRing A] [Algebra k A] [IsLocalRing A] [Algebra k (IsLocalRing.ResidueField A)]
    [IsScalarTower k A (IsLocalRing.ResidueField A)]
    (J : Ideal A) (hMapLeMax2 : J ≤ IsLocalRing.maximalIdeal A)
    [Algebra.FormallySmooth k (A ⧸ J)]
    (x : A) (hx : x ∈ J)
    (h0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A x = 0) :
    x ∈ IsLocalRing.maximalIdeal A * J := by
  classical
  obtain ⟨w, h1, h2, h3, h4, h5⟩ := exists_lift_mod_max_mul k A J hMapLeMax2
  have hCardSmall : IsLocalRing.maximalIdeal A * J ≤ J := Ideal.mul_le_right
  have hJSqLeMaxJ : J * J ≤ IsLocalRing.maximalIdeal A * J := Ideal.mul_mono hMapLeMax2 (le_refl J)
  have hTmulRel : ∀ a b : A,
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          (⟨a + b - w (a + b), h1 (a + b)⟩ : (J : Submodule A A))
        = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (⟨a - w a, h1 a⟩ : (J : Submodule A A))
          + (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            (⟨b - w b, h1 b⟩ : (J : Submodule A A)) := by
    intro a b
    have hsplit : (⟨a + b - w (a + b), h1 (a + b)⟩ : (J : Submodule A A))
        = ((⟨a - w a, h1 a⟩ : (J : Submodule A A)) + ⟨b - w b, h1 b⟩)
          + ⟨w a + w b - w (a + b), hCardSmall (h2 a b)⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_add]
      ring
    rw [hsplit, TensorProduct.tmul_add, TensorProduct.tmul_add,
      residue_tensor_zero_of_mem_max_mul J
        (⟨w a + w b - w (a + b), hCardSmall (h2 a b)⟩ : (J : Submodule A A)) (h2 a b), add_zero]
  have hTmulSmul2 : ∀ (c : k) (u : (J : Submodule A A)),
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] ((algebraMap k A c) • u)
        = c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] u) := by
    intro c u
    rw [TensorProduct.tmul_smul]
    exact (algebra_compatible_smul A c
      ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] u)).symm
  have hTmulSmul : ∀ (c : k) (a : A),
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          (⟨c • a - w (c • a), h1 (c • a)⟩ : (J : Submodule A A))
        = (RingHom.id k) c •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            (⟨a - w a, h1 a⟩ : (J : Submodule A A))) := by
    intro c a
    show (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        (⟨c • a - w (c • a), h1 (c • a)⟩ : (J : Submodule A A))
      = c • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          (⟨a - w a, h1 a⟩ : (J : Submodule A A)))
    have hsplit : (⟨c • a - w (c • a), h1 (c • a)⟩ : (J : Submodule A A))
        = (algebraMap k A c) • (⟨a - w a, h1 a⟩ : (J : Submodule A A))
          + ⟨c • w a - w (c • a), hCardSmall (h3 c a)⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
      rw [Algebra.smul_def c a, Algebra.smul_def c (w a)]
      ring
    rw [← hTmulSmul2 c (⟨a - w a, h1 a⟩ : (J : Submodule A A)), hsplit, TensorProduct.tmul_add,
      residue_tensor_zero_of_mem_max_mul J
        (⟨c • w a - w (c • a), hCardSmall (h3 c a)⟩ : (J : Submodule A A)) (h3 c a), add_zero]
  let dMap : A →ₗ[k] (IsLocalRing.ResidueField A ⊗[A] (J : Submodule A A)) :=
    { toFun := fun a => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        (⟨a - w a, h1 a⟩ : (J : Submodule A A))
      map_add' := hTmulRel
      map_smul' := hTmulSmul }
  have hLeibniz : ∀ a b : A, dMap (a * b) = a • dMap b + b • dMap a := by
    intro a b
    show (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        (⟨a * b - w (a * b), h1 (a * b)⟩ : (J : Submodule A A))
      = a • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          (⟨b - w b, h1 b⟩ : (J : Submodule A A)))
        + b • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          (⟨a - w a, h1 a⟩ : (J : Submodule A A)))
    rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_add]
    have hLeibnizDiff : (a * b - w (a * b)) - (a * (b - w b) + b * (a - w a))
        ∈ IsLocalRing.maximalIdeal A * J := by
      have heq : (a * b - w (a * b)) - (a * (b - w b) + b * (a - w a))
          = -((a - w a) * (b - w b)) + (w a * w b - w (a * b)) := by ring
      rw [heq]
      exact Submodule.add_mem _ (neg_mem (hJSqLeMaxJ (Ideal.mul_mem_mul (h1 a) (h1 b)))) (h4 a b)
    have hsplit : (⟨a * b - w (a * b), h1 (a * b)⟩ : (J : Submodule A A))
        = (a • (⟨b - w b, h1 b⟩ : (J : Submodule A A))
            + b • (⟨a - w a, h1 a⟩ : (J : Submodule A A)))
          + ⟨(a * b - w (a * b)) - (a * (b - w b) + b * (a - w a)), hCardSmall hLeibnizDiff⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_smul, smul_eq_mul]
      ring
    rw [hsplit, TensorProduct.tmul_add,
      residue_tensor_zero_of_mem_max_mul J
        (⟨(a * b - w (a * b)) - (a * (b - w b) + b * (a - w a)), hCardSmall hLeibnizDiff⟩ :
          (J : Submodule A A)) hLeibnizDiff, add_zero]
  obtain ⟨derivJ, hDerivJ⟩ : ∃ D : Derivation k A
      (IsLocalRing.ResidueField A ⊗[A] (J : Submodule A A)),
      ∀ a : A, D a = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        (⟨a - w a, h1 a⟩ : (J : Submodule A A)) :=
    ⟨Derivation.mk' dMap hLeibniz, fun a => rfl⟩
  have hDerivJEval : derivJ x = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      (⟨x, hx⟩ : (J : Submodule A A)) := by
    rw [hDerivJ x]
    have hsplit : (⟨x, hx⟩ : (J : Submodule A A))
        = (⟨x - w x, h1 x⟩ : (J : Submodule A A)) + ⟨w x, hCardSmall (h5 x hx)⟩ := by
      apply Subtype.ext
      simp only [Submodule.coe_add]
      ring
    rw [hsplit, TensorProduct.tmul_add,
      residue_tensor_zero_of_mem_max_mul J (⟨w x, hCardSmall (h5 x hx)⟩ : (J : Submodule A A))
        (h5 x hx), add_zero]
  have hCongr := congrArg (fun z => (derivJ.liftKaehlerDifferential.liftBaseChange
    (IsLocalRing.ResidueField A)) z) h0
  have hDerivZero : derivJ x = 0 := by
    simpa [LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D] using hCongr
  have hfin : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] (⟨x, hx⟩ : (J : Submodule A A)) = 0 := by
    rw [← hDerivJEval]
    exact hDerivZero
  exact mem_max_mul_of_residue_tensor_zero J ⟨x, hx⟩ hfin

private theorem exists_sum_smul_of_mem_fin_span {K V : Type*} [Semiring K] [AddCommMonoid V]
    [Module K V] {n : ℕ} (v : Fin n → V) (x : V)
    (hx : x ∈ Submodule.span K (Set.range v)) :
    ∃ c : Fin n → K, ∑ i, c i • v i = x := by
  classical
  let P : Submodule K V :=
    { carrier := {z : V | ∃ c : Fin n → K, ∑ i, c i • v i = z}
      add_mem' := by
        rintro a b ⟨c, rfl⟩ ⟨e, rfl⟩
        refine ⟨c + e, ?_⟩
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_smul]
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro t a ⟨c, rfl⟩
        refine ⟨fun i => t * c i, ?_⟩
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [smul_smul] }
  have hle : Submodule.span K (Set.range v) ≤ P := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨fun j => if j = i then (1 : K) else 0, ?_⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · intro hni
      exact absurd (Finset.mem_univ i) hni
  exact hle hx

private theorem exists_generators_independent_diff (k : Type*) [CommRing k] (A : Type*)
    [CommRing A] [Algebra k A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra k (IsLocalRing.ResidueField A)]
    [IsScalarTower k A (IsLocalRing.ResidueField A)]
    (J : Ideal A) (hMapLeMax2 : J ≤ IsLocalRing.maximalIdeal A)
    [Algebra.FormallySmooth k (A ⧸ J)] :
    ∃ (c : ℕ) (y : Fin c → A), (∀ i, y i ∈ J) ∧ Ideal.span (Set.range y) = J ∧
      LinearIndependent (IsLocalRing.ResidueField A)
        (fun i : Fin c => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y i)) := by
  classical
  obtain ⟨sF, hSpanSF⟩ : J.FG := IsNoetherian.noetherian _
  have hsF : Ideal.span (↑sF : Set A) = J := hSpanSF
  obtain ⟨b, hSubfamily, hLinIndep, hSpanEq⟩ :=
    exists_linearIndependent (K := IsLocalRing.ResidueField A)
      (t := ((fun a : A => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A a) '' (↑sF : Set A)))
  have hBFinite : b.Finite := Set.Finite.subset (Set.Finite.image _ sF.finite_toSet) hSubfamily
  have : Fintype b := hBFinite.fintype
  choose pre hPreMem2 hStepTwoRes using fun x : b => hSubfamily x.2
  obtain ⟨y, hy⟩ : ∃ y : Fin (Fintype.card b) → A,
      ∀ i, y i = pre ((Fintype.equivFin b).symm i) := ⟨_, fun _ => rfl⟩
  have hImageEq24 : (fun i : Fin (Fintype.card b) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
      KaehlerDifferential.D k A (y i))
      = fun i : Fin (Fintype.card b) =>
        ((((Fintype.equivFin b).symm i : b) : IsLocalRing.ResidueField A ⊗[A]
          KaehlerDifferential k A)) := by
    funext i
    rw [hy i]
    exact hStepTwoRes _
  have hind : LinearIndependent (IsLocalRing.ResidueField A)
      (fun i : Fin (Fintype.card b) => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (y i)) := by
    rw [hImageEq24]
    exact hSpanEq.comp _ (Fintype.equivFin b).symm.injective
  have hrange : Set.range (fun i : Fin (Fintype.card b) =>
      (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) = b := by
    rw [hImageEq24]
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Fintype.equivFin b).symm i).2
    · intro hWitness
      exact ⟨(Fintype.equivFin b) ⟨v, hWitness⟩, by simp⟩
  have hyMemJ : ∀ i, y i ∈ J := by
    intro i
    rw [← hsF, hy i]
    exact Submodule.subset_span (hPreMem2 _)
  refine ⟨Fintype.card b, y, hyMemJ, ?_, hind⟩
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hyMemJ i
  · have hGenMemSup : ∀ a ∈ (↑sF : Set A),
        a ∈ Ideal.span (Set.range y) ⊔ IsLocalRing.maximalIdeal A * J := by
      intro a ha
      have haJ : a ∈ J := by
        rw [← hsF]
        exact Ideal.subset_span ha
      have hav : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a
          ∈ Submodule.span (IsLocalRing.ResidueField A)
            (Set.range (fun i : Fin (Fintype.card b) =>
              (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
                KaehlerDifferential.D k A (y i))) := by
        rw [hrange, hLinIndep]
        exact Submodule.subset_span ⟨a, ha, rfl⟩
      obtain ⟨c, hc⟩ : ∃ c : Fin (Fintype.card b) → IsLocalRing.ResidueField A,
          ∑ i, c i • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
              KaehlerDifferential.D k A (y i))
            = (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A a :=
        exists_sum_smul_of_mem_fin_span _ _ hav
      obtain ⟨c', hc'⟩ : ∃ c' : Fin (Fintype.card b) → A,
          ∀ i, IsLocalRing.residue A (c' i) = c i := by
        have hsurj : Function.Surjective (IsLocalRing.residue A) :=
          Ideal.Quotient.mk_surjective
        choose c' hc' using fun i => hsurj (c i)
        exact ⟨c', hc'⟩
      have hsum : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (∑ i, c' i * y i)
          = ∑ i, c i • ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A (y i)) := by
        rw [map_sum, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm (c' i) (y i),
          KaehlerDifferential.residue_tmul_d_mul_of_mem_maximal k A (y i) (c' i)
            (hMapLeMax2 (hyMemJ i)), hc' i]
      have hx0 : (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (a - ∑ i, c' i * y i) = 0 := by
        rw [map_sub, TensorProduct.tmul_sub, hsum, hc, sub_self]
      have hxm : a - ∑ i, c' i * y i ∈ J := by
        refine Submodule.sub_mem _ haJ
          (Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hyMemJ i))
      have hSubMemMaxJ := mem_max_mul_of_residue_diff_zero k A J hMapLeMax2 _ hxm hx0
      have hDecomp : a = (a - ∑ i, c' i * y i) + ∑ i, c' i * y i := by ring
      rw [hDecomp]
      refine Submodule.add_mem _ (Submodule.mem_sup_right hSubMemMaxJ) (Submodule.mem_sup_left ?_)
      exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have hSpanLe : Ideal.span (↑sF : Set A) ≤ Ideal.span (Set.range y)
        ⊔ IsLocalRing.maximalIdeal A • J := by
      rw [Ideal.span_le]
      intro a ha
      rw [SetLike.mem_coe, Ideal.smul_eq_mul]
      exact hGenMemSup a ha
    rw [hsF] at hSpanLe
    have hBotNeTop : (⊥ : Ideal A) ≠ ⊤ := by
      intro hcon
      have hOneMemBot : (1 : A) ∈ (⊥ : Ideal A) := by
        rw [hcon]
        exact Submodule.mem_top
      simp at hOneMemBot
    exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A) hBotNeTop).ge hSpanLe

theorem exists_local_generators_indep_diff (k : Type*) [CommRing k] (S : Type*) [CommRing S]
    [Algebra k S] (q : Ideal S) [q.IsPrime] (A : Type*) [CommRing A] [Algebra S A] [Algebra k A]
    [IsScalarTower k S A] [IsLocalization q.primeCompl A] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra k (IsLocalRing.ResidueField A)] [IsScalarTower k A (IsLocalRing.ResidueField A)]
    [Algebra.FormallySmooth k (IsLocalRing.ResidueField A)]
    (I : Ideal S) (hIq : I ≤ q)
    (hSmooth31 : Algebra.FormallySmooth k (A ⧸ Ideal.map (algebraMap S A) I)) :
    ∃ (c : ℕ) (s : Fin c → S),
      (∀ i : Fin c, s i ∈ I) ∧
      Ideal.span (Set.range fun i : Fin c => algebraMap S A (s i)) =
        Ideal.map (algebraMap S A) I ∧
      LinearIndependent (IsLocalRing.ResidueField A)
        fun i : Fin c =>
          (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A (algebraMap S A (s i)) := by
  classical
  have := hSmooth31
  have hMapLeMax2 : Ideal.map (algebraMap S A) I ≤ IsLocalRing.maximalIdeal A := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q A]
    exact Ideal.map_mono hIq
  obtain ⟨c, y, hyMem, hySpan, hyIndep⟩ :=
    exists_generators_independent_diff k A (Ideal.map (algebraMap S A) I) hMapLeMax2
  have hpre : ∀ i : Fin c, ∃ (t : S) (d : q.primeCompl), t ∈ I ∧
      algebraMap S A t = y i * algebraMap S A (d : S) := by
    intro i
    obtain ⟨z, hz⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl A).mp (hyMem i)
    exact ⟨(z.1 : S), z.2, z.1.2, hz.symm⟩
  choose s d hISpec hs2 using hpre
  refine ⟨c, s, hISpec, ?_, ?_⟩
  · rw [← hySpan]
    exact span_eq_of_unit_multiples y (fun i : Fin c => algebraMap S A (s i))
      (fun i : Fin c => algebraMap S A ((d i : S)))
      (fun i => IsLocalization.map_units (M := q.primeCompl) (S := A) (d i)) hs2
  · have hResDNeZero : ∀ i : Fin c,
        IsLocalRing.residue A (algebraMap S A ((d i : S))) ≠ 0 := fun i =>
      ((IsLocalization.map_units (M := q.primeCompl) (S := A) (d i)).map
        (IsLocalRing.residue A)).ne_zero
    have hImageEq24 : (fun i : Fin c => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i)))
        = fun i : Fin c => IsLocalRing.residue A (algebraMap S A ((d i : S))) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) := by
      funext i
      rw [hs2 i]
      exact KaehlerDifferential.residue_tmul_d_mul_of_mem_maximal k A (y i)
        (algebraMap S A ((d i : S))) (hMapLeMax2 (hyMem i))
    have hScaledIndep : ((fun i : Fin c =>
          Units.mk0 (IsLocalRing.residue A (algebraMap S A ((d i : S)))) (hResDNeZero i)) •
        fun i : Fin c => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y i))
        = fun i : Fin c => IsLocalRing.residue A (algebraMap S A ((d i : S))) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) := by
      funext i
      simp [Units.smul_def]
    have key := hyIndep.units_smul
      (fun i : Fin c => Units.mk0 (IsLocalRing.residue A (algebraMap S A ((d i : S)))) (hResDNeZero i))
    rw [hImageEq24, ← hScaledIndep]
    exact key

private theorem mem_map_away_of_factor_mul_mem {S : Type*} [CommRing S] (G : S) (T : Type*)
    [CommRing T] [Algebra S T] [IsLocalization (Submonoid.powers G) T] (J : Ideal S) (g r x : S)
    (hG : G = g * r) (hgx : g * x ∈ J) :
    algebraMap S T x ∈ Ideal.map (algebraMap S T) J := by
  have hGUnit : IsUnit (algebraMap S T G) :=
    IsLocalization.map_units T (⟨G, Submonoid.mem_powers G⟩ : Submonoid.powers G)
  rw [hG, map_mul] at hGUnit
  obtain ⟨u, hu⟩ := isUnit_of_mul_isUnit_left hGUnit
  have hx : algebraMap S T x = (↑u⁻¹ : T) * algebraMap S T (g * x) := by
    rw [map_mul, ← hu, ← mul_assoc, Units.inv_mul, one_mul]
  rw [hx]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hgx)

theorem mem_map_away_of_mem_at_prime {S : Type*} [CommRing S] (q : Ideal S) [q.IsPrime]
    (A : Type*) [CommRing A] [Algebra S A] [IsLocalization q.primeCompl A]
    (I : Ideal S) (hI : I.FG) (x : S)
    (hx : algebraMap S A x ∈ Ideal.map (algebraMap S A) I) :
    ∃ g : S, g ∉ q ∧
      algebraMap S (Localization.Away g) x ∈
        Ideal.map (algebraMap S (Localization.Away g)) I := by
  have _hfg := hI
  rw [IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A] at hx
  obtain ⟨g, hgMem, hgx⟩ := hx
  exact ⟨g, hgMem,
    mem_map_away_of_factor_mul_mem g (Localization.Away g) I g 1 x (mul_one g).symm hgx⟩

theorem exists_away_eq_of_eq_at_prime {S : Type*} [CommRing S] (q : Ideal S) [q.IsPrime]
    (A : Type*) [CommRing A] [Algebra S A] [IsLocalization q.primeCompl A]
    (I J : Ideal S) (hI : I.FG) (hIndexJ : J.FG)
    (h : Ideal.map (algebraMap S A) I = Ideal.map (algebraMap S A) J) :
    ∃ g : S, g ∉ q ∧
      Ideal.map (algebraMap S (Localization.Away g)) I =
        Ideal.map (algebraMap S (Localization.Away g)) J := by
  classical
  obtain ⟨tI, htI⟩ := hI
  obtain ⟨tJ, htJ⟩ := hIndexJ
  have hExistsMulJ : ∀ u : S, ∃ g : S, g ∈ q.primeCompl ∧ (u ∈ I → g * u ∈ J) := by
    intro u
    by_cases hu : u ∈ I
    · have hmem : algebraMap S A u ∈ Ideal.map (algebraMap S A) J := by
        rw [← h]
        exact Ideal.mem_map_of_mem _ hu
      rw [IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A] at hmem
      obtain ⟨g, hg, hgu⟩ := hmem
      exact ⟨g, hg, fun _ => hgu⟩
    · exact ⟨1, Submonoid.one_mem _, fun hh => absurd hh hu⟩
  have hExistsMulI : ∀ v : S, ∃ g : S, g ∈ q.primeCompl ∧ (v ∈ J → g * v ∈ I) := by
    intro v
    by_cases hWitness : v ∈ J
    · have hmem : algebraMap S A v ∈ Ideal.map (algebraMap S A) I := by
        rw [h]
        exact Ideal.mem_map_of_mem _ hWitness
      rw [IsLocalization.algebraMap_mem_map_algebraMap_iff q.primeCompl A] at hmem
      obtain ⟨g, hg, hMulMem⟩ := hmem
      exact ⟨g, hg, fun _ => hMulMem⟩
    · exact ⟨1, Submonoid.one_mem _, fun hh => absurd hh hWitness⟩
  choose leftDenom hLeftMem3 hUNonzero using hExistsMulJ
  choose rightDenom hRightMem2 hVNonzero using hExistsMulI
  let G : S := (∏ u ∈ tI, leftDenom u) * ∏ v ∈ tJ, rightDenom v
  have hGMemCompl : G ∈ q.primeCompl :=
    Submonoid.mul_mem _ (Submonoid.prod_mem _ fun u _ => hLeftMem3 u)
      (Submonoid.prod_mem _ fun v _ => hRightMem2 v)
  refine ⟨G, hGMemCompl, le_antisymm ?_ ?_⟩
  · rw [← htI, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ tI := Finset.mem_coe.mp hu
    have huMemI : u ∈ I := by
      rw [← htI]
      exact Ideal.subset_span hu
    have hGEq8 : G = leftDenom u * ((∏ z ∈ tI.erase u, leftDenom z) * ∏ v ∈ tJ, rightDenom v) := by
      show (∏ z ∈ tI, leftDenom z) * (∏ v ∈ tJ, rightDenom v) = _
      rw [← Finset.mul_prod_erase tI leftDenom hu']
      ring
    exact mem_map_away_of_factor_mul_mem G (Localization.Away G) J (leftDenom u)
      ((∏ z ∈ tI.erase u, leftDenom z) * ∏ v ∈ tJ, rightDenom v) u hGEq8 (hUNonzero u huMemI)
  · rw [← htJ, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨v, hWitness, rfl⟩
    have hv' : v ∈ tJ := Finset.mem_coe.mp hWitness
    have hvMemJ : v ∈ J := by
      rw [← htJ]
      exact Ideal.subset_span hWitness
    have hGEq8 : G = rightDenom v * ((∏ u ∈ tI, leftDenom u) * ∏ z ∈ tJ.erase v, rightDenom z) := by
      show (∏ u ∈ tI, leftDenom u) * (∏ z ∈ tJ, rightDenom z) = _
      rw [← Finset.mul_prod_erase tJ rightDenom hv']
      ring
    exact mem_map_away_of_factor_mul_mem G (Localization.Away G) I (rightDenom v)
      ((∏ u ∈ tI, leftDenom u) * ∏ z ∈ tJ.erase v, rightDenom z) v hGEq8 (hVNonzero v hvMemJ)

end MultCoords

end CoordinateDerivations2
end SchemeGeometry
