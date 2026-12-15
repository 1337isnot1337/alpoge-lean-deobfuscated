/- Reading edition
Develops the conjugation action of integral symplectic matrices, its compatibility with
rational to real casting, characterises the monodromy span through the adjoint action and
proves the normalisation and period span statements.
-/

import Mathlib
import P.MixedShimura.M.MonodromyRepresentationStatements
import P.Siegel.S.SymmetricCoordinatesAndMatrixCalculus
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}
theorem cast_mul6 (R : Type) [CommRing R] (γ δ : SubFamily g) : repMatrix R (γ * δ) = repMatrix R γ * repMatrix R δ :=
  Matrix.map_mul (f := Int.castRingHom R)
theorem cast_one3 (R : Type) [CommRing R] : repMatrix R (1 : SubFamily g) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
def conjAction (R : Type) [Field R] (γ : SubFamily g) : Module.End R (MatrixFamily g R) :=
  LinearMap.mulRight R (repMatrix R γ⁻¹) ∘ₗ LinearMap.mulLeft R (repMatrix R γ)
theorem conjAction_mul2 (R : Type) [CommRing R] (γ δ : SubFamily g) (b : MatrixFamily g R) : conjAction3 R γ (conjAction3 R δ b) = conjAction3 R (γ * δ) b := by
  simp only [conjAction3, _root_.mul_inv_rev, cast_mul6, Matrix.mul_assoc]
theorem conjAction_one (R : Type) [CommRing R] (b : MatrixFamily g R) : conjAction3 R 1 b = b := by
  simp only [conjAction3, inv_one, cast_one3, Matrix.one_mul, Matrix.mul_one]
theorem conjAction_mul (R : Type) [CommRing R] (γ : SubFamily g) (a b : MatrixFamily g R) : conjAction3 R γ (a * b) = conjAction3 R γ a * conjAction3 R γ b := by
  simp only [conjAction3, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (repMatrix R γ⁻¹), ← cast_mul6, inv_mul_cancel, cast_one3, Matrix.one_mul]
theorem map_ratCast_real (γ : SubFamily g) : (repMatrix ℚ γ).map (Rat.castHom ℝ) = repMatrix ℝ γ := by
  ext i j
  simp [repMatrix]
theorem conjAction_ratCast_real (γ : SubFamily g) (b : MatrixFamily g ℚ) : (conjAction3 ℚ γ b).map (Rat.castHom ℝ) = conjAction3 ℝ γ (b.map (Rat.castHom ℝ)) := by
  simp only [conjAction3, Matrix.map_mul, map_ratCast_real]

theorem monodromy_normalizes_proof : MonodromyNormalizesFromInputs := by
  intro hFirstCond hCubic routingDepth a3 hConv G d e _ _ h S Γ hcov hconn g X 𝔫 hn
  constructor
  · have hle : ∀ a ∈ minimalBreakpoints (𝔫 : Set (MatrixFamily g ℚ)), a ∈ 𝔫 := fun a ha => Submodule.span_le (p := 𝔫.toSubmodule) |>.2 (by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact 𝔫.lie_mem hx hy) ha
    let 𝔡 : Lie g := { minimalBreakpoints (𝔫 : Set (MatrixFamily g ℚ)) with
      lie_mem' := fun hx hy => Submodule.subset_span ⟨_, hle _ hx, _, hle _ hy, rfl⟩ }
    obtain ⟨p, hp⟩ := hconn.nonempty
    refine hConv G d e h S Γ hcov hconn g X 𝔫 hn p hp 𝔡 ((a3 g _ _ (hFirstCond g _ (X.hAnalytic2 p hp).2).2.1 ((routingDepth g 𝔫).2 hn.sp)
      (routingDepth g 𝔫).1 (hn.normal _ ⟨p, hp, rfl⟩)).trans (Submodule.span_le.2 ?_))
    rintro _ ⟨x, hx, y, hy, rfl⟩
    show x * y - y * x ∈ realSpan2 (𝔡 : Set (MatrixFamily g ℚ))
    clear hp hn
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨b, hb, rfl⟩ := hy
        refine Submodule.subset_span ⟨a * b - b * a, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩, ?_⟩
        ext i j
        simp [Matrix.mul_apply]
      | zero => simp
      | add y z _ _ h1 h2 => rw [mul_add, add_mul, add_sub_add_comm]; exact Submodule.add_mem _ h1 h2
      | smul t y _ h1 => rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ h1
    | zero => simp
    | add x z _ _ h1 h2 => rw [mul_add, add_mul, add_sub_add_comm]; exact Submodule.add_mem _ h1 h2
    | smul t x _ h1 => rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; exact Submodule.smul_mem _ _ h1
  · intro γ
    let 𝔪 : Lie g := { 𝔫.toSubmodule.comap (conjAction ℚ (X.π γ)) with
      lie_mem' := fun {x y} hx hy => by
        show conjAction ℚ (X.π γ) (x * y - y * x) ∈ 𝔫
        rw [map_sub]
        show conjAction3 ℚ _ _ - conjAction3 ℚ _ _ ∈ 𝔫
        rw [conjAction_mul, conjAction_mul]
        exact 𝔫.lie_mem hx hy }
    refine hn.least 𝔪 ?_
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have h1 := Submodule.span_le (p := (realSpan2 𝔪).comap (conjAction ℝ (X.π γ)⁻¹)) |>.2 (by
      rintro _ ⟨a, ha, rfl⟩
      refine Submodule.subset_span ⟨conjAction3 ℚ (X.π γ)⁻¹ a, ?_, conjAction_ratCast_real _ a⟩
      show conjAction3 ℚ _ _ ∈ 𝔫
      rwa [conjAction_mul2, mul_inv_cancel, conjAction_one])
      (hn.diff _ ⟨_, hcov.exists_stabilize_of_monotone γ.1 γ.2 p hp, rfl⟩ _ ⟨_, hcov.exists_stabilize_of_monotone γ.1 γ.2 q hq, rfl⟩)
    rw [Submodule.mem_comap, map_sub] at h1
    have h2 : ∀ p ∈ S, conjAction ℝ (X.π γ)⁻¹ (imagPartMatrix (X.pr (act5 γ.1 p.2.1))) = imagPartMatrix (X.pr p.2.1) := fun p hp => by
      show conjAction3 ℝ _ _ = _
      rw [X.stab γ p hp, ((hCubic g).2.2 _).2 _ (X.hAnalytic2 p hp).2, conjAction_mul2, inv_mul_cancel, conjAction_one]
    rw [← h2 p hp, ← h2 q hq]
    exact h1

theorem period_difference_span_proof : PeriodDifferenceSpanFromInputs := by
  intro hWitness ht hRouting G d e _ _ h S Γ hcov hconn g X p _ _ R q hq q' hq'
  obtain ⟨baseChange, h1, hCond⟩ := (hWitness g).2
  obtain ⟨Z, hρ, hd⟩ := ((ht g p Unit R).1 baseChange).1
  obtain ⟨Z', hRhoZ2, hd', -⟩ := (ht g _ (p ⊕ Unit) Z).2
  have hTraceMulComm : ∀ (K : Type) [CommRing K] (A B : Matrix (p ⊕ Unit) (p ⊕ Unit) K),
      (blockDiagonal fun _ : p ⊕ Unit => A) *ᵥ (fun x => B x.1 x.2) = fun x => (A * B) x.1 x.2 := by
    intro K _ A B
    funext x
    simp only [mulVec, dotProduct, Matrix.mul_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let Λ : Submodule ℤ ((p ⊕ Unit) × (p ⊕ Unit) → ℤ) :=
    Submodule.span ℤ (Set.range fun γ : Γ => fun x => Z.ρ (X.π γ) x.1 x.2)
  have hΛ : ∀ γ : Γ, ∀ b ∈ Λ, Z'.ρ (X.π γ) *ᵥ b ∈ Λ := fun γ b hb => by
    refine Submodule.span_le (p := Λ.comap (Z'.ρ (X.π γ)).mulVecLin) |>.2 ?_ hb
    rintro _ ⟨δ, rfl⟩
    refine Submodule.subset_span ⟨γ * δ, ?_⟩
    simp only [mulVecLin_apply, hRhoZ2, hTraceMulComm, map_mul]
  have key := hRouting G d e h S Γ hcov hconn g X _ Z' Λ hΛ q hq q' hq' _ (Submodule.subset_span ⟨1, rfl⟩)
  let Φ : ((p ⊕ Unit) × (p ⊕ Unit) → ℝ) →ₗ[ℝ] Matrix p p ℝ :=
    { toFun := fun t => (of fun i j => t (.inl i, .inl j)) - t (.inr (), .inr ()) • 1
      map_add' := fun t t' => by ext i j; simp; ring
      map_smul' := fun c t => by ext i j; simp; ring }
  set A := Submodule.span ℝ (Set.range fun γ : Γ => frameZeroSet (R.ρ (X.π γ)) - 1) with hA
  let ι : ((p ⊕ Unit) × (p ⊕ Unit) → ℤ) →ₗ[ℤ] ((p ⊕ Unit) × (p ⊕ Unit) → ℝ) :=
    (Int.castAddHom ℝ).toIntLinearMap.compLeft _
  have h2 := Submodule.span_le (p := A.comap Φ) |>.2 (by
    rintro _ ⟨b, hb, rfl⟩
    refine Submodule.span_le (p := ((A.comap Φ).restrictScalars ℤ).comap ι) |>.2 ?_ hb
    rintro _ ⟨γ, rfl⟩
    refine Submodule.subset_span ⟨γ, ?_⟩
    ext i j
    simp [Φ, ι, hρ, h1, frameZeroSet]) key
  have h3 : (fun x : (p ⊕ Unit) × (p ⊕ Unit) => ((Z.ρ (X.π 1) x.1 x.2 : ℤ) : ℝ)) =
      fun x => (1 : Matrix _ _ ℝ) x.1 x.2 := by
    funext x
    simp [one_apply]
  rw [Submodule.mem_comap, h3, hd', hTraceMulComm, mul_one, hd, hCond] at h2
  convert h2 using 1
  ext i j
  simp [Φ]

theorem mem_monodromy_span_iff {Γ : Type} [Group Γ] (π : Γ →* SubFamily g) (R : Type) [Field R] (a : MatrixFamily g R) : InMonodromySpan π R a ↔
    (a, LieAlgebra.ad R _ a) ∈ Submodule.span R (Set.range fun γ => (repMatrix R (π γ), conjAction R (π γ)) - 1) := by
  have h : ∀ (s : Finset Γ) (t : Γ → R), (a, LieAlgebra.ad R _ a) = ∑ γ ∈ s, t γ • ((repMatrix R (π γ), conjAction R (π γ)) - 1) ↔
      a = ∑ γ ∈ s, t γ • (repMatrix R (π γ) - 1) ∧ ∀ b, a * b - b * a = ∑ γ ∈ s, t γ • (conjAction3 R (π γ) b - b) := fun s t => by
    rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, LinearMap.ext_iff]
    simp only [LinearMap.sum_apply]
    rfl
  refine ⟨fun ⟨s, t, h1⟩ => (h s t).2 h1 ▸ sum_mem fun γ _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩),
    fun h1 => ?_⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  exact ⟨c.support, c, (h _ _).1 hc.symm⟩

theorem monodromy_span_statement_proof : otherPrimeFamilyFromInputs := by
  intro hBase hWitness ht hSpan hMemSpan6 G d e _ _ h S Γ hcov hconn g X
  obtain ⟨R, hρ, hd⟩ := hBase g
  obtain ⟨V, hV, hV', -⟩ := (hWitness g).1
  obtain ⟨Z, hRhoZ, hZ'⟩ := ((ht g _ _ V).1 R).1
  have hRhoEntry : ∀ γ (x y : hNLeMul3 g × hNLeMul3 g), R.ρ γ x y = γ.1 x.1 y.1 * (γ⁻¹).1 y.2 x.2 := fun γ x y => by
    have := congrFun (hρ γ (single y.1 y.2 1)) x
    have h2 : (fun e : hNLeMul3 g × hNLeMul3 g => (single y.1 y.2 1 : MatrixFamily g ℤ) e.1 e.2) = Pi.single y 1 := by
      funext e
      simp only [single, of_apply, Pi.single_apply, Prod.ext_iff, eq_comm]
    rw [h2, mulVec_single_one] at this
    rw [show R.ρ γ x y = _ from this, Matrix.mul_apply, Finset.sum_eq_single y.2]
    · rw [mul_single_apply_same, mul_one]
    · intro k _ hk
      rw [mul_single_apply_of_ne _ _ _ _ _ hk, zero_mul]
    · simp
  have hMulVecEq : ∀ γ (b : MatrixFamily g ℝ) i j, (frameZeroSet (R.ρ γ) *ᵥ fun e => b e.1 e.2) (i, j) = conjAction3 ℝ γ b i j := fun γ b i j => by
    simp only [frameZeroSet, mulVec, dotProduct, conjAction3, repMatrix, hRhoEntry, Matrix.mul_apply, map_apply, Int.cast_mul, Finset.sum_mul]
    rw [Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have h1 : ∀ q ∈ S, ∀ q' ∈ S, InMonodromySpan X.π ℝ (imagPartMatrix (X.pr q.2.1) - imagPartMatrix (X.pr q'.2.1)) := fun q hq q' hq' => by
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hMemSpan6 G d e h S Γ hcov hconn g X _ Z q hq q' hq')
    rw [hZ', hV', Finsupp.sum] at hc
    refine ⟨c.support, c, ?_, fun b => ?_⟩
    · ext i j
      have := congrFun (congrFun hc (.inl i)) (.inl j)
      simpa [Matrix.sum_apply, hRhoZ, hV, frameZeroSet, repMatrix, one_apply] using this.symm
    · have h2 : R.rep2 (imagPartMatrix (X.pr q.2.1) - imagPartMatrix (X.pr q'.2.1)) = ∑ γ ∈ c.support, c γ • (frameZeroSet (R.ρ (X.π γ)) - 1) := by
        ext i j
        have := congrFun (congrFun hc (.inr i)) (.inr j)
        simpa [Matrix.sum_apply, hRhoZ, frameZeroSet, one_apply] using this.symm
      ext i j
      rw [← congrFun (hd _ b) (i, j), h2, sum_mulVec]
      simp only [Finset.sum_apply, Matrix.sum_apply, smul_mulVec, sub_mulVec, one_mulVec, Pi.smul_apply, Pi.sub_apply,
        hMulVecEq, Matrix.smul_apply, Matrix.sub_apply]
  refine ⟨h1, fun 𝔫 hn a ha => (mem_monodromy_span_iff _ _ _).2 ?_⟩
  set I := Submodule.span ℚ (Set.range fun γ : Γ => (repMatrix ℚ (X.π γ), conjAction ℚ (X.π γ)) - 1) with hI
  have hmul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I := fun x hx y hy => by
    have := Submodule.mul_mem_mul hx hy
    rw [hI, Submodule.span_mul_span] at this
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨_, ⟨γ, rfl⟩, _, ⟨δ, rfl⟩, rfl⟩
    have h2 : (repMatrix ℚ (X.π (γ * δ)), conjAction ℚ (X.π (γ * δ))) =
        (repMatrix ℚ (X.π γ), conjAction ℚ (X.π γ)) * (repMatrix ℚ (X.π δ), conjAction ℚ (X.π δ)) := by
      rw [map_mul]
      exact Prod.ext (cast_mul6 _ _ _) (LinearMap.ext fun b => (conjAction_mul2 ℚ _ _ b).symm)
    have h3 := I.sub_mem (I.sub_mem (Submodule.subset_span ⟨γ * δ, rfl⟩) (Submodule.subset_span ⟨γ, rfl⟩))
      (Submodule.subset_span ⟨δ, rfl⟩)
    beta_reduce at h3 ⊢
    rw [h2] at h3
    have h4 : ∀ u w : MatrixFamily g ℚ × Module.End ℚ (MatrixFamily g ℚ), (u - 1) * (w - 1) = u * w - 1 - (u - 1) - (w - 1) :=
      fun u w => by noncomm_ring
    rw [h4]
    exact h3
  let 𝔪 : Lie g := { I.comap (LinearMap.id.prod (LieAlgebra.ad ℚ (MatrixFamily g ℚ)).toLinearMap) with
    lie_mem' := fun {x y} hx hy => by
      show (⁅x, y⁆, LieAlgebra.ad ℚ _ ⁅x, y⁆) ∈ I
      rw [LieHom.map_lie]
      exact I.sub_mem (hmul _ hx _ hy) (hmul _ hy _ hx) }
  refine hn.least 𝔪 ?_ ha
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  refine (hSpan g _ _).2 fun l => Submodule.subset_span ((mem_monodromy_span_iff _ _ (Matrix.map _ l)).1 ?_)
  obtain ⟨s, t, h2, h3⟩ := h1 q hq q' hq'
  have hl : ∀ (x : ℝ) (y : ℚ), l (x * y) = l x * y := fun x y => by
    rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hs : ∀ F : Γ → MatrixFamily g ℚ, (∑ γ ∈ s, t γ • (F γ).map (Rat.castHom ℝ)).map l = ∑ γ ∈ s, l (t γ) • F γ := fun F => by
    ext i j
    simp only [map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, Rat.coe_castHom, hl]
  have hsub : ∀ A B : MatrixFamily g ℚ, (A - B).map (Rat.castHom ℝ) = A.map (Rat.castHom ℝ) - B.map (Rat.castHom ℝ) :=
    fun A B => by ext i j; simp
  beta_reduce
  generalize imagPartMatrix (X.pr q.2.1) - imagPartMatrix (X.pr q'.2.1) = a at h2 h3
  clear * - hl hs hsub h2 h3
  refine ⟨s, fun γ => l (t γ), ?_, fun b => ?_⟩
  · rw [← hs, h2]
    simp only [hsub, map_ratCast_real, Matrix.map_one _ (map_zero (Rat.castHom ℝ)) (map_one (Rat.castHom ℝ))]
  · rw [← hs]
    simp only [hsub, conjAction_ratCast_real]
    rw [← h3]
    ext i j
    simp only [map_apply, Matrix.sub_apply, Matrix.mul_apply, map_sub, map_sum, Rat.coe_castHom, mul_comm ((b i _ : ℚ) : ℝ),
      hl, mul_comm (b i _)]

end MixedShimura2.AnalyticUniformization
