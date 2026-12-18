/- Reading edition
Accumulates individual kernel dimension bounds along products of distinct operators and
tracks their images through successive coordinate shifts of a graded box.
-/

import P.PrimeSelection.U.UniformLengthBoundAssemblyPart2

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticCore.PrimeBounds
open AuxiliaryTheory AuxiliaryTheory.FiniteRankModel AuxiliaryTheory.SubmoduleModel
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (PrimeFieldClosure2 StripData GeometricPoint2 coordLevel gaussianProductMeasure)
open AuxiliaryTheory.CoordinateModels.WittPolynomials (CoordIndex)

section Chain
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {κ : Type} [DecidableEq κ]

private theorem prod_kernel_dim_and_image_bound (V : Finset κ → M.Sub Unit) (f : κ → M.toSubmoduleModel.endomorphismAlgebra) (c : ℝ)
    (short : ∀ I β, β ∉ I → relativeDimension (V I ⊓ Sub.comapEnd (f β) ⊥) ≤ c)
    (exists_uniform_gram_eq : ∀ I β, β ∉ I → (V I).mapEnd (f β) ≤ V (insert β I)) :
    ∀ l : List κ, l.Nodup → ∀ I, (∀ β ∈ l, β ∉ I) →
      relativeDimension (V I ⊓ Sub.comapEnd (l.map f).prod ⊥) ≤ l.length * c ∧
        (V I).mapEnd (l.map f).prod ≤ V (I ∪ l.toFinset)
  | [], _, I, _ => by
    have bot : Sub.comapEnd (1 : M.toSubmoduleModel.endomorphismAlgebra) (⊥ : M.Sub Unit) = ⊥ :=
      le_bot_iff.1 ((Sub.mapEnd_one _).ge.trans ((Sub.gc_mapEnd_comapEnd _).l_u_le _))
    simp [bot, dim_bot, Sub.mapEnd_one]
  | β :: l, hl, I, hI => by
    obtain ⟨hHeadNotMem, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨ih₁, ih₂⟩ :=
      prod_kernel_dim_and_image_bound V f c short exists_uniform_gram_eq l hl I fun β' h => hI β' (List.mem_cons_of_mem _ h)
    have hβ : β ∉ I ∪ l.toFinset := by
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hI β List.mem_cons_self, hHeadNotMem⟩
    rw [List.map_cons, List.prod_cons]
    refine ⟨?_, ?_⟩
    · rw [dim_eq_endo_add_ker (l.map f).prod, List.length_cons, Nat.cast_succ, add_one_mul, add_comm _ c]
      refine add_le_add ((dim_mono (le_inf ?_ ?_)).trans (short _ β hβ))
        ((dim_mono (inf_le_inf_right _ inf_le_left)).trans ih₁)
      · exact (Sub.map_end_mono _ inf_le_left).trans ih₂
      · refine (Sub.gc_mapEnd_comapEnd _).le_u ?_
        rw [← Sub.mapEnd_mul]
        exact (Sub.gc_mapEnd_comapEnd _).l_le inf_le_right
    · rw [Sub.mapEnd_mul, List.toFinset_cons, Finset.union_insert]
      exact (Sub.map_end_mono _ ih₂).trans (exists_uniform_gram_eq _ β hβ)
end Chain

section Shift
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ}

private theorem nu_pow_mul_proj_nsmul (Z : GradedWittAction p dep) (β : CoordIndex dep) (k : ℕ) (t : CoordIndex dep → ℕ) :
    Z.ν β ^ k * Z.G.π t = Z.G.π (t + k • Pi.single β 1) * Z.ν β ^ k := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, Z.exists_uniform_gram_eq, ← mul_assoc, ih, mul_assoc, succ_nsmul, add_assoc,
      add_comm (Pi.single β 1)]

private theorem nu_pow_maps_shifted_box (Z : GradedWittAction p dep) (h : ℕ) (lo hi : ℝ)
    (I : Finset (CoordIndex dep)) (β : CoordIndex dep) (hβ : β ∉ I) :
    (Z.G.sub2 {t | ∀ β', scaledCoord2 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi}).mapEnd
        (Z.ν β ^ (p ^ β.1.2 * h)) ≤
      Z.G.sub2 {t | ∀ β',
        scaledCoord2 p t β' - (if β' ∈ insert β I then (h : ℝ) else 0) ∈ Set.Ico lo hi} := by
  refine (Z.G.map_sub_le_image_of_proj_shift (φ := fun t => t + (p ^ β.1.2 * h) • Pi.single β 1)
    (fun t => ?_) _).trans (Z.G.sub_mono_on_support ?_)
  · rw [nu_pow_mul_proj_nsmul, mul_assoc, nu_pow_mul_proj_nsmul, ← mul_assoc, Z.G.idem]
  · rintro _ ⟨t, ht, rfl⟩ - β'
    have hp : ((p : ℝ) ^ β.1.2) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    rcases eq_or_ne β' β with rfl | hNonzero
    · have e : scaledCoord2 p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' = scaledCoord2 p t β' + h := by
        simp only [scaledCoord2, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        push_cast
        field_simp
      have h₀ : scaledCoord2 p t β' - (if β' ∈ I then (h : ℝ) else 0) ∈ Set.Ico lo hi := ht β'
      simp only [hβ, ↓reduceIte, sub_zero] at h₀
      change scaledCoord2 p (t + (p ^ β'.1.2 * h) • Pi.single β' 1) β' - _ ∈ _
      simpa only [e, Finset.mem_insert_self, ↓reduceIte, add_sub_cancel_right] using h₀
    · have e : scaledCoord2 p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' = scaledCoord2 p t β' := by
        simp [scaledCoord2, Pi.single_eq_of_ne hNonzero]
      change scaledCoord2 p (t + (p ^ β.1.2 * h) • Pi.single β 1) β' - _ ∈ _
      simp only [e, Finset.mem_insert, hNonzero, false_or]
      exact ht β'
end Shift

theorem boxKernelLowerBound : boxGapReduction := by
  intro _ box block p _ ι _ _ dep n a e σ S
  set P := gridCorner (Fintype.card (CoordIndex dep)) n a e σ
  obtain ⟨v, hv2, hvBound, hSupport, htail⟩ := box ι dep n a e σ P (fun l => (S.depth l).2) S.sizes rfl
  have hv₀ : 0 ≤ v := by
    refine le_trans ?_ hv2
    have : 0 ≤ gaussianMassConstant dep n a e := by
      unfold gaussianMassConstant
      exact div_nonneg (Finset.prod_nonneg fun _ _ => by positivity) zero_le_two
    linarith
  set E := P.boundedStrip ∩ {ω | ∀ β, P.Δ + 6 ≤ P.y ω β ∧ P.y ω β < 2 * P.Δ}
  have hE : MeasurableSet E := by
    have := P.measurable_y (B := CoordIndex dep)
    refine P.measurableSet_truncated_strip.inter ?_
    measurability
  have hRealLe : (gaussianProductMeasure (coordLevel dep) (σ ^ 2)).real E ≤ relativeDimension (S.Z.L.lift (S.X.C.cell E)) := by
    have hInterRegion : E ∩ P.admissibleRegion = E :=
      Set.inter_eq_left.2 fun ω hω β => ⟨(hω.1.1 β).1, (hω.1.2 β).1⟩
    have hInterOutsideEmpty : E ∩ (P.admissibleRegion \ P.boundedStrip) = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hω.2.2 hω.1.1
    have cell : relativeDimension (S.X.C.cell E) = (gaussianProductMeasure (coordLevel dep) (σ ^ 2)).real E := by
      rw [← S.X.law]
      exact S.X.C.valCell E hE
    have len := (S.Z.L.length (S.X.C.cell E)).1
    rw [GeometricPoint2.M, GeometricPoint2.baseKernel, ← S.X.C.cellInter _ _ hE P.measurableSet_lower_region,
      ← S.X.C.cellInter _ _ hE (P.measurableSet_lower_region.diff P.measurableSet_truncated_strip), hInterRegion, hInterOutsideEmpty,
      S.X.C.cell_empty, dim_bot, sub_zero, cell] at len
    linarith
  have hDimLe : v ≤ relativeDimension (S.Z.box (P.Δ + 3) (2 * P.Δ + 3)) := by
    refine hvBound.trans (hRealLe.trans (dim_mono ((S.Z.L.lift_le _ hE).trans (S.Z.G.sub_mono_on_support ?_))))
    rintro t ⟨ω, ⟨⟨-, hω⟩, -⟩, hd⟩ - β
    have hDiffBounds := abs_le.1 (hd β)
    have hOmegaBeta := hω β
    constructor <;> linarith
  let V : Finset (CoordIndex dep) → S.Z.N.Sub Unit := fun I => S.Z.G.sub2 {t | ∀ β',
    scaledCoord2 p t β' - (if β' ∈ I then (⌈P.N⌉₊ : ℝ) else 0) ∈ Set.Ico (P.Δ + 3) (2 * P.Δ + 3)}
  let c := Real.exp (-(a - 1) ^ 2 / 4) * (3 * v) +
    (gaussianProductMeasure (coordLevel dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} + 1 / (2 * σ)
  have short : ∀ I β, β ∉ I →
      relativeDimension (V I ⊓ Sub.comapEnd (S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) ⊥) ≤ c :=
    fun I β hβ => (block p ι dep n a e σ S I β hβ).trans
      (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (hSupport I) (Real.exp_pos _).le) le_rfl) le_rfl)
  have chain := (prod_kernel_dim_and_image_bound V (fun β => S.Z.ν β ^ (p ^ β.1.2 * ⌈P.N⌉₊)) c short
    (fun I β hβ => nu_pow_maps_shifted_box S.Z.toGradedWittAction _ _ _ I β hβ) _
    (Finset.nodup_toList Finset.univ) ∅ (by simp)).1
  have hCardLe11 : relativeDimension (S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ⊓ S.Z.kernel ⌈P.N⌉₊) ≤
      Fintype.card (CoordIndex dep) * c := by
    have hBoxLeEmpty : S.Z.box (P.Δ + 3) (2 * P.Δ + 3) ≤ V ∅ := by
      refine S.Z.G.sub_mono_on_support fun t ht _ β' => ?_
      simpa using ht β'
    refine (dim_mono (inf_le_inf_right _ hBoxLeEmpty)).trans (chain.trans_eq ?_)
    rw [Finset.length_toList, Finset.card_univ]
  have hx : Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (CoordIndex dep)) ≤ 1 := by
    calc Real.exp (-(a - 1) ^ 2 / 4) * (6 * Fintype.card (CoordIndex dep))
        ≤ Real.exp (-(a - 1) ^ 2 / 4) * Real.exp ((a - 1) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left S.sizes.tail.2 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hb : (0 : ℝ) ≤ Fintype.card (CoordIndex dep) := Nat.cast_nonneg _
  have h₁ : (Fintype.card (CoordIndex dep) : ℝ) * (Real.exp (-(a - 1) ^ 2 / 4) * (3 * v)) ≤ v / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hx hv₀]
  have h₂ : (Fintype.card (CoordIndex dep) : ℝ) *
      (gaussianProductMeasure (coordLevel dep) (σ ^ 2)).real {ω | ∃ β', P.R ≤ (ω β').2} ≤ Fintype.card (CoordIndex dep) * (1 / σ) :=
    mul_le_mul_of_nonneg_left htail hb
  have h₃ : (Fintype.card (CoordIndex dep) : ℝ) * c ≤
      v / 2 + 3 / 2 * (Fintype.card (CoordIndex dep) : ℝ) / σ := by
    have e₁ : (Fintype.card (CoordIndex dep) : ℝ) * (1 / σ) = Fintype.card (CoordIndex dep) / σ := by ring
    have e₂ : (Fintype.card (CoordIndex dep) : ℝ) * (1 / (2 * σ)) = Fintype.card (CoordIndex dep) / σ / 2 := by
      ring
    have e₃ : 3 / 2 * (Fintype.card (CoordIndex dep) : ℝ) / σ =
        3 / 2 * (Fintype.card (CoordIndex dep) / σ) := by ring
    simp only [c, mul_add]
    linarith
  linarith

end ArithmeticCore.PrimeBounds
