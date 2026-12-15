/- Reading edition
Shows finite generation of field extensions is transitive in towers, generation of
composita by embedded generators, and that valuation rings contain any element whose
positive power they contain.
-/

import P.Varieties.D.DirectionsIncludedBundle

set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties2

namespace FieldTowerLemmas

theorem fg_top_trans {k E L : Type} [Field k] [Field E] [Field L] [Algebra k E] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
    (h : (⊤ : IntermediateField k E).FG) (h' : (⊤ : IntermediateField E L).FG) : (⊤ : IntermediateField k L).FG := by
  rw [IntermediateField.fg_top_iff] at h h' ⊢
  exact Algebra.EssFiniteType.comp k E L

theorem top {k E R L I J Q : Type} [Field k] [Field E] [Field R] [Field L] [Algebra k E] [Algebra E L] [Algebra k L]
    [IsScalarTower k E L] [Algebra E R] (y : Q → E) (hy : IsFractionRing (Algebra.adjoin k (Set.range y)) E) (x : J → R)
    (hx : IntermediateField.adjoin E (Set.range x) = ⊤) (ι : I → R →ₐ[E] L) (hι : ⨆ i, (ι i).fieldRange = ⊤) :
    IntermediateField.adjoin k (Set.range (algebraMap E L ∘ y) ∪ Set.range fun u : I × J => ι u.1 (x u.2)) = ⊤ := by
  set F := IntermediateField.adjoin k (Set.range (algebraMap E L ∘ y) ∪ Set.range fun u : I × J => ι u.1 (x u.2))
  have h1 : ∀ c ∈ Algebra.adjoin k (Set.range y), algebraMap E L c ∈ F := fun c hc =>
    (Algebra.adjoin_le (S := F.toSubalgebra.comap (IsScalarTower.toAlgHom k E L)) (by
      rintro _ ⟨i, rfl⟩
      exact IntermediateField.subset_adjoin k _ (Or.inl ⟨i, rfl⟩))) hc
  have h2 : ∀ c, algebraMap E L c ∈ F.toSubfield := fun c => by
    obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := Algebra.adjoin k (Set.range y)) c
    rw [map_div₀]
    exact div_mem (h1 _ u.2) (h1 _ v.2)
  have h3 : (⊤ : IntermediateField E L) ≤ F.toSubfield.toIntermediateField h2 := by
    rw [← hι]
    refine iSup_le fun i => ?_
    rw [AlgHom.fieldRange_eq_map, ← hx, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact IntermediateField.subset_adjoin k _ (Or.inr ⟨(i, j), rfl⟩)
  exact eq_top_iff.2 fun u _ => h3 (IntermediateField.mem_top (x := u))

theorem mem_of_pow_mem6 {L : Type} [Field L] (O : ValuationSubring L) {u : L} {M : ℕ} (hM : 0 < M) (h : u ^ M ∈ O) : u ∈ O := by
  rw [← O.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact (pow_le_one_iff hM.ne').1 h

end FieldTowerLemmas

theorem point_bound_assembly : DirectionsIncluded → UniformBoundInputs → Irred2 → ExistsGenericFrame → ModelPointFirstCompanion → PointHeightBoundsAndGeneralType → Integral → FramedPointsDescend → AlgebraicTaggedBound → HasBoundedImplicitDerivative →
    ChartDataExists := by
  intro o u hTorsionEval hNormPerm hgProfile fr int hSign pr hAscending s N n d a b p E _ _ τ δ F ha hb hB hF hSlashHolo m e κ y A G₀ γ₀ hA hG hγ
  have : CharZero E := (RingHom.charZero_iff (algebraMap AlgNumbers E).injective).1 inferInstance
  have hh : ∀ β, (components3 d F β).IsHomogeneous d := ((o.components3 s N d).2 E F hF.isMultihomogeneous_action).1
  have hM : importedIsModel n d a b (hom_isSaturated (gen (components3 d F))) := hTorsionEval s N n d a b E F hF
  obtain ⟨R, _, _, l, S, x, D₁, hx⟩ := hNormPerm N n d a b E _ (components3 d F) hh hM
  have hg : UniformBounds2.FinitenessOverClosure E R := hgProfile N n d E R _ (components3 d F) l S x D₁ hh hx a b hM
  have hgen : gen (components3 d F) = (gen G₀).map (map (A.val : A →+* E)) := by
    rw [← hG]
    exact ((o.gen N A _ G₀).2.2.2 E _).1
  obtain ⟨-, s2, hSat, -⟩ := (o.sat N A (gen G₀)).2.2.2.2.2.2 E (A.val : A →+* E)
  have hγ' := hSat n a b e γ₀ hγ
  rw [← hgen] at hγ' s2
  have hgt : GT.GeneralType2 E R := (fr N n d E R _ (components3 d F) l S x D₁ hh hx a b e _ hγ').2 ha hb
  have hFrame : IsAlgebraicDescentField E R := hSign s N n d a b p E τ δ F ha hb hB hF hSlashHolo R l S x D₁ hx hg
  let _ : Algebra AlgNumbers R := ((algebraMap E R).comp (algebraMap AlgNumbers E)).toAlgebra
  have : IsScalarTower AlgNumbers E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨r, M, L, _, _, _, _, ι, σ, hrProp, hι, hσ, hgd⟩ :=
    pr E R (Fin p) (Fin n) τ (x ∘ S) D₁ hB.fg hB.basis hx.frame hg hgt hFrame m κ y
  obtain ⟨p1, -, -, hPowProp, -⟩ := u.pow.2 E R hx.frame.fg hg L (Fin r) ι hι
  have hb1 := hPowProp (Fin n) (x ∘ S) hx.frame.tb
  have hTransBasis : IsTranscendenceBasis AlgNumbers (UniformBounds2.Z τ (x ∘ S) ι) := by
    have h := (isTranscendenceBasis_equiv (Equiv.sumComm (Fin p) (Fin r × Fin n))).2 (hB.basis.sumElim_comp hb1)
    convert h using 1
    funext v
    rcases v with v | v <;> rfl
  obtain ⟨⟨D, hD, -⟩, -⟩ := u.left_supplement_of_base AlgNumbers L (FieldTowerLemmas.fg_top_trans hB.fg p1) _ _ hTransBasis
  obtain ⟨L', _, _, _, _, D', ω, hfin, hω, hD', hreg⟩ := hAscending AlgNumbers L hD.fg _ _ D hD M σ hrProp
  let _ : Algebra E L' := ((algebraMap L L').comp (algebraMap E L)).toAlgebra
  have t1 : IsScalarTower E L L' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have t2 : IsScalarTower AlgNumbers E L' := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply AlgNumbers L L', IsScalarTower.algebraMap_apply AlgNumbers E L]
    rfl
  have hon : ∀ (K : Type) [Field K] [Algebra E K] (j : R →ₐ[E] K),
      On2 (gen (components3 d F)) (algebraMap E K) (fun i => j (x i)) ∧ j (x l) = 1 := fun K _ _ j => by
    have h1 : j (x l) = 1 := by rw [hx.one, map_one]
    refine ⟨((o.gen N E _ (components3 d F)).1 K _ _).1.2 ⟨fun h => ?_, fun β => ?_⟩, h1⟩
    · simpa [h1] using congrFun h l
    · have h2 := (hx.exists_generic_point4.2 _ d (hh β)).1 ((o.sat N E _).1 (Ideal.subset_span ⟨β, rfl⟩))
      rw [← aeval_def, ← comp_aeval_apply, h2, map_zero]
  refine ⟨r, L', inferInstance, inferInstance, inferInstance, t2, l, S, fun i j => algebraMap L L' (ι i (x j)), D', ω,
    FieldTowerLemmas.fg_top_trans p1 (IntermediateField.fg_top_iff.2 inferInstance),
    fun i => hon L' ((IsScalarTower.toAlgHom E L L').comp (ι i)), hb1.algebraMap_comp, fun v w => ?_, fun h => ?_,
    fun i => ?_, fun O l' hO hy hl' => ?_⟩
  · have h := congrArg (algebraMap L L') (hD.dual v w)
    rw [← hD', apply_ite (algebraMap L L'), map_one, map_zero] at h
    rw [← h]
    rcases w with w | w <;> rfl
  · rw [h, zero_pow hrProp.ne'] at hω
    exact hσ ((algebraMap L L').injective (by rw [← hω, map_zero]))
  · have h := hreg _ (hgd D hD i)
    rwa [map_pow] at h
  · have hA' : ∀ c ∈ A, algebraMap E L c ∈ Algebra.adjoin AlgNumbers (Set.range (algebraMap E L ∘ y)) := fun c hc => by
      rw [hA.gen] at hc
      exact (Algebra.adjoin_le (S := (Algebra.adjoin AlgNumbers (Set.range (algebraMap E L ∘ y))).comap
        (IsScalarTower.toAlgHom AlgNumbers E L)) (by
          rintro _ ⟨i, rfl⟩
          exact Algebra.subset_adjoin ⟨i, rfl⟩)) hc
    have hyA : ∀ i, y i ∈ A := fun i => hA.gen ▸ Algebra.subset_adjoin ⟨i, rfl⟩
    have hDE := ((o.latticeInput AlgNumbers L).2.2 E).2 p τ δ hB.basis hB.dual
    have hτ : ∀ v c, D v (algebraMap E L (τ c)) = if v = .inl c then 1 else 0 := fun v c => hD.dual v (.inl c)
    have h := int N n d a b e m M AlgNumbers A L _ (Fin p) (Fin r) ((algebraMap E L).comp (A.val : A →+* E)) G₀ γ₀ l S
      (algebraMap E L ∘ τ) (algebraMap E L ∘ y) (fun i j => ι i (x j)) D σ
      (fun j => IsHomogeneous.of_map (f := (A.val : A →+* E)) Subtype.val_injective (by
        have := hh j
        rwa [← hG] at this)) hγ (fun i => ⟨(s2 L _ _).1.1 (hon L (ι i)).1, (hon L (ι i)).2⟩) (fun c => hA' _ c.2)
      (fun i => ⟨fun v => by
        rw [Function.comp_apply, hDE]
        simpa [hτ] using hA' _ (hA.keep v _ (hyA i)), fun v => by
        rw [Function.comp_apply, hDE]
        simp [hτ]⟩)
      (FieldTowerLemmas.top y (hA.gen ▸ hA.rescaleUnit) x hx.top ι hι.1) hD (by simpa [SmoothHypersurfaces2.one2] using hgd D hD 0)
      (O.comap (algebraMap L L')) l' (fun c => by
        have := hO c
        rwa [IsScalarTower.algebraMap_apply AlgNumbers L L'] at this) hy
      fun i => ⟨fun h => (hl' i).1 (by rw [show ι i (x (l' i)) = 0 from h, map_zero]), fun j => by
        have := (hl' i).2 j
        rwa [← map_div₀] at this⟩
    refine FieldTowerLemmas.mem_of_pow_mem6 O hrProp ?_
    rw [ValuationSubring.mem_comap, map_mul, map_pow, map_pow, ← hω, map_prod] at h
    rw [mul_pow, pow_right_comm]
    convert h using 4 with i
    rw [map_div₀, map_pow, hom_eval₂, aeval_def]
    congr 1
    exact eval₂_map _ _ _ _

end ProjectiveVarieties2
