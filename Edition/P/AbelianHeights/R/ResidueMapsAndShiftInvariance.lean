/- Reading edition
Develops the truncated residue map of a valuation, its additivity and multiplicativity,
induced maps between residue fields, then assembles supplied facts to derive the shift
invariance statement.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.D.DependentFamilyTranscendenceWitness
public import P.AbelianHeights.E.ExtendEmbeddingToTranscendental
public import P.AbelianHeights.G.GaussUnitResidueIndependence
public import P.AbelianHeights.A.AlgClosedGaussExtension
public import P.AbelianHeights.R.ResiduePreimageSubring

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.IsShiftInvariant
open Dual IsLocalRing
open scoped NNReal

section ValuationLemmas2
variable {Φ : Type} [Field Φ] (w : Valuation Φ ℝ≥0)

private theorem residueOrZero_of_le_one {x : Φ} (h : w x ≤ 1) : residueOrZero3 w x = residue w.valuationSubring ⟨x, h⟩ := dif_pos h

private theorem residueOrZero_of_not_le_one {x : Φ} (h : ¬w x ≤ 1) : residueOrZero3 w x = 0 := dif_neg h

private theorem residue_or_zero_eq_zero_iff_valuation_lt_one {x : Φ} (h : w x ≤ 1) : residueOrZero3 w x = 0 ↔ w x < 1 := by
  rw [residueOrZero_of_le_one w h, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private theorem residueOrZero_zero : residueOrZero3 w 0 = 0 := (residue_or_zero_eq_zero_iff_valuation_lt_one w (by simp)).2 (by simp)

private theorem residueOrZero_one : residueOrZero3 w 1 = 1 := by
  rw [residueOrZero_of_le_one w (by simp)]
  exact map_one (residue w.valuationSubring)

private theorem localBallFamily_add {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    residueOrZero3 w (x + y) = residueOrZero3 w x + residueOrZero3 w y := by
  rw [residueOrZero_of_le_one w hx, residueOrZero_of_le_one w hy, residueOrZero_of_le_one w ((w.map_add x y).trans (max_le hx hy))]
  exact map_add (residue w.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private theorem residueOrZero_mul {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    residueOrZero3 w (x * y) = residueOrZero3 w x * residueOrZero3 w y := by
  rw [residueOrZero_of_le_one w hx, residueOrZero_of_le_one w hy, residueOrZero_of_le_one w ((w.map_mul x y).trans_le (mul_le_one' hx hy))]
  exact map_mul (residue w.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private theorem residueOrZero_neg {x : Φ} (hx : w x ≤ 1) : residueOrZero3 w (-x) = -residueOrZero3 w x := by
  rw [residueOrZero_of_le_one w hx, residueOrZero_of_le_one w (by rwa [Valuation.map_neg])]
  exact map_neg (residue w.valuationSubring) ⟨x, hx⟩

private theorem residue_or_zero_eq_iff_sub_lt_one {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    residueOrZero3 w x = residueOrZero3 w y ↔ w (x - y) < 1 := by
  have hxy : w (x - y) ≤ 1 := (w.map_sub x y).trans (max_le hx hy)
  rw [← residue_or_zero_eq_zero_iff_valuation_lt_one w hxy, sub_eq_add_neg, localBallFamily_add w hx (by rwa [Valuation.map_neg]), residueOrZero_neg w hy,
    ← sub_eq_add_neg, sub_eq_zero]

private theorem residueOrZero_mem_residueClosure {S : Set Φ} {x : Φ} (hx : x ∈ S) : residueOrZero3 w x ∈ residueSubfield2 w S := by
  by_cases h : w x ≤ 1
  · exact Subfield.subset_closure ⟨x, ⟨hx, h⟩, rfl⟩
  · rw [residueOrZero_of_not_le_one w h]
    exact zero_mem _

end ValuationLemmas2

section Map
variable {F Φ : Type} [Field F] [Field Φ] (v : Valuation F ℝ≥0) (w : Valuation Φ ℝ≥0) (l : F →+* Φ)
  (hl : ∀ x, w (l x) = v x)

def valuationSubringMap : v.valuationSubring →+* w.valuationSubring where
  toFun x := ⟨l x.1, show w (l x.1) ≤ 1 by rw [hl]; exact x.2⟩
  map_one' := Subtype.ext (map_one l)
  map_mul' x y := Subtype.ext (map_mul l x.1 y.1)
  map_zero' := Subtype.ext (map_zero l)
  map_add' x y := Subtype.ext (map_add l x.1 y.1)

instance : IsLocalHom (valuationSubringMap v w l hl) := ⟨fun x hx => by
  by_contra h
  have h1 : x ∈ maximalIdeal v.valuationSubring := (mem_maximalIdeal x).2 h
  rw [Valuation.mem_maximalIdeal_iff] at h1
  have h2 : valuationSubringMap v w l hl x ∈ maximalIdeal w.valuationSubring := by
    rw [Valuation.mem_maximalIdeal_iff]
    show w (l x.1) < 1
    rw [hl]
    exact h1
  exact (mem_maximalIdeal _).1 h2 hx⟩

def residueFieldMap3 : ResidueField v.valuationSubring →+* ResidueField w.valuationSubring :=
  ResidueField.map (valuationSubringMap v w l hl)

private theorem residueFieldMap_residueOrZero (x : F) : residueFieldMap3 v w l hl (residueOrZero3 v x) = residueOrZero3 w (l x) := by
  by_cases h : v x ≤ 1
  · rw [residueOrZero_of_le_one v h, residueOrZero_of_le_one w (show w (l x) ≤ 1 by rw [hl]; exact h), residueFieldMap3,
      ResidueField.map_residue]
    rfl
  · rw [residueOrZero_of_not_le_one v h, residueOrZero_of_not_le_one w (by rwa [hl]), map_zero]

end Map

theorem shiftInvariant_of_recovery (hKeyStep2 : ResidueTranscendenceBasis) : ShiftInvarianceStep := by
  intro facts hPL hFG hFAux hFBound hCover hLP F Φ _ _ _ _ a b c s w g hab hw hVanish hScaleBound hCoeffAux hBoundedGens
  classical
  obtain ⟨chartIndex, hFrame⟩ := hScaleBound
  obtain ⟨rootIndex, hRootFrame⟩ := hCoeffAux
  have hFrameValLe : ∀ j, w (a (chartIndex j)) ≤ 1 := fun j => hFrame.frame.mem j
  have hRootValLe : ∀ j, w (c (rootIndex j)) ≤ 1 := fun j => hRootFrame.frame.mem j
  set K := residueSubfield2 w (Set.range (b : F →+* Φ)) with hK
  have hind : AlgebraicIndependent K (residueOrZero3 w ∘ a ∘ chartIndex) :=
    (gaussUnit_iff_residues_algIndep F Φ b w g (a ∘ chartIndex) hFrameValLe).mp ((hFAux F F Φ a b s w hw hVanish).2.1 g chartIndex hFrame.auxiliaryValue2)
  have hNotIndep : ¬AlgebraicIndependent K (residueOrZero3 w ∘ c ∘ rootIndex) := fun h =>
    hBoundedGens (hFG F F Φ c b s w hw g rootIndex ⟨rootIndex, hRootFrame⟩ ((gaussUnit_iff_residues_algIndep F Φ b w g (c ∘ rootIndex) hRootValLe).mpr h))
  obtain ⟨κ', i, hIndexSpec4, hSubfieldProperty, hclosed, hResidueSpec⟩ := exists_closed_subfield_transcendental _ K g _ _ hind hNotIndep
  have hResidueMem : ∀ f, w (c f) ≤ 1 → residueOrZero3 w (c f) ∈ κ' := fun f hf =>
    hclosed _ (is_algebraic_of_subfield_le4 (Subfield.closure_le.mpr hSubfieldProperty) (hKeyStep2 F Φ c s w g rootIndex hRootFrame f hf))
  obtain ⟨Ω, _, _, _, w₀, l, S, hw₀, hl, hres, hS⟩ :=
    exists_alg_closed_extension_with_gauss facts.dual_auxiliary facts.dual_imported_fact Φ s w hw
  have hl' : ∀ x, w₀ (l x) = w x := fun x => DFunLike.congr_fun hl x
  set θ := residueFieldMap3 w w₀ (l : Φ →+* Ω) hl' with hThetaDef
  have hθ : ∀ x, θ (residueOrZero3 w x) = residueOrZero3 w₀ (l x) := residueFieldMap_residueOrZero w w₀ (l : Φ →+* Ω) hl'
  have hS1 : w₀ S ≤ 1 := by
    have h := hS (MvPolynomial.X 0)
    simp [MvPolynomial.support_X] at h
    exact h.le
  have hTranscendental : Transcendental (residueSubfield2 w₀ (Set.range (l : Φ →+* Ω))) (residueOrZero3 w₀ S) :=
    algebraicIndependent_unique_type_iff.mp
      ((gaussUnit_iff_residues_algIndep Φ Ω l w₀ 1 ![S] (fun j => by rw [Subsingleton.elim j 0]; exact hS1)).mp hS)
  have hFieldRangeLe : θ.fieldRange ≤ residueSubfield2 w₀ (Set.range (l : Φ →+* Ω)) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := residue_surjective z
    have hx : residue w.valuationSubring x = residueOrZero3 w x := (residueOrZero_of_le_one w x.2).symm
    rw [hx, hθ]
    exact residueOrZero_mem_residueClosure w₀ ⟨(x : Φ), rfl⟩
  have hTransFieldRange : Transcendental θ.fieldRange (residueOrZero3 w₀ S) := fun h => hTranscendental (is_algebraic_of_subfield_le4 hFieldRangeLe h)
  haveI := hres
  obtain ⟨ι, hEmbeddingExtends, hEmbedSpec⟩ := extend_embedding_transcendental _ _ κ' (residueOrZero3 w (a (chartIndex i))) θ (residueOrZero3 w₀ S) hResidueSpec hTransFieldRange
  have hEmbedEq : ∀ x, residueOrZero3 w x ∈ κ' → ι (residueOrZero3 w x) = residueOrZero3 w₀ (l x) := fun x hx => by
    rw [hEmbeddingExtends _ hx, hθ]
  have hEmbedB : ∀ e, ι (residueOrZero3 w (b e)) = residueOrZero3 w₀ (l (b e)) := fun e =>
    hEmbedEq _ (hIndexSpec4 (residueOrZero_mem_residueClosure w ⟨e, rfl⟩))
  let ιF : (segmentPoint w a).valuationSubring →+* ResidueField w₀.valuationSubring :=
    ι.comp ((residue w.valuationSubring).comp (valuationSubringMap (segmentPoint w a) w (a : F →+* Φ) fun _ => rfl))
  have hValLeOne : ∀ x : (segmentPoint w a).valuationSubring, w (a x) ≤ 1 := fun x => x.2
  have hIotaF : ∀ x : (segmentPoint w a).valuationSubring, ιF x = ι (residueOrZero3 w (a x)) := fun x => by
    show ι (residue _ _) = _
    rw [residueOrZero_of_le_one w (hValLeOne x)]
    rfl
  obtain ⟨a', hLiftEq6, hLiftResidue⟩ := hLP F s (segmentPoint w a) g Ω w₀ ιF ⟨chartIndex, hFrame⟩ hw₀
    (fun x => by rw [hIotaF, map_eq_zero_iff ι ι.injective]; exact residue_or_zero_eq_zero_iff_valuation_lt_one w (hValLeOne x))
    (fun q h h' => by
      rw [hIotaF]
      show ι (residueOrZero3 w (a (algebraMap AlgebraicNumbers3 F q))) = _
      rw [a.commutes, ← b.commutes, hEmbedB, b.commutes, l.commutes,
        residueOrZero_of_le_one w₀ (h' : w₀ (algebraMap AlgebraicNumbers3 Ω q) ≤ 1)])
  have hValLift : ∀ x, w₀ (a' x) = w (a x) := fun x => DFunLike.congr_fun hLiftEq6 x
  have hResidueEq : ∀ x, w (a x) ≤ 1 → residueOrZero3 w₀ (a' x) = ι (residueOrZero3 w (a x)) := fun x hx => by
    have hx' : w₀ (a' x) ≤ 1 := by rw [hValLift]; exact hx
    rw [residueOrZero_of_le_one w₀ hx', ← hLiftResidue x hx hx']
    exact hIotaF ⟨x, hx⟩
  let lb : F →+* Ω := ((l.comp b : F →ₐ[AlgebraicNumbers3] Ω) : F →+* Ω)
  have hSubfieldLeComap : K ≤ (residueSubfield2 w₀ (Set.range lb)).comap ι := Subfield.closure_le.mpr (by
    rintro _ ⟨x, ⟨⟨e, rfl⟩, -⟩, rfl⟩
    show ι (residueOrZero3 w (b e)) ∈ residueSubfield2 w₀ (Set.range lb)
    rw [hEmbedB]
    exact residueOrZero_mem_residueClosure w₀ ⟨e, rfl⟩)
  have hClosureLe : residueSubfield2 w₀ (Set.range lb) ≤ K.map ι := Subfield.closure_le.mpr (by
    rintro _ ⟨y, ⟨⟨e, rfl⟩, -⟩, rfl⟩
    exact ⟨residueOrZero3 w (b e), residueOrZero_mem_residueClosure w ⟨e, rfl⟩, hEmbedB e⟩)
  let residueHom : K →+* residueSubfield2 w₀ (Set.range lb) :=
    { toFun := fun k => ⟨ι k, hSubfieldLeComap k.2⟩, map_one' := Subtype.ext (map_one ι),
      map_mul' := fun x y => Subtype.ext (map_mul ι x.1 y.1), map_zero' := Subtype.ext (map_zero ι),
      map_add' := fun x y => Subtype.ext (map_add ι x.1 y.1) }
  have hfK : Function.Surjective residueHom := fun y => by
    obtain ⟨k, hk, hkEq⟩ := hClosureLe y.2
    exact ⟨⟨k, hk⟩, Subtype.ext hkEq⟩
  have hResidueComp : residueOrZero3 w₀ ∘ a' ∘ chartIndex = ι ∘ (residueOrZero3 w ∘ a ∘ chartIndex) := funext fun j => hResidueEq _ (hFrameValLe j)
  have hChart : isGaussUnitVia (l.comp b) w₀ (a' ∘ chartIndex) := by
    refine (gaussUnit_iff_residues_algIndep F Ω lb w₀ g (a' ∘ chartIndex) (fun j => (hValLift _).trans_le (hFrameValLe j))).mpr ?_
    rw [hResidueComp]
    exact hind.ringHom_of_comp_eq residueHom ι hfK ι.injective (RingHom.ext fun _ => rfl)
  have hLiftFrame : hasSharpFrame s g (segmentPoint w₀ a') := by rw [hLiftEq6]; exact ⟨chartIndex, hFrame⟩
  have hFinGen : PreservesOrthonormality s w₀ a' (l.comp b) := hFG F F Ω a' (l.comp b) s w₀ hw₀ g chartIndex hLiftFrame hChart
  have hdisj : isLinearlyDisjoint a' (l.comp b) := (hFAux F F Ω a' (l.comp b) s w₀ hw₀ hFinGen).2.2 g hLiftFrame
  obtain ⟨l', hl'a, hExtensionComp⟩ := ((hPL F F).2 Ω a' (l.comp b)).2.2 Φ a b hab hdisj
  have hla : ∀ x, l' (a x) = a' x := fun x => DFunLike.congr_fun hl'a x
  have hlb : ∀ x, l' (b x) = l (b x) := fun x => DFunLike.congr_fun hExtensionComp x
  have hw' : isValueCompatible s (segmentPoint w₀ l') :=
    ⟨fun q => by show w₀ (l' _) = _; rw [l'.commutes]; exact hw₀.1 q, fun x => hw₀.2 (l' x)⟩
  have hGridBoundary3 : PreservesOrthonormality s (segmentPoint w₀ l') a b := by
    intro n x hx e
    have h1 := hFinGen n x (fun q => by rw [← hla]; exact hx q) e
    show w₀ (l' (∑ i, a (x i) * b (e i))) = Finset.univ.sup fun i => w₀ (l' (b (e i)))
    simp only [map_sum, map_mul, hla, hlb]
    exact h1
  have hRestrictedValEq : segmentPoint w₀ l' = w := hCover F F Φ a b s w hw g (segmentPoint w₀ l') hw' hab ⟨chartIndex, hFrame⟩ hVanish hGridBoundary3
    (Valuation.ext fun x => by show w₀ (l' (a x)) = w (a x); rw [hla]; exact hValLift x)
    (Valuation.ext fun x => by show w₀ (l' (b x)) = w (b x); rw [hlb]; exact hl' (b x))
  have hValEqPointwise : ∀ y, w₀ (l' y) = w y := fun y => DFunLike.congr_fun hRestrictedValEq y
  obtain ⟨hfr, -⟩ := hFBound F F Φ a b s w hw g hab ⟨chartIndex, hFrame⟩ hVanish
  have hgen : ∀ y ∈ Subring.closure ((a : F → Φ) '' {x | w (a x) ≤ 1} ∪ (b : F → Φ) '' {x | w (b x) ≤ 1}),
      w y ≤ 1 ∧ residueOrZero3 w₀ (l' y) = ι (residueOrZero3 w y) := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem y hy =>
      rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨hx, by rw [hla]; exact hResidueEq x hx⟩
      · exact ⟨hx, by rw [hlb, hEmbedB]⟩
    | zero => exact ⟨by simp, by rw [map_zero, residueOrZero_zero w₀, residueOrZero_zero w, map_zero]⟩
    | one => exact ⟨by simp, by rw [map_one, residueOrZero_one w₀, residueOrZero_one w, map_one]⟩
    | add y z _ _ hy hz =>
      exact ⟨(w.map_add y z).trans (max_le hy.1 hz.1), by
        rw [map_add, localBallFamily_add w₀ ((hValEqPointwise y).trans_le hy.1) ((hValEqPointwise z).trans_le hz.1), localBallFamily_add w hy.1 hz.1,
          map_add, hy.2, hz.2]⟩
    | neg y _ hy =>
      exact ⟨by rw [Valuation.map_neg]; exact hy.1, by
        rw [map_neg, residueOrZero_neg w₀ ((hValEqPointwise y).trans_le hy.1), residueOrZero_neg w hy.1, map_neg, hy.2]⟩
    | mul y z _ _ hy hz =>
      exact ⟨(w.map_mul y z).trans_le (mul_le_one' hy.1 hz.1), by
        rw [map_mul, residueOrZero_mul w₀ ((hValEqPointwise y).trans_le hy.1) ((hValEqPointwise z).trans_le hz.1), residueOrZero_mul w hy.1 hz.1,
          map_mul, hy.2, hz.2]⟩
  have hint : ∀ y, w y ≤ 1 → residueOrZero3 w₀ (l' y) = ι (residueOrZero3 w y) := by
    intro y hy
    obtain ⟨n, hn, d, hd, hResidueD, hRest⟩ := hfr y (Set.mem_univ y) hy
    have hn' := hgen n hn
    have hd' := hgen d hd
    have hIotaDNeZero : ι (residueOrZero3 w d) ≠ 0 := by
      rw [Ne, map_eq_zero_iff ι ι.injective, residue_or_zero_eq_zero_iff_valuation_lt_one w hd'.1, hResidueD]
      exact lt_irrefl 1
    have h1 : residueOrZero3 w₀ (l' y) * ι (residueOrZero3 w d) = ι (residueOrZero3 w y) * ι (residueOrZero3 w d) := by
      calc residueOrZero3 w₀ (l' y) * ι (residueOrZero3 w d) = residueOrZero3 w₀ (l' y) * residueOrZero3 w₀ (l' d) := by rw [hd'.2]
        _ = residueOrZero3 w₀ (l' (y * d)) := by
          rw [map_mul, residueOrZero_mul w₀ ((hValEqPointwise y).trans_le hy) ((hValEqPointwise d).trans_le hd'.1)]
        _ = ι (residueOrZero3 w (y * d)) := by rw [hRest]; exact hn'.2
        _ = ι (residueOrZero3 w y) * ι (residueOrZero3 w d) := by rw [residueOrZero_mul w hy hd'.1, map_mul]
    exact mul_right_cancel₀ hIotaDNeZero h1
  have hcong : ∀ f, w (c f) ≤ 1 → w₀ (l' (c f) - l (c f)) < 1 := fun f hf => by
    rw [← residue_or_zero_eq_iff_sub_lt_one w₀ ((hValEqPointwise _).trans_le hf) ((hl' _).trans_le hf), hint _ hf, hEmbedEq _ (hResidueMem f hf)]
  refine ⟨Ω, inferInstance, inferInstance, w₀, l, l', hw₀, hl, hRestrictedValEq, hExtensionComp, hcong, chartIndex i, ?_⟩
  refine (gaussUnit_iff_residues_algIndep F Ω ((l.comp a : F →ₐ[AlgebraicNumbers3] Ω) : F →+* Ω) w₀ 1 ![l' (a (chartIndex i))]
    (fun j => by rw [Subsingleton.elim j 0]; exact (hValEqPointwise _).trans_le (hFrameValLe i))).mpr ?_
  refine algebraicIndependent_unique_type_iff.mpr ?_
  show Transcendental _ (residueOrZero3 w₀ (l' (a (chartIndex i))))
  rw [hint _ (hFrameValLe i), hEmbedSpec]
  exact fun h => hTranscendental (is_algebraic_of_subfield_le4
    (Subfield.closure_mono (Set.image_mono (by rintro y ⟨⟨x, hx⟩, hy⟩; exact ⟨⟨a x, hx⟩, hy⟩))) h)

end ArithmeticCore.AbelianHeights2.Semistable2.IsShiftInvariant

namespace ArithmeticCore.AbelianHeights2.Semistable2

public theorem shift_invariance_holds : ShiftInvarianceStep := IsShiftInvariant.shiftInvariant_of_recovery IsShiftInvariant.residue_transcendence_basis_holds

end ArithmeticCore.AbelianHeights2.Semistable2
