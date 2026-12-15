/- Reading edition
Uses monic pair relations with integral, mostly small coefficients to propagate
integrality of Laurent coefficients from the generator of pole order 2g to all generators
up to 4g+1.
-/

import P.GeometricBounds.A.AuxiliaryReductionStatements
import P.GeometricBounds.W.WeightedRelationValuation

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace ArithmeticCore.MilnorWood2.Genus2.Scheme2.CoefficientIntegrality
open LaurentFiltrations

variable {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : SaturatedFiltration O g) (Y : ℕ → L⸨X⸩)
  (F : ℕ → MvPolynomial (Fin 2) L)

theorem coeff_integral_of_relations (cells : CellDecomposition) (centeredComb : ReductionValuationExists) (hg : 0 < g) (hD : D.IsStandard)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ IsMonicPole j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      IsMonicPairRelation j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1)
    (h0 : ∀ n, (Y (2 * g)).coeff n ∈ O) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O := by
  classical
  set A := (D.map O.subtype).ring with hA
  obtain ⟨V, red, hRedSpec, hG⟩ := centeredComb L (FractionRing A) O g D hD
  set ι : A →+* FractionRing A := algebraMap A (FractionRing A) with hι
  have hMapMem : ∀ y ∈ D.ring, y.map O.subtype ∈ A := fun y hy =>
    ((cells.order_zero_constant_coeff.hReduce O g D hD).2.2.2.2.2.1 L O.subtype).2.2.2.1 y hy
  have hAlgMapC : ∀ c : L, algebraMap L L⸨X⸩ c = HahnSeries.C c := fun c => by
    simp [HahnSeries.algebraMap_apply']
  have hAlgMapCO : ∀ c : O, algebraMap O O⸨X⸩ c = HahnSeries.C c := fun c => by
    simp [HahnSeries.algebraMap_apply']
  have hK2 : ∀ c : L, ι (algebraMap L A c) ∈ V → c ∈ O := by
    intro c hc
    have := ((hG (algebraMap L A c)).1.mp hc) 0
    change (algebraMap L L⸨X⸩ c).coeff 0 ∈ O at this
    rwa [hAlgMapC, HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
  have hLiftResidue : ∀ c : O, ∃ h : V, (h : FractionRing A) = ι (algebraMap L A c) ∧ red h = HahnSeries.C (residue O c) := by
    intro c
    have hmem : HahnSeries.C c ∈ D.ring := hAlgMapCO c ▸ D.ring.algebraMap_mem c
    obtain ⟨h, hh, hr⟩ := (hG (algebraMap L A c)).2.1 (HahnSeries.C c) hmem (by
      change (HahnSeries.C c).map O.subtype = algebraMap L L⸨X⸩ c
      rw [HahnSeries.map_C, hAlgMapC]; rfl)
    exact ⟨h, hh, by rw [hr, HahnSeries.map_C]⟩
  have hK1 : ∀ c : L, O.valuation c < 1 → V.valuation (ι (algebraMap L A c)) < 1 := by
    intro c hc
    have hcMem : c ∈ O := (O.valuation_le_one_iff c).mp hc.le
    have hm : (⟨c, hcMem⟩ : O) ∈ maximalIdeal O := (O.valuation_lt_one_iff ⟨c, hcMem⟩).mpr hc
    obtain ⟨h, hh, hr⟩ := hLiftResidue ⟨c, hcMem⟩
    rw [(residue_eq_zero_iff _).mpr hm, map_zero] at hr
    rw [← hh]
    exact (hRedSpec h).mp hr
  have hM : ∀ y : A, ∀ n, (y : L⸨X⸩).coeff n = 1 → 1 ≤ V.valuation (ι y) := by
    intro y n hn
    have hy0 : y ≠ 0 := fun h => by simp [h] at hn
    obtain ⟨a, y₀, hy₀, hr0, hya⟩ := (hG y).2.2 hy0
    set yZeroLift : A := ⟨y₀.map O.subtype, hMapMem y₀ hy₀⟩
    have hsplit : y = algebraMap L A a * yZeroLift := by
      apply Subtype.ext
      change (y : L⸨X⸩) = algebraMap L L⸨X⸩ a * y₀.map O.subtype
      rw [hya, hAlgMapC, HahnSeries.C_mul_eq_smul]
    have hValLift : V.valuation (ι yZeroLift) = 1 := by
      have hLiftMem13 : ι yZeroLift ∈ V := (hG yZeroLift).1.mpr fun m => by
        change (y₀.map O.subtype).coeff m ∈ O
        simp [HahnSeries.map_coeff]
      obtain ⟨h, hh, hr⟩ := (hG yZeroLift).2.1 y₀ hy₀ rfl
      refine le_antisymm ((V.valuation_le_one_iff _).mpr hLiftMem13) ?_
      rw [← hh]
      exact not_lt.mp fun hlt => hr0 (hr ▸ (hRedSpec h).mpr hlt)
    rw [hsplit, map_mul, map_mul, hValLift, mul_one]
    by_contra hlt
    push Not at hlt
    have haMem : a ∈ O := hK2 a ((V.valuation_le_one_iff _).mp hlt.le)
    obtain ⟨h, hh, hr⟩ := hLiftResidue ⟨a, haMem⟩
    have hz : red h = 0 := (hRedSpec h).mpr (hh ▸ hlt)
    rw [hz] at hr
    have hres : residue O ⟨a, haMem⟩ = 0 := by
      have := congrArg (fun x : (ResidueField O)⸨X⸩ => x.coeff 0) hr
      simpa using this.symm
    have hm : (⟨a, haMem⟩ : O) ∈ maximalIdeal O := (residue_eq_zero_iff _).mp hres
    have hMulCoeff : (⟨a, haMem⟩ : O) * y₀.coeff n = 1 := by
      apply Subtype.ext
      have := hn
      rw [hya] at this
      simpa [HahnSeries.map_coeff] using this
    exact (mem_maximalIdeal _).mp hm ⟨⟨_, _, hMulCoeff, by rw [mul_comm]; exact hMulCoeff⟩, rfl⟩
  let yLift : ℕ → A := fun j => if h : j ∈ Set.Icc (2 * g) (4 * g + 1) then ⟨Y j, (hY j h).1⟩ else 0
  have hLiftCoe : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ((yLift j : A) : L⸨X⸩) = Y j := fun j hj => by
    simp only [yLift]
    split_ifs
    rfl
  have hValGeOne : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), 1 ≤ V.valuation (ι (yLift j)) := fun j hj =>
    hM (yLift j) (-(j : ℤ)) (by rw [hLiftCoe j hj]; exact (hY j hj).2.1)
  have hValPowEq : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      V.valuation (ι (yLift (j + 1))) ^ j = V.valuation (ι (yLift j)) ^ (j + 1) := by
    intro j hj
    obtain ⟨hjLower2, hjUpper2⟩ := hj
    have hj0 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hjLower2, by omega⟩
    have hj1 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
    obtain ⟨⟨hrel, hwt⟩, -, hFjSpec⟩ := hF j ⟨hjLower2, hjUpper2⟩
    set φ : L →+* FractionRing A := ι.comp (algebraMap L A) with hφ
    set H : MvPolynomial (Fin 2) L := F j - MvPolynomial.X 1 ^ j + MvPolynomial.X 0 ^ (j + 1) with hH
    have hAevalZero : MvPolynomial.aeval ![yLift j, yLift (j + 1)] (F j) = 0 := by
      apply Subtype.ext
      have e := MvPolynomial.comp_aeval_apply ![yLift j, yLift (j + 1)] A.val (F j)
      rw [Subalgebra.coe_val] at e
      rw [e, ZeroMemClass.coe_zero]
      have hCoeVec : (fun i => ((![yLift j, yLift (j + 1)] i : A) : L⸨X⸩)) = ![Y j, Y (j + 1)] := by
        funext i
        fin_cases i
        · exact hLiftCoe j hj0
        · exact hLiftCoe (j + 1) hj1
      rw [hCoeVec]
      exact hrel
    have hK0 : MvPolynomial.eval₂ φ ![ι (yLift j), ι (yLift (j + 1))] (F j) = 0 := by
      have e := MvPolynomial.eval₂_comp_left ι (algebraMap L A) ![yLift j, yLift (j + 1)] (F j)
      rw [← MvPolynomial.aeval_def, hAevalZero, map_zero] at e
      have hCompVec : (⇑ι ∘ ![yLift j, yLift (j + 1)]) = ![ι (yLift j), ι (yLift (j + 1))] := by
        funext i
        fin_cases i <;> rfl
      rw [hCompVec] at e
      exact e.symm
    refine WeightedRelationValuation.valuation_pow_eq_of_relation V.valuation (by omega) (by omega) (ι (yLift j)) (ι (yLift (j + 1)))
      (hValGeOne j hj0) (hValGeOne (j + 1) hj1) (H.map φ) (fun m hm => ?_) ?_
    · have hm' : m ∈ H.support := MvPolynomial.support_map_subset φ H hm
      have hw := hwt m hm'
      have h1 : m ≠ Finsupp.single 1 j := by
        rintro rfl; simp at hw
      have h2 : m ≠ Finsupp.single 0 (j + 1) := by
        rintro rfl; simp at hw; linarith
      refine ⟨hw, ?_⟩
      have hc : H.coeff m = (F j).coeff m := by
        have h2' : ¬(Finsupp.single 0 j + Finsupp.single 0 1 = m) := by
          rw [← Finsupp.single_add]; exact Ne.symm h2
        simp [hH, MvPolynomial.coeff_X_pow, Ne.symm h1, h2']
      rw [MvPolynomial.coeff_map, hc]
      exact hK1 _ (hFjSpec m h1 h2)
    · rw [MvPolynomial.eval_map, hH]
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hK0]
      simp
  have hValEqOne : ∀ t ≤ 2 * g + 1, V.valuation (ι (yLift (2 * g + t))) = 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      have hj : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
      refine le_antisymm ((V.valuation_le_one_iff _).mpr ((hG (yLift (2 * g))).1.mpr ?_)) (hValGeOne _ hj)
      intro n; rw [hLiftCoe _ hj]; exact h0 n
    | succ t ih =>
      intro ht
      have h := hValPowEq (2 * g + t) ⟨by omega, by omega⟩
      rw [ih (by omega), one_pow] at h
      have hpos : 2 * g + t ≠ 0 := by omega
      show V.valuation (ι (yLift (2 * g + t + 1))) = 1
      refine le_antisymm ?_ ?_
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hpos).mp (by rw [h, one_pow])
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hpos).mp (by rw [h, one_pow])
  intro j hj n
  obtain ⟨hjLower2, hjUpper2⟩ := hj
  have e : j = 2 * g + (j - 2 * g) := by omega
  have hValShift := hValEqOne (j - 2 * g) (by omega)
  rw [← e] at hValShift
  have hLiftMem13 : ι (yLift j) ∈ V := (V.valuation_le_one_iff _).mp hValShift.le
  have := (hG (yLift j)).1.mp hLiftMem13 n
  rwa [hLiftCoe j ⟨hjLower2, hjUpper2⟩] at this

end ArithmeticCore.MilnorWood2.Genus2.Scheme2.CoefficientIntegrality
