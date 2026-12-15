/- Reading edition
Shows that zero is a Weil function for the unit ideal and uses it to remove the auxiliary
ideal from the sharp pair inequality.
-/

module
public import P.Arithmetic.I.IdealSheafHeightTransferStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds
open AlgebraicGeometry ArithmeticCore.V.SchemeSetting2 Variety2

namespace RemoveAuxiliaryIdeal
variable {k : Type} [Field k] {V : Variety2 k}

def zeroLocalHeight : V.LocalHeight2 := fun _ _ _ => 0

theorem exists_affineOpen_mem3 (x : V.X) : ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

theorem mem_top_ideal_germs_iff_regular (x : V.X) (f : V.K) : f ∈ idealGerms (⊤ : V.X.IdealSheafData) x ↔ IsRegularAt2 x f := by
  constructor
  · rintro ⟨U, hx, a, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨U, hxU, a, rfl⟩ := V.X.presheaf.exists_germ_eq s
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := V.X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
    refine ⟨⟨W, hW⟩, hxW, V.X.presheaf.map (CategoryTheory.homOfLE (show W ≤ U from hWU)).op a, by simp, ?_⟩
    rw [TopCat.Presheaf.germ_res_apply]

theorem one_generates_top_ideal (U : V.X.affineOpens) :
    GeneratesIdealOn (⊤ : V.X.IdealSheafData) U fun _ : Fin 1 => (1 : V.K) := by
  intro x _ f
  rw [mem_top_ideal_germs_iff_regular]
  constructor
  · exact fun hf => ⟨fun _ => f, fun _ => hf, by simp⟩
  · rintro ⟨c, hc, rfl⟩
    simpa using hc 0

theorem zero_is_weil_function_top (hPL : ProductFormulaProperties) (hCE : AffineCoordinatesExist) :
    IsWeilFunction2 (⊤ : V.X.IdealSheafData) (zeroLocalHeight (V := V)) := by
  intro x
  obtain ⟨U, hxU⟩ := exists_affineOpen_mem3 x
  obtain ⟨s, t, ht⟩ := hCE k V U ⟨x, hxU⟩
  refine ⟨U, 1, fun _ => 1, s, t, hxU, one_generates_top_ideal U, ht, fun N => ⟨N, fun F _ _ _ P w _ _ _ => ?_⟩⟩
  have hValueOne : P.value2 1 = 1 := by
    rw [← map_one (algebraMap (V.X.presheaf.stalk P.pt) V.K), P.value_algebraMap_stalk, map_one]
  have hn : w.norm 1 = 1 := by
    have hm := ((hPL F).1 w 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hPL F).1 w 1 1).2.2.2.1.1 h)
    rw [mul_one] at hm
    exact (mul_left_cancel₀ h0 (by rw [mul_one, ← hm])).symm
  simp only [zeroLocalHeight, Pi.zero_apply, hValueOne, hn, ciSup_const, Real.log_one, add_zero, abs_zero]
  exact Real.log_nonneg ((hPL F).2.1 w N N).1

end RemoveAuxiliaryIdeal

open RemoveAuxiliaryIdeal in
theorem remove_auxiliary_ideal : RemoveAuxiliaryIdeal := by
  intro hPL hCE hVAux k _ _ V K A p Y c hK hA hY r ε hε
  obtain ⟨Z, fibreInterpInt, hMainBound⟩ := hVAux k V K A p Y (fun _ => ⊤) c hK hA hY r ε hε
  refine ⟨Z, fibreInterpInt, fun lK lA hYAux hLMem hlAux hYBound => ?_⟩
  obtain ⟨C, hC⟩ := hMainBound lK lA hYAux (fun _ => zeroLocalHeight) hLMem hlAux hYBound fun _ => zero_is_weil_function_top hPL hCE
  refine ⟨C, fun F _ _ _ hr P hP T j => ?_⟩
  simpa [zeroLocalHeight] using hC F hr P hP T j

end ArithmeticCore.Complete2.IdealSheafHeightBounds
