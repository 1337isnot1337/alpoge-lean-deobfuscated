/- Reading edition
Constructs the inclusion of projective points over a subfield and transfers counting
bounds when all affine preperiodic coordinates belong to that subfield.
-/

module
public import P.Arithmetic.D.DescentToGeneratedSubfield

@[expose] public section

noncomputable section

namespace ArithmeticCore.UniformDegreeBound2

namespace SubfieldCountTransferReduction

variable {F : Type} [Field F] [CharZero F] (E : IntermediateField ℚ F)

def includeVector (x : Fin 2 → E) : Fin 2 → F := fun i => (x i : F)

lemma includeVector_ne_zero {x : Fin 2 → E} (hx : x ≠ 0) : includeVector E x ≠ 0 := by
  intro h0
  apply hx
  funext i
  have := congrFun h0 i
  simpa [includeVector] using this

lemma includeVector_smul (a : E) (x : Fin 2 → E) : includeVector E (a • x) = (a : F) • includeVector E x := by
  funext i
  simp [includeVector]

def includeProjectivePoint (Q : Projectivization E (Fin 2 → E)) : Projectivization F (Fin 2 → F) :=
  Projectivization.mk F (includeVector E Q.rep) (includeVector_ne_zero E Q.rep_nonzero)

lemma includeProjectivePoint_mk (x : Fin 2 → E) (hx : x ≠ 0) :
    includeProjectivePoint E (Projectivization.mk E x hx) = Projectivization.mk F (includeVector E x) (includeVector_ne_zero E hx) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E x hx
  unfold includeProjectivePoint
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨((a : E) : F), by rw [← ha, Units.smul_def, includeVector_smul]⟩

end SubfieldCountTransferReduction

open SubfieldCountTransferReduction in
theorem subfield_count_transfer_reduction : SubfieldCountTransferReduction := by
  intro degBound heightBound F _ _ E δ f h c hc hf hE B hB
  have key : ∀ (x : Fin 2 → E) (hx : x ≠ 0), f.isPreperiodic (includeVector E x) →
      Projectivization.mk F (includeVector E x) (includeVector_ne_zero E hx) ∈
        includeProjectivePoint E '' {Q : Projectivization E (Fin 2 → E) | h.isPreperiodic Q.rep} := by
    intro x hx hfx
    refine ⟨Projectivization.mk E x hx, ?_, includeProjectivePoint_mk E x hx⟩
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep E x hx
    show h.isPreperiodic (Projectivization.mk E x hx).rep
    rw [← ha, Units.smul_def, heightBound _ _ h _ _ a.ne_zero, degBound F E δ f h c hc hf x]
    exact hfx
  have hsub : {P : Projectivization F (Fin 2 → F) | f.isPreperiodic P.rep} ⊆
      includeProjectivePoint E '' {Q : Projectivization E (Fin 2 → E) | h.isPreperiodic Q.rep} := by
    intro P hP
    have hP' : f.isPreperiodic P.rep := hP
    have hr := P.rep_nonzero
    by_cases h1 : P.rep 1 = 0
    · have h0 : P.rep 0 ≠ 0 := by
        intro h0
        apply hr
        funext i
        fin_cases i <;> simp [h0, h1]
      have hWitness : P.rep = P.rep 0 • ![(1 : F), 0] := by
        funext i
        fin_cases i <;> simp [h1]
      have hx : (![1, 0] : Fin 2 → E) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 0)
      have hc' : includeVector E ![1, 0] = ![(1 : F), 0] := by
        funext i
        fin_cases i <;> simp [includeVector]
      have hfx : f.isPreperiodic (includeVector E ![1, 0]) := by
        rw [hc', ← heightBound _ _ f _ _ h0, ← hWitness]
        exact hP'
      convert key _ hx hfx using 1
      rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff']
      exact ⟨P.rep 0, by rw [hc', ← hWitness]⟩
    · set t := P.rep 0 / P.rep 1 with ht
      have hWitness : P.rep = P.rep 1 • ![t, 1] := by
        funext i
        fin_cases i <;> simp [ht, mul_div_cancel₀ _ h1]
      have htp : f.isPreperiodic ![t, 1] := by
        rw [← heightBound _ _ f _ _ h1, ← hWitness]
        exact hP'
      have htMem := hE t htp
      have hx : (![⟨t, htMem⟩, 1] : Fin 2 → E) ≠ 0 := fun h0 => one_ne_zero (congrFun h0 1)
      have hc' : includeVector E ![⟨t, htMem⟩, 1] = ![t, 1] := by
        funext i
        fin_cases i <;> simp [includeVector]
      have hfx : f.isPreperiodic (includeVector E ![⟨t, htMem⟩, 1]) := by
        rw [hc']
        exact htp
      convert key _ hx hfx using 1
      rw [← Projectivization.mk_rep P, Projectivization.mk_eq_mk_iff']
      exact ⟨P.rep 1, by rw [hc', ← hWitness]⟩
  calc {P : Projectivization F (Fin 2 → F) | f.isPreperiodic P.rep}.encard
      ≤ (includeProjectivePoint E '' {Q : Projectivization E (Fin 2 → E) | h.isPreperiodic Q.rep}).encard :=
        Set.encard_le_encard hsub
    _ ≤ {Q : Projectivization E (Fin 2 → E) | h.isPreperiodic Q.rep}.encard := Set.encard_image_le _ _
    _ ≤ B := hB

end ArithmeticCore.UniformDegreeBound2
