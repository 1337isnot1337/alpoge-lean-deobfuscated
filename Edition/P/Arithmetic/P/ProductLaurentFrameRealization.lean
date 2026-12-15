/- Reading edition
Shows finite support is preserved when combining componentwise functions, and realizes a
Laurent coordinate system on a product of curve components from realizations on each
component.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical

namespace ProductFrameProof

variable {L : Type} [Field L] (S : NodalConfiguration L)

theorem support_finite_of_components (g : ∀ i, Place5 L (S.K i) × ℕ → L) (h : ∀ i, (Function.support (g i)).Finite) :
    (Function.support fun x : S.ComponentPlace × ℕ => g x.1.1 (x.1.2, x.2)).Finite := by
  refine (Set.finite_iUnion fun i => (h i).image fun p => ((⟨i, p.1⟩ : S.ComponentPlace), p.2)).subset ?_
  rintro ⟨⟨i, P⟩, m⟩ hx
  exact Set.mem_iUnion.2 ⟨i, ⟨(P, m), hx, rfl⟩⟩

def componentRestriction (i : S.ι) (v : S.ComponentPlace × ℕ →₀ L) : Place5 L (S.K i) × ℕ →₀ L :=
  Finsupp.comapDomain (fun p : Place5 L (S.K i) × ℕ => ((⟨i, p.1⟩ : S.ComponentPlace), p.2)) v
    (fun a _ b _ h => by simp_all [Prod.ext_iff])

end ProductFrameProof

open ProductFrameProof in
theorem product_frame_realization : ProductRealizationStep := by
  intro hcs L _ S n z hz
  have h := fun i => hcs L (S.K i) (S.X i) n (fun P => z ⟨i, P⟩) (fun P => hz ⟨i, P⟩)
  choose Y hc hG hYSpec37 hT using h
  let Z : Scheme2 L (∀ i, S.K i) S.ComponentPlace :=
    { c := fun β j => (Y β.1).c β.2 j ∘ₗ LinearMap.proj β.1
      t := fun β j => Pi.single β.1 ((Y β.1).t β.2 j)
      fin := fun f => support_finite_of_components S (fun i p => (Y i).c p.1 (negativeSucc p.2) (f i)) fun i => (Y i).fin (f i)
      dual := fun β i j => by simpa using (Y β.1).dual β.2 i j }
  have hZc : ∀ β j f, Z.c β j f = (Y β.1).c β.2 j (f β.1) := fun _ _ _ => rfl
  have hZG : ∀ β i f, Z.G β i f ↔ (Y β.1).G β.2 i (f β.1) := fun _ _ _ => Iff.rfl
  refine ⟨Z, fun β i q => hc β.1 β.2 i (q β.1), fun β i q => (hZG β i q).trans (hG β.1 β.2 i (q β.1)),
    fun Q v => ?_, fun f => ?_⟩
  · choose q hq using fun i => hYSpec37 i (Q i) (componentRestriction S i v)
    exact ⟨q, fun ⟨⟨i, P⟩, m⟩ hy => hq i (P, m) hy⟩
  · choose T hTEq14 hTSupport2 using fun i => hT i (f i)
    choose D N hB using fun i => (hTSupport2 i).hExistsBound6
    refine ⟨LinearMap.pi fun i => T i ∘ₗ LinearMap.proj i, fun q => funext fun i => hTEq14 i (q i), ?_⟩
    refine ⟨⟨Finset.univ.sigma D, Finset.univ.sup N, fun β i g hg => ?_, fun β hβ g hg => ?_⟩,
      fun β j l => ?_, support_finite_of_components S _ fun i => (hTSupport2 i).fin⟩
    · have hle : N β.1 ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ _)
      intro l hl
      exact (hB β.1).1 β.2 i (g β.1) hg l (by omega)
    · exact (hB β.1).2 β.2 (by simpa using hβ) (g β.1) hg
    · obtain ⟨i, P⟩ := β
      have ht : Z.t ⟨i, P⟩ l i = (Y i).t P l := by simp [Z]
      simpa [Scheme2.m, hZc, ht] using (hTSupport2 i).entry P j l

end ArithmeticCore.ValuedFunctionFields.Conjugation
