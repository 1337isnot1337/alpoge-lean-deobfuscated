/- Reading edition
Encodes two natural parameters by pairing and establishes a formula for the conditional
bound on irreducible polynomials constructed from complex coefficient sequences.
-/

import P.UniformPoints.U.UniformLevelBoundReduction
import P.UniformPoints.E.EncodedPointCountFormulas

set_option autoImplicit false
namespace UniformPoints2.DifferentialValuationBounds
open Complexes.FirstOrder3
open SmoothHypersurfaces2.Vojta.FormRepresentationCompactness (hNormHeight2 pm)
open PointCountEncoding (decodeBlock decode_extended_array decoded_array_definable)
def IrreducibleImpliesUpperThreshold (n s : ℕ) (t : ℕ → ℂ) (b : ℕ) : Prop := Irreducible (polyOfCoeffs9 (decodeBlock 0 t (Fin s → Option (Fin (n + 1))))) → upperThreshold b (polyOfCoeffs9 (decodeBlock 0 t (Fin s → Option (Fin (n + 1)))))
def OutputIndex (c : ℕ) : (ℕ → ℂ) → ℕ → Prop := IrreducibleImpliesUpperThreshold c.unpair.1 c.unpair.2
theorem encoded_polynomial_bound_pair (n s : ℕ) : OutputIndex (n.pair s) = IrreducibleImpliesUpperThreshold n s := by simp only [OutputIndex, Nat.unpair_pair]
theorem hFixE (K : GaloisBasis) {Γ : EncodedContext} {n : Γ.α → ℕ} (h : bigN Γ n) : IsPrimrecBoundedIndex Γ fun a => Fin (n a) := (K.sort_closure_properties Γ (fun _ => Unit) (fun _ => Unit) n).2.1 h
theorem is_formula_encoded_polynomial_bound (K : GaloisBasis) (hFlatRep : boundedModelUltraproduct) (Γ : EncodedContext) {c b : Γ.α → ℕ} (hc : bigN Γ c) (hb : bigN Γ b) : IsFormula Γ fun a => OutputIndex (c a) (Γ.arr a) (b a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hSndPrimrec : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have n : bigN Γ fun a => (c a).unpair.1 := hNormHeight2 u1 hc
  have s : bigN Γ fun a => (c a).unpair.2 := hNormHeight2 hSndPrimrec hc
  have n1 : bigN Γ fun a => (c a).unpair.1 + 1 := hNormHeight2 (g := fun e => e + 1) Primrec.succ n
  have p := ((K.right_base_of_compatible_forms Γ _ (hFixE K n1)).1 _ s).2.1 _ (decoded_array_definable K Γ 0 _)
  have a := hFlatRep Γ b _ _ hb n p
  exact a
theorem upper_threshold_of_core_bounds (log : Complexes.FirstOrder3.JacobianOrPowerRatioBasis) (closure6 : Complexes.FirstOrder3.GaloisBasis) (computable4 : Complexes.FirstOrder3.UniformComputableBound) : UniformPoints2.uniformityOfBoundedModels := by
  intro rc hFlatRep
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : bigN (((top L).finiteIndex fun _ => ℕ).finiteIndex fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := is_formula_encoded_polynomial_bound closure6 hFlatRep _ k (closure6.mor ((top L).finiteIndex fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (closure6.bdd ((top L).finiteIndex fun _ => ℕ) (fun _ => Unit) (closure6.sort_closure_properties _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (closure6.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => OutputIndex z.1.1 z.1.2 b) f
  have co : ∀ n s t, ∃ b, IrreducibleImpliesUpperThreshold n s t b := fun n s t => by
    by_contra z
    exact z ⟨0, fun h => (z ((rc n _ h).imp fun _ q _ => q)).elim⟩
  obtain ⟨G, c, h⟩ := computable4 L (fun a M => ∃ b ≤ M, OutputIndex a.1 a.2 b) (fun e => e.pair e) (Primrec₂.natPair.comp Primrec.id Primrec.id) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun s n l P d i => ?_⟩
  have cs : ∀ m : ℕ, bigN (top L) fun _ => m := fun m => ⟨fun _ => m, Primrec.const m, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := (((closure6.right_base_of_compatible_forms (top L) _ (hFixE closure6 (cs (n + 1)))).1 _ (cs s)).1 (0, 0) P).1 d
  obtain ⟨W, hW0⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend NatCoded.cd x 0 := ⟨fun _ => _, rfl⟩
  obtain ⟨b, lb, q⟩ := h s (n.pair s, fun n => W n.unpair.1 n.unpair.2) (pm l le_rfl)
  have q' : OutputIndex (n.pair s) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [encoded_polynomial_bound_pair, IrreducibleImpliesUpperThreshold, decode_extended_array W 0 x hW0] at q'
  exact ⟨b, lb, q' i⟩
end UniformPoints2.DifferentialValuationBounds
